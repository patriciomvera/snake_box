import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 1144021520219095098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 7379562419573154644020) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999657) (lf 7674485122781442850828) (lf 16711999657) (lf 16711999657))) (node (node (lf 9740205152082650513412) (lf 3408231) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446953) (lf 1035951072684589152) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893165199) (lf 1112497968739041288) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 84671925010446) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 6420178592157042720796) (lf 12416622745) (lf 12416622745)) (node (lf 16711950551) (lf 16577151002) (lf 16711950551) (lf 16711950551)) (node (lf 16846119099) (lf 114359142055956) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 1144021519011135528) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358271) (lf 9150368779262130241576) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 14899142750) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490055) (lf 891820483057057840) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 1116999922857476160) (lf 15503515783) (lf 15503515783)) (node (lf 1646789) (lf 9298059838636526469184) (lf 1646789) (lf 1646789)) (node (lf 1117024664419893416) (lf 8191048000041778364428) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 147336437276676) (lf 3506547) (lf 147336437276676) (lf 147336437276676)) (node (lf 93089501971846011145191444) (lf 1144039662764933220) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 999897532962947084) (lf 16175079633) (lf 16175079633)) (node (lf 8121131109) (lf 8191246159524894654478) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1026927927893983260) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 1144008873822109724) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253227672) (lf 103358119960624) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980484285) (lf 7305757414586021543962) (lf 16980484285) (lf 16980484285))) (node (node (lf 105014032031887) (lf 136350985707640) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 1008901985586118702) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 5682263782215928414216) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 107764756545596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 1135017070347386952) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 9372062987713613070400) (lf 1679499) (lf 1679499)) (node (lf 139104396091627) (lf 103363488743436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745353871) (lf 3473789) (lf 11745353871) (lf 11745353871)) (node (lf 516147) (lf 1144052853146370172) (lf 516147) (lf 516147)) (node (lf 1531287650685304852) (lf 1112497969141694478) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443547861) (lf 7231817312605183361044) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 954870333990141982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696767540) (lf 9371846795140289593372) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16846119067) (lf 999902477677985843) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808609) (lf 936833393478991898) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6510092319) (lf 1116999921649516590) (lf 6510092319) (lf 6510092319)) (node (lf 1614019) (lf 1008916279237279816) (lf 1614019) (lf 1614019)) (node (lf 15906676963) (lf 8707601867903835865096) (lf 15906676963) (lf 15906676963)) (node (lf 3211553) (lf 114362363281476) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 1144030862913814612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480325) (lf 9372063005305799114848) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 1062926486464200716) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5570207763) (lf 900803497686532120) (lf 5570207763) (lf 5570207763)) (node (lf 2023591) (lf 7084333434206809341976) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 135799619190804) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 9932505108) (lf 2040053) (lf 2040053))) (node (node (lf 8043618171440365453450) (lf 878297596123529256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 7379562407478526738462) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 1062958370958917683) (lf 53332690001951) (lf 53332690001951)) (node (lf 116061638510497148122693696) (lf 7674737337554715590692) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1351717) (lf 1116991672963498036) (lf 1351717) (lf 1351717)) (node (lf 43435608825863) (lf 9150395804158429397038) (lf 43435608825863) (lf 43435608825863)) (node (lf 9003074083391570215076) (lf 882780302345797640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195179) (lf 13288603718) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 954870336271843392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 9150449850652492824628) (lf 13490512069) (lf 13490512069)) (node (lf 16175112361) (lf 6051198665889813790732) (lf 16175112361) (lf 16175112361))) (node (node (lf 13490004103) (lf 3178861) (lf 13490004103) (lf 13490004103)) (node (lf 1369155863667154984) (lf 1117015865977405536) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 12013600776) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 90169483231246) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309074) (lf 878297595318222876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 6420223628153316507676) (lf 16711688377) (lf 16711688377)) (node (lf 15101239497) (lf 882803944261713956) (lf 15101239497) (lf 15101239497)) (node (lf 68727732019261) (lf 1062930884510711828) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312397) (lf 107214464712756) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 9297969753449839362088) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329681) (lf 129754385612908) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260681) (lf 13153894448) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 1144021520621748288) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 8265105220901695832128) (lf 14027399305) (lf 14027399305)) (node (lf 893035) (lf 6936714439023520940044) (lf 893035) (lf 893035))) (node (node (lf 10537246853) (lf 3408249) (lf 10537246853) (lf 10537246853)) (node (lf 103916265447589) (lf 1135033563021803622) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 9396215820) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 8191291195521168441358) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 114354578415664) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577470014) (lf 8191237158922709663770) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 122608365592719) (lf 139649520590974) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575997) (lf 864793394579767354) (lf 8657575997) (lf 8657575997)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 108864268189756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 163834346455074) (lf 963886881576763476) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695883) (lf 9150593976835685220424) (lf 1695883) (lf 1695883)) (node (lf 139104396091621) (lf 7674737324360576057356) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026924173) (lf 3441023) (lf 14026924173) (lf 14026924173)) (node (lf 1515699) (lf 7084252369413516525592) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 12013649934) (lf 14295916693) (lf 14295916693)) (node (lf 991351) (lf 84672327663636) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 1026927928028200990) (lf 50031738724379) (lf 50031738724379)) (node (lf 11658900736126696718364) (lf 774711505487986718) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16980385949) (lf 1112497972765573188) (lf 16980385949) (lf 16980385949)) (node (lf 70927023611969) (lf 10335813658) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6510092313) (lf 864790093830291508) (lf 6510092313) (lf 6510092313)) (node (lf 1613893) (lf 1008922876307046484) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 891787497708060680) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178789) (lf 999906878006476868) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 1026938372113596502) (lf 3154436111) (lf 3154436111)) (node (lf 15906480269) (lf 9372081028500401651824) (lf 15906480269) (lf 15906480269)) (node (lf 62129722499121) (lf 6936642382528994508814) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161240211) (lf 1008889888743620632) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 7822284261949826400280) (lf 4362543157) (lf 4362543157)) (node (lf 14967038163) (lf 84670381686810) (lf 14967038163) (lf 14967038163)) (node (lf 8389615707) (lf 103364025614356) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378253) (lf 878307491728326696) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971869) (lf 8265042151815214858270) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364451359) (lf 13289021510) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227907) (lf 891802894763343908) (lf 3227907) (lf 3227907))) (node (node (lf 10773348921001831055364) (lf 1144021519816441908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 9297996778346138517550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1612353544697462822) (lf 108860778528776) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3408175) (lf 129756331606096) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 1008913531800387648) (lf 6912548903) (lf 6912548903)) (node (lf 14027399367) (lf 8265006138411358617658) (lf 14027399367) (lf 14027399367)) (node (lf 16712081609) (lf 7674512144379207122956) (lf 16712081609) (lf 16712081609))) (node (node (lf 11342651529) (lf 3309933) (lf 11342651529) (lf 11342651529)) (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 1513271053890756686) (lf 135798813884424) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056403) (lf 9529851918) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 878307490923020316) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8855193845887406506012) (lf 1531963) (lf 1531963)) (node (lf 14295834777) (lf 936847139790258212) (lf 14295834777) (lf 14295834777)) (node (lf 14020102025499227619388) (lf 7674584209669826576410) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 109964250415176) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9150449844055423057960) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 1062963868517138480) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 1008916277022687304) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 745551) (lf 9298167925027583557696) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 8191093036038052151308) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 1117024662070427760) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916691) (lf 693632411363393550) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 8707863079980758712334) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 756691608145297438) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504349) (lf 7822284264148849655836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 417840) (lf 1827035) (lf 1827035)) (node (lf 140204511772862) (lf 7674737332057157451802) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 999903581552459918) (lf 878307492130979886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 1144016571477246010) (lf 106115624304824) (lf 106115624304824)) (node (lf 64328745918533) (lf 7231817306008113594376) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162395) (lf 129754989428796) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 1026937276360065108) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 9371981927318366765128) (lf 1794187) (lf 1794187)) (node (lf 132507057627309) (lf 891789700623810572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114358739894408) (lf 711652313336627224) (lf 114358739894408) (lf 114358739894408)) (node (lf 2023609) (lf 7379409281792660979736) (lf 2023609) (lf 2023609)) (node (lf 2007253) (lf 846775146168942612) (lf 2007253) (lf 2007253)) (node (lf 2040055) (lf 7674584206371291693076) (lf 2040055) (lf 2040055))) (node (node (lf 10404368998033204142098) (lf 1116999920575774750) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399665325) (lf 954857689606422558) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008926177527169180) (lf 13153894451) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70926889525345) (lf 7231970443788607258660) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1297089473536049176) (lf 954870335466537012) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11953940559313576148996) (lf 1117010366875762774) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 7231970428395444469768) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 8707800060372300988486) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 12752117926) (lf 1117010364661170262) (lf 12752117926) (lf 12752117926)) (node (lf 5436465167) (lf 129754385539180) (lf 5436465167) (lf 5436465167)) (node (lf 974965) (lf 8707529813608332689422) (lf 974965) (lf 974965))) (node (node (lf 29139004497941) (lf 1035911486507892760) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543145) (lf 8265042148516679974936) (lf 4362543145) (lf 4362543145)) (node (lf 14430036119) (lf 891811142845382682) (lf 14430036119) (lf 14430036119)) (node (lf 17114833147) (lf 107762072190996) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 1008898684836642856) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 864785697729937448) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025162911) (lf 1062963873282097232) (lf 123710025162911) (lf 123710025162911)) (node (lf 3416479) (lf 8707863092075386617892) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063587) (lf 1008908580441292858) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 8486367060699206123566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128805) (lf 936823497874341896) (lf 16175128805) (lf 16175128805)) (node (lf 3244337) (lf 14899216478) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 1035935129564659776) (lf 11342766215) (lf 11342766215)) (node (lf 13490512009) (lf 7822320312737077985344) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122824) (lf 6051225687487578062860) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1117018061242564708) (lf 1466531) (lf 1466531)) (node (lf 16174948557) (lf 891811141905858572) (lf 16174948557) (lf 16174948557)) (node (lf 1728691) (lf 7305793436785970806798) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 963856091493089308) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 864785696924631068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950489) (lf 11006271524) (lf 16711950489) (lf 16711950489)) (node (lf 16980598973) (lf 999883785980215322) (lf 16980598973) (lf 16980598973))) (node (node (lf 6375596047) (lf 125355869429860) (lf 6375596047) (lf 6375596047)) (node (lf 17114325179) (lf 9150593959243499175976) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 5682236760618164142088) (lf 6913040483) (lf 6913040483)) (node (lf 3326221) (lf 15838576688) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 1080973871060746312) (lf 11342766245) (lf 11342766245)) (node (lf 1695949) (lf 9150666030031676768320) (lf 1695949) (lf 1695949)) (node (lf 1639371844329750628) (lf 999876089398820876) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1216014783430770703) (lf 3375485) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002839869819446395028) (lf 1135043454868357240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 846754799298174990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 1062927585975828494) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 878297595452440606) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 9298023790048298139676) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967070931) (lf 882808893070671932) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841393) (lf 891797397205205018) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 4362330141) (lf 1008913530592428078) (lf 4362330141) (lf 4362330141)) (node (lf 12953551032) (lf 1080969475228827712) (lf 12953551032) (lf 12953551032)) (node (lf 13134604257418382426148) (lf 84671522357256) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293467) (lf 108864805060676) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 129754989961380) (lf 1080980471888609364) (lf 129754989961380) (lf 129754989961380)) (node (lf 1712333) (lf 9150666047623862812768) (lf 1712333) (lf 1712333)) (node (lf 9298240007368016167084) (lf 936825696897597452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13959790728) (lf 810731505138958360) (lf 13959790728) (lf 13959790728)) (node (lf 1564839) (lf 8412471985918548705304) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 1112511163684077588) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 891794094777827348) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1144021518340046878) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138605) (lf 1116987276192055326) (lf 106115557138605) (lf 106115557138605)) (node (lf 1135030265628426396) (lf 135802840416324) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70926621089857) (lf 7674728330355460833316) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 319523) (lf 1026927929504596020) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1144050656337707128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079493) (lf 7305793433487435923464) (lf 134706081079493) (lf 134706081079493)) (node (lf 3457321) (lf 122059079008326) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 104465350049934) (lf 1144031966183538774) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448519) (lf 882803942382665736) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 6936669404126758780942) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 1116999920173121560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639529) (lf 9298167903037351002136) (lf 8120639529) (lf 8120639529)) (node (lf 14430150857) (lf 999883785980239898) (lf 14430150857) (lf 14430150857)) (node (lf 17114816747) (lf 8707754996888236507156) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537050976269) (lf 1080971124227833896) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1135001675372658728) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 114361222824016) (lf 140202699612319) (lf 140202699612319)) (node (lf 3358983) (lf 1062939680603734052) (lf 3358983) (lf 3358983))) (node (node (lf 125905692598437) (lf 1080971125435793466) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 9371846805035894243374) (lf 1646665) (lf 1646665)) (node (lf 16712081639) (lf 1062924287440945160) (lf 16712081639) (lf 16712081639)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 900825487919087680) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1477224663142154248) (lf 7822284277342989189172) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15503794345) (lf 8190993956846249820172) (lf 15503794345) (lf 15503794345))) (node (node (lf 9740205152083657170950) (lf 3457383) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369129474381430824) (lf 1080987065200279648) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14966972559) (lf 936847137911209992) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 693632416530776078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136348821) (lf 878288799225069596) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 7084261378811794538524) (lf 16711622837) (lf 16711622837)) (node (lf 15101255833) (lf 90163376422948) (lf 15101255833) (lf 15101255833)) (node (lf 9372081034554964132026) (lf 936830094944108564) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10537361549) (lf 95669055479854) (lf 10537361549) (lf 10537361549)) (node (lf 4228341807) (lf 9297942731852075089960) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 16577708126) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178761) (lf 936856480001851440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1135012668542779456) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 9371846814931498893376) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664285675688) (lf 8707556834106585333772) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 17985282052) (lf 3539315) (lf 17985282052) (lf 17985282052)) (node (lf 93091568025198314593337380) (lf 1080990367493259366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966728) (lf 1112518859728715788) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121131093) (lf 8707754993589701623822) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 1080949681804935196) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 7084333436405832597532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117010369560772760) (lf 107764152565808) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1139548161054703804) (lf 103364428267546) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218076303) (lf 136352529481848) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592317) (lf 837768498280611892) (lf 4362592317) (lf 4362592317)) (node (lf 15504007331) (lf 6936642379230459625480) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 7674737350748855124028) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 1144024265844047944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695939) (lf 9372081002112122585152) (lf 1695939) (lf 1695939)) (node (lf 132507057873069) (lf 8191237151226128269324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892837519) (lf 3539325) (lf 13892837519) (lf 13892837519)) (node (lf 417831) (lf 1144052856904466556) (lf 417831) (lf 417831)) (node (lf 1531287650685190164) (lf 999897533097164814) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443547829) (lf 7674539170375017906196) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 963877533244899358) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899919687708) (lf 9150593952646429409308) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16980336797) (lf 12616958003) (lf 16980336797) (lf 16980336797)) (node (lf 70927023808577) (lf 122056126218266) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4362313753) (lf 1135014320159031342) (lf 4362313753) (lf 4362313753)) (node (lf 1630403) (lf 1135017068803883080) (lf 1630403) (lf 1630403)) (node (lf 15369789637) (lf 90169080578056) (lf 15369789637) (lf 15369789637)) (node (lf 3277089) (lf 936856483223175236) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 9372081019704308629600) (lf 13758931085) (lf 13758931085)) (node (lf 1974385) (lf 9396289548) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 900827138058944536) (lf 1812127763) (lf 1812127763)) (node (lf 2023575) (lf 7084360455804573614104) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248672278) (lf 738675004706947098) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039993) (lf 7231970434992514236436) (lf 2039993) (lf 2039993))) (node (node (lf 8043618172539877081226) (lf 878300894658461736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 8265006123018195828766) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701903) (lf 1062958375723958342) (lf 69825498701903) (lf 69825498701903)) (node (lf 116061638501487749844697152) (lf 8191246171619522560036) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 55528894308389) (lf 1116999922052169780) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 9297969756748374245422) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 8707863116264642429008) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 963875882702389312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 9298023803242437673012) (lf 13490512069) (lf 13490512069)) (node (lf 16711983305) (lf 6936642381429482881036) (lf 16711983305) (lf 16711983305))) (node (node (lf 92919001325703) (lf 3195245) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466419) (lf 1135030260728823904) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9127780360) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 882783596853985294) (lf 2007219) (lf 2007219))) (node (node (lf 7822230218758660702340) (lf 878300893853155356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 16711950549) (lf 1112496871106445348) (lf 16711950549) (lf 16711950549)) (node (lf 70926889558125) (lf 9933160468) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12684861589) (lf 107214867365946) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 7084387486198430908456) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 1466496) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 999907975236206640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 954873081494143048) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399305) (lf 8855401031261475225664) (lf 14027399305) (lf 14027399305)) (node (lf 876643) (lf 7231862344203410636812) (lf 876643) (lf 876643))) (node (node (lf 11610988677) (lf 3424633) (lf 11610988677) (lf 11610988677)) (node (lf 101716973625493) (lf 1144040758518464614) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 16577036300) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 8707800029585975410702) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 1135014318951071772) (lf 1677910037) (lf 1677910037)) (node (lf 35738222026805) (lf 7379508363183486566428) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 114361222430768) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634616894) (lf 8707745992987516633114) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 855771350710796430) (lf 139651064365182) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575985) (lf 954865387127341114) (lf 8657575985) (lf 8657575985)) (node (lf 59930162520133) (lf 666607520231620616) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227925) (lf 891816088902877244) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3260753) (lf 10000343173) (lf 10000343173)) (node (lf 163834346553390) (lf 1008922874092453972) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794243) (lf 9298167929425630068808) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 8191246158425383026700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026924169) (lf 3211649) (lf 14026924169) (lf 14026924169)) (node (lf 1564857) (lf 7379400274593406222360) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 9530433550) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 693635715065659412) (lf 1040503) (lf 1040503))) (node (node (lf 32437673615379) (lf 1080950781316562974) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115557187765) (lf 7084306415907579953182) (lf 106115557187765) (lf 106115557187765)) (node (lf 16980287645) (lf 936856486645727300) (lf 16980287645) (lf 16980287645)) (node (lf 70926889590897) (lf 882795691481890852) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1297071879068287000) (lf 878307492533633076) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 55531042054213) (lf 1117009267364134996) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 999873890375565320) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195173) (lf 129755526299716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 4228243471) (lf 1026938375871692886) (lf 4228243471) (lf 4228243471)) (node (lf 1695823) (lf 9372081032898448162936) (lf 1695823) (lf 1695823)) (node (lf 70926083956785) (lf 7231790287708884205582) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7748434236364146507923) (lf 1008913529116033048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 8265006119719660945432) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 846761396367941658) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 900827139132686376) (lf 4093878299) (lf 4093878299)) (node (lf 139100905906333) (lf 9371846796239801221150) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825364418591) (lf 13288529990) (lf 69825364418591) (lf 69825364418591)) (node (lf 3252619) (lf 8191291207615796346916) (lf 3252619) (lf 3252619))) (node (node (lf 10773348927598900822020) (lf 878307492936286266) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 7379562416274619760686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007367) (lf 891787501600555016) (lf 15504007367) (lf 15504007367)) (node (lf 3440943) (lf 1062963869859545168) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 1026926277485690944) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614601) (lf 9150449853951027707962) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081577) (lf 8191020978444014092300) (lf 16712081577) (lf 16712081577))) (node (node (lf 13490135177) (lf 3342701) (lf 13490135177) (lf 13490135177)) (node (lf 417811) (lf 1035953267949748324) (lf 417811) (lf 417811)) (node (lf 1513271053890756680) (lf 1112479277309526028) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056371) (lf 7231970431693979353102) (lf 2056371) (lf 2056371))) (node (node (lf 5838675991) (lf 900805696709787676) (lf 5838675991) (lf 5838675991)) (node (lf 34638710399003) (lf 783720903631814684) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711852185) (lf 936838890433151012) (lf 16711852185) (lf 16711852185)) (node (lf 14020088513050675347516) (lf 8707601877799440515098) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2080595983) (lf 116561320181844) (lf 2080595983) (lf 2080595983)) (node (lf 17114341567) (lf 9298023796645367906344) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 76974940848136) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 13959299120) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 1008916280780783688) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876623) (lf 9371954901322555981888) (lf 876623) (lf 876623)) (node (lf 137454793089250) (lf 8707601870102859120652) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 1215997190170861574) (lf 3539321) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 6936804533563976614036) (lf 1135039060579942512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 806229005224329230) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 122055320911886) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410057) (lf 878294296917508126) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860085) (lf 8265006121918684200988) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794259) (lf 1466416) (lf 1794259) (lf 1794259)) (node (lf 1148555360443547838) (lf 8191246166121964421146) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999903581552427150) (lf 900827139535339566) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304824) (lf 900825490133680192) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930162274341) (lf 7305604282303086018568) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195163) (lf 12617515068) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1035944471856726100) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925259) (lf 9372026963314640552008) (lf 1925259) (lf 1925259)) (node (lf 139104127590605) (lf 8191291194421656813580) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358739894408) (lf 878294296514854936) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564851) (lf 7822131139562495524888) (lf 1564851) (lf 1564851)) (node (lf 1745045) (lf 882803943187972116) (lf 1745045) (lf 1745045)) (node (lf 2089207) (lf 8707601874500905631764) (lf 2089207) (lf 2089207))) (node (node (lf 10404369013426501156891) (lf 1134993976845107230) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021045) (lf 1008900885134966814) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135030266031145116) (lf 13154803780) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70926889525313) (lf 7305757420083579682852) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1297089473536032792) (lf 1008905281906409524) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 97926681115941660810297348) (lf 1135030262943416416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 7305757404690416893960) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 114362497499206) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 11745411214) (lf 1117010368419266646) (lf 11745411214) (lf 11745411214)) (node (lf 6375989319) (lf 693629112828510216) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 81373390077966) (lf 958563) (lf 958563))) (node (node (lf 46731190542357) (lf 1080947482781679640) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 8855337958876459368472) (lf 4362543129) (lf 4362543129)) (node (lf 122609976631495) (lf 936833390257528858) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599019) (lf 882786899415564308) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946329101) (lf 1008913530189774888) (lf 1946329101) (lf 1946329101)) (node (lf 9298023808194401632412) (lf 954857690277511208) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025097375) (lf 13959299123) (lf 123710025097375) (lf 123710025097375)) (node (lf 3482023) (lf 122056797306916) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499043) (lf 1008913531397734458) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 9298023799943902789678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999717) (lf 8707863076682223829000) (lf 16711999717) (lf 16711999717)) (node (lf 3309873) (lf 15838740588) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1080969473014235200) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 8265042170506912530496) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122792) (lf 7231817308207136849932) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1171595) (lf 3391859) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 1117018065000661092) (lf 1466515) (lf 1466515)) (node (lf 132506252353737) (lf 1112497969007476748) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056518695862450) (lf 8707745986390446866446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 1008892087766876188) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 900814493943660572) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711753881) (lf 12013830180) (lf 16711753881) (lf 16711753881)) (node (lf 16980549869) (lf 1062934181702926362) (lf 16980549869) (lf 16980549869))) (node (node (lf 52228882915343) (lf 125357413204068) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9372062974519473537064) (lf 12819226783) (lf 12819226783)) (node (lf 6778806307) (lf 6936615357632695353352) (lf 6778806307) (lf 6778806307)) (node (lf 3162383) (lf 129750962896944) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 1080973874818842696) (lf 11342766217) (lf 11342766217)) (node (lf 1679555) (lf 9298239982621621616704) (lf 1679555) (lf 1679555)) (node (lf 1639378441600868458) (lf 9395634188) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9961593105864873598982) (lf 3391869) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857884217955877012) (lf 1135043458626453624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 846775145766289422) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 9530507278) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094446217) (lf 878300893987373086) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311901) (lf 9371810766343270563868) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846151899) (lf 882808889044140092) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841377) (lf 8191291202118238208026) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6509813789) (lf 1035935128356700206) (lf 6509813789) (lf 6509813789)) (node (lf 1597507) (lf 1116998272247857216) (lf 1597507) (lf 1597507)) (node (lf 13134568224772871192612) (lf 693629117995892744) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326235) (lf 891820486949388356) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 129753983254668) (lf 1117009265149542484) (lf 129753983254668) (lf 129753983254668)) (node (lf 15906513101) (lf 9298240000213807661152) (lf 15906513101) (lf 15906513101)) (node (lf 8855504637150434525356) (lf 122055186694156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 878300893584719896) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 837764098891923480) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 9932529684) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 936830091722620948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6862900449933387776138) (lf 94569275416616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 1135001674701570078) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 936857586157355078) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 8707745998485074772004) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11208532131) (lf 1035926879670681652) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1144052855360962684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079461) (lf 8191237149027105013768) (lf 134706081079461) (lf 134706081079461)) (node (lf 3506473) (lf 999907977518104646) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926082057) (lf 3506533) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 1026943869671735392) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966989007) (lf 1112496869227397128) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 7305604285601620901902) (lf 1007667) (lf 1007667))) (node (node (lf 83418980732527781374738436) (lf 1134990678310223896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639513) (lf 9371954879332323426328) (lf 8120639513) (lf 8120639513)) (node (lf 16711868629) (lf 1112518860668239898) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 108861583835156) (lf 17114816731) (lf 17114816731))) (node (node (lf 86322065875085) (lf 1116985075893731368) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 1144008874627416104) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 135803645722704) (lf 140202699579551) (lf 140202699579551)) (node (lf 3383707) (lf 11006902308) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1116999922454822970) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9150620984139798331438) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128777) (lf 9127854088) (lf 16175128777) (lf 16175128777)) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 900827140743299136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477224663142137864) (lf 8265006135112823734324) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16712081637) (lf 78074720927756) (lf 16712081637) (lf 16712081637))) (node (node (lf 9740205152083657170948) (lf 3506535) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369155862660497448) (lf 1080987068958376032) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1712209) (lf 1112503466297262088) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 738668407435853838) (lf 2056437) (lf 2056437))) (node (node (lf 6641530511650192507012) (lf 878294296783290396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 8264852999531353325596) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 846766893926080548) (lf 14430052505) (lf 14430052505)) (node (lf 2072701) (lf 122055723565076) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 107214062059566) (lf 12684861595) (lf 12684861595)) (node (lf 4228341791) (lf 6862999535715749363752) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 15839158380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211529) (lf 999906875724562480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1135014321366990912) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 8265096213702441074752) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 84671790792716) (lf 1925227) (lf 1925227))) (node (node (lf 17985404941) (lf 3252619) (lf 17985404941) (lf 17985404941)) (node (lf 93091568025198314593337364) (lf 1117019160754192486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 9395658764) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 108861181181966) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1080971123422527516) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 8264925057125391384604) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253129368) (lf 135802839924784) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2089087) (lf 7305793443383040573466) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592731) (lf 138550008963196) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575921) (lf 864790096044884020) (lf 4362575921) (lf 4362575921)) (node (lf 15772442787) (lf 7231790284410349322248) (lf 15772442787) (lf 15772442787)) (node (lf 3326223) (lf 8191246184813662093372) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 3959808035) (lf 1144024269602144328) (lf 3959808035) (lf 3959808035)) (node (lf 1794255) (lf 9371900862525073948744) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 107761535320076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7600842271574514024582) (lf 3359103) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417815) (lf 5829873772398985314328) (lf 417815) (lf 417815)) (node (lf 1745107) (lf 1062947927880466446) (lf 1745107) (lf 1745107)) (node (lf 16443416757) (lf 8191048004439824875540) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 1008893187278503966) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696767516) (lf 9371954881531346681884) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16980386005) (lf 12617932860) (lf 16980386005) (lf 16980386005)) (node (lf 70927023743073) (lf 129752707727386) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6509797401) (lf 1144021519413788718) (lf 6509797401) (lf 6509797401)) (node (lf 1728707) (lf 1144024268058640456) (lf 1728707) (lf 1728707)) (node (lf 15369789605) (lf 738665114269679624) (lf 15369789605) (lf 15369789605)) (node (lf 3293473) (lf 8707863109667572662340) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 4228259887) (lf 1008923973604081750) (lf 4228259887) (lf 4228259887)) (node (lf 1941709) (lf 9298276037806919712880) (lf 1941709) (lf 1941709)) (node (lf 70926084186193) (lf 5682263785514463297550) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403094675) (lf 954870333587488792) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361316282518) (lf 9150395792063801491480) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104419007622332438) (lf 806234503587856410) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056315) (lf 7305757411287486660628) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 878304193193394216) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 8855301933377975222302) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701855) (lf 1062958371697426502) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 8707755005684329529380) (lf 3162371) (lf 3162371))) (node (node (lf 10773132748219717271556) (lf 1135014320561684532) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821735768226848834) (lf 7084387489496965791790) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1612353544697692198) (lf 8191246156226359771144) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3309867) (lf 122059750096976) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9371810779537410097204) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711983273) (lf 7231790286609372577804) (lf 16711983273) (lf 16711983273))) (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (node (lf 434227) (lf 1135030264486920288) (lf 434227) (lf 434227)) (node (lf 1513262256791076936) (lf 16577003528) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056439) (lf 999877188910448654) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 878304192388087836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622825) (lf 7084306414808068325404) (lf 16711622825) (lf 16711622825)) (node (lf 15101239449) (lf 891811143516471332) (lf 15101239449) (lf 15101239449)) (node (lf 70926889492541) (lf 738675004505620506) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861581) (lf 105564660129856) (lf 12684861581) (lf 12684861581)) (node (lf 12953575611) (lf 9297996775047603634216) (lf 12953575611) (lf 12953575611)) (node (lf 8657838175) (lf 2023552) (lf 8657838175) (lf 8657838175)) (node (lf 3326217) (lf 1062958370958917680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 954873085252239432) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646729) (lf 8855446067257749012544) (lf 1646729) (lf 1646729)) (node (lf 1007723) (lf 7305649320498383061004) (lf 1007723) (lf 1007723))) (node (node (lf 11611119757) (lf 3449251) (lf 11611119757) (lf 11611119757)) (node (lf 103915996881045) (lf 1144040762276560998) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151123) (lf 135799082319884) (lf 5839151123) (lf 5839151123)) (node (lf 7852564565) (lf 114358739402766) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910025) (lf 1144000076588236828) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026781) (lf 7084387479601361141788) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087579) (lf 122052099334192) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902398014) (lf 107762474844186) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999886538786652302) (lf 878300895061114926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 96718788228421268288241712) (lf 1116994973712973882) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162520101) (lf 693629112627183624) (lf 59930162520101) (lf 59930162520101)) (node (lf 3277077) (lf 114361826410556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (node (lf 163834346553378) (lf 1008922877850550356) (lf 163834346553378) (lf 163834346553378)) (node (lf 1925315) (lf 9371954905720602493000) (lf 1925315) (lf 1925315)) (node (lf 139104396091597) (lf 8707754992490189996044) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14026907785) (lf 3309953) (lf 14026907785) (lf 14026907785)) (node (lf 1515687) (lf 8264843990133075312664) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 81367283400724) (lf 14295916693) (lf 14295916693)) (node (lf 974951) (lf 6936714443421567451156) (lf 974951) (lf 974951))) (node (node (lf 50031738707987) (lf 1080971123556745246) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557187757) (lf 783720903766032414) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980222109) (lf 999906881429028932) (lf 16980222109) (lf 16980222109)) (node (lf 70926889590881) (lf 999889283538354212) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1297089471254331416) (lf 900818890849321012) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 55530236715013) (lf 1135023665873649748) (lf 55530236715013) (lf 55530236715013)) (node (lf 16443613413) (lf 1062924286098276360) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1062957272789778500) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79187223900077411688054791) (lf 3162463) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11142112670088899641358) (lf 1080981567642140758) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465223) (lf 135800021213210) (lf 5436465223) (lf 5436465223)) (node (lf 16175177937) (lf 7305577264003856629774) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220629) (lf 1026904287253135384) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 8855301930079440338968) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 846775146571595802) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 8191237155624174780436) (lf 8523833403) (lf 8523833403))) (node (node (lf 15944730714125) (lf 954870334661230632) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084401006900703232156) (lf 8855446048566051340318) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105784551419033653416149022) (lf 16577511494) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927599102173188) (lf 900827140340645946) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023060679) (lf 8265006131814288850990) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 8191291192222633558024) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 13959692368) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3195197) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 1026927930309902400) (lf 11342766243) (lf 11342766243)) (node (lf 1646791) (lf 9371810782835944980538) (lf 1646791) (lf 1646791)) (node (lf 16174882985) (lf 81373255860236) (lf 16174882985) (lf 16174882985))) (node (node (lf 13490266249) (lf 3285391) (lf 13490266249) (lf 13490266249)) (node (lf 1482931) (lf 1035953271707844708) (lf 1482931) (lf 1482931)) (node (lf 14027448521) (lf 135799081664524) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 7305757407988951777294) (lf 1859795) (lf 1859795))) (node (node (lf 5838659603) (lf 954848892238331932) (lf 5838659603) (lf 5838659603)) (node (lf 4094124059) (lf 810742501396086812) (lf 4094124059) (lf 4094124059)) (node (lf 16711950537) (lf 999889283538378788) (lf 16711950537) (lf 16711950537)) (node (lf 16980599021) (lf 90170288537626) (lf 16980599021) (lf 16980599021))) (node (node (lf 6375596059) (lf 123156846174304) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 9371810772940340330536) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 630578723212591112) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 1062971565098647600) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218129416) (lf 1026930679290298440) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 876635) (lf 8855464081656258527296) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 1216014782356905990) (lf 3187075) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 9002857885867424759972) (lf 1144046256076603504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 806234502782550030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 999877191192526862) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 107213927727134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056411) (lf 2023472) (lf 2056411) (lf 2056411)) (node (lf 140204243140798) (lf 8707755000186771390490) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8191210140077751713934) (lf 963877534318641198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953567420) (lf 954868685662224448) (lf 12953567420) (lf 12953567420)) (node (lf 64328208785445) (lf 7674539163777948139528) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244315) (lf 8191246189211708604484) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 1035944475614822484) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634058124478226382986) (lf 9372062992111659581512) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 8707800028486463782924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13959807116) (lf 94568201674776) (lf 13959807116) (lf 13959807116)) (node (lf 1466535) (lf 8264852997332330070040) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 1112496870032703508) (lf 16443416773) (lf 16443416773)) (node (lf 2023655) (lf 90169885884436) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426366930962) (lf 1135014319085289502) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399599773) (lf 1026915283644481566) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135030266031079580) (lf 16577495108) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70926889394241) (lf 103365099356196) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1335331) (lf 1008913530995081268) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1144037462198173792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 8191201120230085984264) (lf 16443547813) (lf 16443547813)) (node (lf 3375401) (lf 936857582734803014) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355901063) (lf 3375461) (lf 13355901063) (lf 13355901063)) (node (lf 12752117902) (lf 1135024766928781398) (lf 12752117902) (lf 12752117902)) (node (lf 5302181903) (lf 806229004821676040) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 6051225688587089690638) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 1080971123154092056) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705081) (lf 9371846792941266337816) (lf 8120705081) (lf 8120705081)) (node (lf 9076798001593970114710) (lf 936847139119169562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7674737328758622568468) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878293) (lf 1026927928699289640) (lf 4093878293) (lf 4093878293)) (node (lf 9298010295745849426076) (lf 1008900885806055464) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862815) (lf 13960110160) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 999889285820432420) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 1026927929907249210) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023753) (lf 122054918258696) (lf 15504023753) (lf 15504023753)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3326269) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 1080971125838446656) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 8855337980866691924032) (lf 14027399365) (lf 14027399365)) (node (lf 1080990369708572840) (lf 7305604284502109274124) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 1135032463510175844) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 936847138179645452) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1008913529384468508) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 1116987276057837596) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253227720) (lf 98417297588260) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104664527037) (lf 10335158298) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572064459407374) (lf 131952939196528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 864786797510000686) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 78074452492296) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 1048624) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 12416524453) (lf 1117002668079775816) (lf 12416524453) (lf 12416524453)) (node (lf 1794253) (lf 9372026958916594040896) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517284) (lf 7231970430594467725324) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 466995) (lf 1144050654123114616) (lf 466995) (lf 466995)) (node (lf 1531287650685304900) (lf 882803942785318926) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549845) (lf 693635709696950292) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 864777999202385950) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 8265042150715703230492) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070875) (lf 891816085010481203) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841345) (lf 8707800036183045177370) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362330137) (lf 1080971124630487086) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 1135012670757371968) (lf 565315) (lf 565315)) (node (lf 13134604253569890156580) (lf 7231862342004387381256) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473695) (lf 8191291225207982391364) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129754989961356) (lf 1117009268907638868) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027432077) (lf 9372026976508780085344) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368015970476) (lf 999876091680899084) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 864774700667502616) (lf 1543675923) (lf 1543675923)) (node (lf 2023615) (lf 864785696656195608) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 12013699092) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264583224) (lf 999880487445331988) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8043492070650799079562) (lf 94569274826792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 1144008873956327454) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690034775) (lf 1112503470458011718) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926084087873) (lf 107763145932836) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15235063971) (lf 1080962875944468532) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 6862999539014284247086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 8707745983091911983112) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522857) (lf 129755660517446) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740061028098481635332) (lf 3539301) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688745) (lf 1026943873429831776) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448463) (lf 891787497708085256) (lf 14027448463) (lf 14027448463)) (node (lf 811091) (lf 8191048001141289992206) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371454885892) (lf 1135014318682636312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 9150666008041444212760) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 10335182874) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 891794098670321684) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186389) (lf 1116999921246863400) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592303) (lf 6641611585233067819048) (lf 4362592303) (lf 4362592303)) (node (lf 140202699514015) (lf 14898937907) (lf 140202699514015) (lf 140202699514015)) (node (lf 3424519) (lf 882808885621522480) (lf 3424519) (lf 3424519))) (node (node (lf 125906229502117) (lf 1135014320964337722) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298194936729743179822) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175128745) (lf 639588116121894924) (lf 16175128745) (lf 16175128745)) (lf 3506485))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 954868683447631936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614661) (lf 8855301945472603127860) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175112393) (lf 639588121490604044) (lf 16175112393) (lf 16175112393))) (node (node (lf 10268778631) (lf 3539303) (lf 10268778631) (lf 10268778631)) (node (lf 1369155863667154990) (lf 1117015862219309152) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750412361) (lf 9127223304) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 7231862345302922264590) (lf 2007267) (lf 2007267))) (node (node (lf 7822122132367603810436) (lf 94568470110236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 774711505353768988) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 846775147242684452) (lf 16711868569) (lf 16711868569)) (node (lf 70926889607277) (lf 129752305074196) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 103914386137229) (lf 98967590363188) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341883) (lf 7084360464600666636328) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 16577822828) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1062957271447273520) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 1144019867797536832) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712329) (lf 8855392024062220468288) (lf 1712329) (lf 1712329)) (node (lf 7315742819) (lf 693631317019148300) (lf 7315742819) (lf 7315742819))) (node (node (lf 147336437276676) (lf 3375481) (lf 147336437276676) (lf 147336437276676)) (node (lf 93091568007182266614972436) (lf 1117019164512288870) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107603027) (lf 12013633548) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 891790800135438350) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 1116978478823964700) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 8855220867485170778140) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867118911640) (lf 108856349188144) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023595583) (lf 7674728324857902694426) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 122606218043535) (lf 138551552737404) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567473) (lf 1135006073687605300) (lf 70922862567473) (lf 70922862567473)) (node (lf 8634112179769926238370) (lf 7305577260705321746440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178773) (lf 8707755018878469062716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 163831125229602) (lf 963886877818667092) (lf 163831125229602) (lf 163831125229602)) (node (lf 1925327) (lf 9371909869724328706120) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 882782501369053196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722761) (lf 3383707) (lf 9597722761) (lf 9597722761)) (node (lf 93696104730989123072213014) (lf 6198808653873847435288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 9529876494) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040562678857908) (lf 8707556838504631844884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437539397651) (lf 1008913529518686238) (lf 32437539397651) (lf 32437539397651)) (node (lf 11658900734477227950108) (lf 9372062967922403770396) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15101239453) (lf 891820490371940420) (lf 15101239453) (lf 15101239453)) (node (lf 70927023743041) (lf 1062934183045595162) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6510092317) (lf 878304193998700596) (lf 6510092317) (lf 6510092317)) (node (lf 1859779) (lf 963886880033259604) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 882780298319101960) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326241) (lf 122058944790596) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 3288719375) (lf 1008923977362178134) (lf 3288719375) (lf 3288719375)) (node (lf 1679501) (lf 9372063014101892137072) (lf 1679501) (lf 1679501)) (node (lf 70926084186161) (lf 666610813397794830) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161191059) (lf 963853892469833752) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 7379562404179991855128) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 84665818284058) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523849851) (lf 8191201126827155750932) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378261) (lf 864783496760524840) (lf 1946378261) (lf 1946378261)) (node (lf 139100905971885) (lf 9371810767442782191646) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938719) (lf 13288128563) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927599102173218) (lf 1144013270727770164) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98530627489893313900199942) (lf 9150422825756193669166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 8707754990291166740488) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326251) (lf 999913475076243536) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 1008911878976176192) (lf 3154452519) (lf 3154452519)) (node (lf 14027399367) (lf 9371846808334429126708) (lf 14027399367) (lf 14027399367)) (node (lf 15369576617) (lf 7305577262904345001996) (lf 15369576617) (lf 15369576617))) (node (node (lf 92919001325701) (lf 3260781) (lf 92919001325701) (lf 92919001325701)) (node (lf 483379) (lf 1144037459983581280) (lf 483379) (lf 483379)) (node (lf 1513271052884099144) (lf 98415418540040) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056419) (lf 1062927584633159694) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 864776899690758172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 8264898035527627112476) (lf 16711622809) (lf 16711622809)) (node (lf 16711852233) (lf 936838887815667748) (lf 16711852233) (lf 16711852233)) (node (lf 14020102025499227619436) (lf 7231862351899992031258) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 846763051944411276) (lf 107215270019136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 7305541231908302716936) (lf 8657838161) (lf 8657838161)) (node (lf 3178765) (lf 13288128560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 963880284506996808) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 647235) (lf 9150593972437638709312) (lf 647235) (lf 647235)) (node (lf 15906726115) (lf 7674584201973245181964) (lf 15906726115) (lf 15906726115))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702859460773) (lf 1117024658312331376) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 666610813599121422) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 936826796409225230) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677893641) (lf 1144021518205829148) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311931) (lf 7379562406379015110684) (lf 68723839311931) (lf 68723839311931)) (node (lf 12765696389844703002650) (lf 135805524607024) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204511772894) (lf 882790197950447642) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 999903581552459926) (lf 878304193596047406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 1135009372222488634) (lf 106115624304824) (lf 106115624304824)) (node (lf 55531981545509) (lf 6936669400828223897608) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375385) (lf 122058407919676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1026937272601968724) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 9371972920119112007752) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 108861046964236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9530605704) (lf 878287699444989976) (lf 9530605704) (lf 9530605704)) (node (lf 1515671) (lf 7084261376612771282968) (lf 1515671) (lf 1515671)) (node (lf 1745093) (lf 846758097833058324) (lf 1745093) (lf 1745093)) (node (lf 974935) (lf 7231862348601457147924) (lf 974935) (lf 974935))) (node (node (lf 10404224882845128286226) (lf 1116979578335592478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187741) (lf 864785697058848798) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135030266031145164) (lf 1062957276212330564) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70926889590849) (lf 11006246948) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297089473536049180) (lf 900827139937992756) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 11953868501719538221060) (lf 1144030865128407124) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676933) (lf 9127198728) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 13154385988) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3277151) (lf 9597689991) (lf 9597689991)) (node (lf 104465350049934) (lf 1080981571400237142) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376005711) (lf 135802302988339) (lf 6376005711) (lf 6376005711)) (node (lf 16175169744) (lf 8191020979543525720078) (lf 16175169744) (lf 16175169744))) (node (node (lf 29138736029715) (lf 1026927927625547800) (lf 29138736029715) (lf 29138736029715)) (node (lf 8120639541) (lf 9298023787849274884120) (lf 8120639541) (lf 8120639541)) (node (lf 14967038103) (lf 882803943590625306) (lf 14967038103) (lf 14967038103)) (node (lf 8255135803) (lf 8707745989688981749780) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 963877533915988008) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697964) (lf 837764099965665320) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862871) (lf 135802974634054) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326211) (lf 936838891037130788) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552483) (lf 954870335869190202) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489772093634) (lf 8412580084404233699374) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108012517094375590) (lf 114358336749576) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211569) (lf 129757271130206) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 1035933476740448320) (lf 11745435815) (lf 11745435815)) (node (lf 13490512009) (lf 9371846811632964010042) (lf 13490512009) (lf 13490512009)) (node (lf 16711753897) (lf 666609719254876172) (lf 16711753897) (lf 16711753897))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1532083) (lf 1080989267981631588) (lf 1532083) (lf 1532083)) (node (lf 16174948559) (lf 846775145632071692) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 103363622961166) (lf 1859763) (lf 1859763))) (node (node (lf 5838725143) (lf 954870333855924252) (lf 5838725143) (lf 5838725143)) (node (lf 67624059232283) (lf 837764099160358940) (lf 67624059232283) (lf 67624059232283)) (node (lf 15101141145) (lf 1062947929356861476) (lf 15101141145) (lf 15101141145)) (node (lf 139105067180221) (lf 882790193923751962) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2080563215) (lf 123158389948512) (lf 2080563215) (lf 2080563215)) (node (lf 12819325087) (lf 9371846801737359360040) (lf 12819325087) (lf 12819325087)) (node (lf 1843409) (lf 5460875831733246869512) (lf 1843409) (lf 1843409)) (node (lf 3293453) (lf 14898937904) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 1035937878545055816) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972610) (lf 9371981922920320254016) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68727060930661) (lf 738667313292935180) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1216014783430647814) (lf 3219847) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759956) (lf 1144046259834699888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 78068748517390) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 129751902421006) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 783713205909569566) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 9150449837458353291292) (lf 35738221977629) (lf 35738221977629)) (node (lf 1794203) (lf 8590352432) (lf 1794203) (lf 1794203)) (node (lf 70927023841401) (lf 108861986488346) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2080612377) (lf 1008901983371526190) (lf 2080612377) (lf 2080612377)) (node (lf 12953567416) (lf 1008911881190768704) (lf 12953567416) (lf 12953567416)) (node (lf 13134604257418382426180) (lf 8707556831907562078216) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277083) (lf 8707755023276515573828) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 103365704188044) (lf 1080980468130512980) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027432133) (lf 9372081006510169096264) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368016167116) (lf 114358605185036) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13959807112) (lf 107213927677976) (lf 13959807112) (lf 13959807112)) (node (lf 1466519) (lf 774711505085333528) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 936847138716516372) (lf 14295802005) (lf 14295802005)) (node (lf 2023639) (lf 882786895388868628) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426501148690) (lf 1144001176099864606) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021037) (lf 1080958479173025822) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135026967093543068) (lf 107764153057348) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70926621089889) (lf 7305793448880598712356) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 303139) (lf 1026919680415924276) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 1135043457082949752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 103363220307976) (lf 15369543845) (lf 15369543845)) (node (lf 3408169) (lf 8707863110767084290118) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (node (lf 104465350049934) (lf 1144031962425442390) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989263) (lf 846775145363636232) (lf 6375989263) (lf 6375989263)) (node (lf 958515) (lf 693632411162066958) (lf 958515) (lf 958515))) (node (node (lf 46732801187861) (lf 1116976279800709144) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 9150593950447406153752) (lf 3825541145) (lf 3825541145)) (node (lf 15101255893) (lf 936833392875012122) (lf 15101255893) (lf 15101255893)) (node (lf 16980598971) (lf 8191246162823429537812) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878285) (lf 1035935127954047016) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808193998979228) (lf 1116987276863143976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612375) (lf 16577593424) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 1080966174479351866) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 8855337970971087274030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023721) (lf 129751499767816) (lf 15504023721) (lf 15504023721)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1116998270033264704) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 9150485886046581620800) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117019166727536808) (lf 7674539165976971395084) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 1144039659006836836) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948553) (lf 1112503466565697548) (lf 16174948553) (lf 16174948553)) (node (lf 8389599349) (lf 882783600880680974) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 1026906486276390940) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 1135001674567352348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008923978503880856) (lf 135800692932644) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549821) (lf 7231970438291049119770) (lf 16980549821) (lf 16980549821))) (node (node (lf 87421577519247) (lf 131954482970736) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 900815594529030190) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 639585922467348488) (lf 15772459235) (lf 15772459235)) (node (lf 3244303) (lf 7305793462074738245692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 11342749833) (lf 1117002671837872200) (lf 11342749833) (lf 11342749833)) (node (lf 1925325) (lf 9298276011418640646208) (lf 1925325) (lf 1925325)) (node (lf 1639378441600868452) (lf 7305757406889440149516) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (node (lf 466983) (lf 1144050657881211000) (lf 466983) (lf 466983)) (node (lf 1531270608053633044) (lf 891811142040076302) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549813) (lf 6936669407425293664276) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 878307491057238046) (lf 12416393353) (lf 12416393353)) (node (lf 11658630518499585720348) (lf 9298059818845317169180) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14698569883) (lf 891816092325429308) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808625) (lf 114359544709146) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6509813785) (lf 1116988374428614702) (lf 6509813785) (lf 6509813785)) (node (lf 581699) (lf 1144019870012129344) (lf 581699) (lf 581699)) (node (lf 13134604257418382180388) (lf 7305649318299359805448) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178785) (lf 8707800059272789360708) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 1135023667417153620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679557) (lf 9298276029010826690656) (lf 1679557) (lf 1679557)) (node (lf 9298226494919463764140) (lf 129751768203276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1812111379) (lf 878307490654584856) (lf 1812111379) (lf 1812111379)) (node (lf 1368215) (lf 1135001674298916888) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 16577101844) (lf 16443416725) (lf 16443416725)) (node (lf 1693423836756623416) (lf 1062930883168043028) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8043618172539944263818) (lf 107213927809064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 6862972508620426952734) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 999907980940656710) (lf 69825498701911) (lf 69825498701911)) (node (lf 116061638510497148659695680) (lf 882795695508586532) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 1017911383462019235) (lf 1080971125033140276) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 107761266884616) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162411) (lf 1062958372301406278) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3359079) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 1035951068926492768) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 891811141637423112) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 8707556835206096961550) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 1143997877564981272) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 6198817663272125448220) (lf 12416622761) (lf 12416622761)) (node (lf 15101255881) (lf 12013748250) (lf 15101255881) (lf 15101255881)) (node (lf 16846250171) (lf 8191291198819703324692) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 10537361557) (lf 10537361557)) (node (lf 4362592287) (lf 7084333443002902364200) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 14899634270) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457287) (lf 12616958000) (lf 3457287) (lf 3457287))) (node (node (lf 125906229436549) (lf 1144016569262653498) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 9298276001523035996206) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999689) (lf 7305550241306580729868) (lf 16711999689) (lf 16711999689)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p34336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc15c4279813608341078279136d40f685490b8954b279c07b8a60934b2a9481e49078542434c85590b30726235418389a507651ffe36489068eef1ddc3ff50df851a0a9286dc6d321b53b1604e809921be384c0b48ec4a1bf027404d8199032a399286ec4a50dba13044548853917a214a86dc6f10e5d436625080d4a1af0d6c1da50d58b2206b246ac8d521a7026c04c90d18b2e0352867c29506ba0bf435f82b69473290c39f8a38a19b1bc436985910e5d432e37886d30b22411a864c8c7114d431e0de90c112a509e61ce8278a18b225c3ec50c389424192860c09d013615d40d650bf852e1bf419350bd858e20043bd88a70db942ee04c825d0132009c00a864b040e095a85cca270eb62a3a455c8ad115542de1cf84e90b0142ce8598a8f0e6e2a2a859c74d0e822b024adca830e7e2a3a46ac2a108a21104012801511aa1544859818b02161104228854f0d7e0ed4854825f132a283c54787590de2256c54150b38542235422084510a9e154404e80992166063a12fc099004e00543ad89f1131a1afc35d871b040e097a859c36306d642ca85ac1bf12790aee14a82ba91ab0a8426984d111a942a63a08743141d426614b90989d7f1bc43914e0b8fb2225c457491b81322ad448d89a893e342d4854491b8c9e097246ac4510882027404c88d5031e155482690b712360ed485a491b813a02640c789d311d2246c4f880f10662382c0b48ebea16f027404c818f052a0adc17e90b511d2246c0e18a0ea16b1d5c3a0875b144e263450d86f112b7193c391490f8c921c8a46ac9a50a9623544b8875b12ce0d844ad48d586521b2417c90b511aa274c474891b051a1a9407882a5120f1fdc3b888a90db923563ad890f06c2241c0e288d4921f23740e2890ea16b0d741b390b3931a1d6c4ca50b18572171410249a588a211042aa90ab06be2692857c6dd054642b684988a8a15742a4545874f141d42a63a6875b144526964ca874d1349429e1cf81aaa14b134c08641b1872206aa0d6c1ad05b606c281ec6d32079428e252877510b21302850c791116e1f020dac39f03692a1e54382fd07660e440df894e90431ddc410509f87260eda84ec5970aa1426e2cb854ea1330e3418f41b5813a026c09281b4a12f0bf4362829506ba134c15b509590c6220e44b888291331dec44c86828f5f415c3d75093917a1fda848c6fd0e65423e3bd8801058d4236463887ea07b0e4c378903d0e65422e3ae8745144d42261c9908294cb0e4c81447358da61cd2518ca6514fe0f8c518503d88a2112404e809b0052009c00e80150b0240f40d550878d860ae2842c6f121071b4c3984c7f87f631fa840c5070b0141e63699078a0ff164439942a18542419283eca1f0eba2a1a150c2a10cc61124220842720e941ee10085e0a0f30e7439a507787c63bea83ac597094506d62bd81b4a0e7133c1ec5071852e1b4c37e869aa0df1b347fa506d942e284c5059067140d41ae398906985a61a6a833c3e307963ee2830c29505692ae603c80d085730a5415c42a1a0b2418404d8099054201e40674aa589fa1542534c8e911f61d5446e498388821552150d0650cda109c04c8027002a0a8437186050dc2260c12e825b040e0d9c1b28451088227862508554933329a41e58a46930f114422085569307260c4ad8015004e0814220845113c209ec4c6899909422a940f18987052a0ad41ae835b0aa92a9604d82671d11278600a8027040a110401483db13323d3c0f18987052a0ae44df8dc70b6637324dfc01d002a25ee09e80968543419c832866d084e12144bd8aa5147a187c4df820f1342026412e825b065207840fe89e1051a0bac11887d70fb61dc43ba87f710720a8c15084030d561ac41f18ab914b629c41b584fd124e03c447b5067a0ca19b42fc85f11342419c2508a86a0cf0264013801504ba096c103835906ce287c3aa8ab8a0cb026c04c80d4a0c31124220809b0132007400a8aaf20c2418c04b851909460352831c09b0132033a830c09b013210b421380d2a0bf21fc46387d4a0bb1d2450d505b8c5218ea82cc09b04e5415e463885c84eb1bc4398427384e60b6413a5055879e03ec829c82b0f5b22543d650518a6e0572159c2950565413e5868b8706622e2a826c2970dee0c921dcc297063d0ed61dc82cb0769412e6198c5d0eb23182632cc3918ca1cf4633504981ca0572823c3930e65411627683f0a0872234820c8a51051139e36784e69fff01547ff43f387860fca81fcabd150e1d2450f503d823604642c08451006140ee01f80a320730a143c888b70fdd40de45a87de8ed7028c3c9876b10520f423f2c3bd0b66011c1e8476d8eda1f9281ac047077a0f440f59033905a1f4643887d0a06322dc3f0502f816e403e80787e0a01700fc80580a2a05b011c11483fd2057018c0405029860e0eda813c8bd113520c645a8830a04b18a431c5023918e2002810c7df116a1e3a80fc067016d40761cf86f12005406e05b90198866092280bc78f202b22d43cd5013916a1ec2808c7b3201f22dc3ce500d912221c43cb500b83d240263c987cd914a1f32803c6a90e21401625284e2a0071b4c2ba8732a0030e6437e83229fff118c1ed4ffd8da63fee10f85ee823f13d408f85269ff316642dc4261815a09827fbc2e906560eb27fac5990bc92b9617482f315c9) (ReplayFast.packedGroup 6 0x27404c8015003a026c06a80cf093e128404b89b702720704853893691b3184c46c48e7915a1fe2470c0f521bd2036463880c91b3026c04c80d5019e127c25080910a4a06d43b888e911a307044684771837a07244a246df8d921b7a13cc39b04dd034e01390c301a5009e01380d304f2286c04e809b0b2215240d689230372252a152c6c921b909e62a283b514ae1524491809d0136009400a835d021a277407b8591035a3b144a5402781a6151401380d32196009c12f82790c1a0ed41b089a10e7e26a213cc25f004e034c2a484410052009400a83dd04f21cfc4968a61153e0a9428b8a3907961dc4086835d07691dc604e8099219e2a94301ce0d02d23b02152ca610d4624b4364809d004a005408388ff219e0bec07989e70dba0a3445487710fee0a941948331209a27fa13cc54908a21124012801511c206443018915020e433c47386170a02161447688d9149e28ac13c8a4691db152448f891304f2246246ccec501e603dc46c48e7804a0054083809d0136296c49388f70b2203cc7648e7303363c12301c029088200541ee8549013a026c01286010c06296c54c8927147a0f2c473810711ee16440798eed1d82066c73548e7957a06442288449013a02642818a710b0a15ac79481691c85238604e809b11c2180447848e18a92009400a8915020e433c224801d11c20fe41f986190a02239c13c89d71526293c47680f520ed239e0128015020e00a422083dd11ce2464523899901e63bc248ac5190a2e1862470c549013a026c0128015020e433c470851511e343544a748e1804a0054083809d01322734515891311c203d4398ce1502d23b2213cc4490052007427083f7088200541ee8549004a0fe430c8519020e433c39883e304f11cc64ed8a5311e203d41e58ef084f3027404c8e4f1f723cdc77d83cb02da2452013c27901a6097c22484410052007400a8027127a4074513873f143e185c300850b0a02183450183f107b241b2013c27901a6097c2298451089211040148027004a007400a8191133a287c30b86010a1614043068a0307e20f6450b8a0714161cc450983e3144e16141e5856b1f69267613c80d30e7e433451349958b821a6a4adc117094a139242ed0ad21bd09e606990cd04f11dd63ba885909791cc637886d30b4e1864359850b0a0212d434d82d320fd09e63a3875901a6097c22484410052007400a8abd0c2e180428585010c1a0f6c52183f31556298453b9067153d034e13c80d310ba097c13c80d312b61b4435986010052114c013860d0e6109d6369839304e9034e069836104f226740698361134a26524e4c427094526564d087571329269612f82790882112430b84a320c9263633586671fd121fe14686a510fd259e276858091ab131434d427981a61c7c13c487f8d920bbc85742798052114c013825f0c1217f42d3861310fe0b44182827911e521fe12f861310fe0b7436983b711e521fe12f861301a6235443f88f2920f090c16c83b690ff0d8c30480290bfa114c01385a7076e0b4c4838451088221fa483c7190d3523560148453004e097c30485fd0e63169c13cc6f10e6209e4834487f898a154213cc6f108a2112486d90b70e61034e12f80d30c26034c12f8279052a0bfc35f82b710fe134c48340d384be09e414a82ff0d7e0ad40fd81f7056e114c22884410cb61c8c26986f10aa2235407f80d312b62a1c47b40d38892110430b84a301a5256e4ad8a83155e1d6c50d495ba0fa256c3ab8a0e92b71d643ad8a8292371aec487427984f21144220855104f2418c04e8099004a00540c7813d0215241e30a852691e740f481f42798a9609e246ac95b0eae1d0455a485d8ee6283c46a8a8e8ee7422c82e8ab481a7026c04c823f01a509e635e809d209a097c2298029004e09e43b986f10e46131442e88f30c9e2682479caaf20fa0c141c983b090bb1b4c300860d0b4e41aa3b9c25f08a211240128015076a40fc287851309f604142bf86130c0221743b98a0f11ab1d1c541485d8892007401483f113fe279c4968a77148623fc555833101e20f8c77247738e8a23cc53689dd124627dc078855f06623b9a13cc09904f21bc438a877304ba26523b9c0990e8209744d442798d7a1dcc391908904f21d5c3a0891a84f32a3c39f82788ee740f4378872313e2283c3ac82799506193c4ca425f8542241c13c877310ba097a43fc45108820a5435f830110fe0ada42ec9070542434c3b9903d0de21b4c13c875b12ce1d5c50d88d508a21104013801510ba272414a86bf06020da41b38551098a134c858869a90bb0ca417c86c901320a3435286dd131a22a432787710fee0a8c0f0825a8ee70a8413c890721a623543b98741076a0d844d447d98d921a8c80286dd0ef7432442e4773860e0e4c3b9836307651dce2288441134909e648390d311aa0a8413c877b151e1cfc541877321a62354483827908a21104867909701fe15423b9c773217626523bdc30707260ecc3b9c361132909e615090d312e20be448388d50d92026481e8a0f0da61bc43ac8a8304f242cc3bd86dd115e1dcc3ec822d03c22654327825a90ff03fc08085508ef70be436486730d3a1a8435186a514f6292c4e984fd0a220a54180810121520784262822d0d361f542ce877b14fe28c443f85e6a0470b1c81187d4a16709ec82c89b6a153)) (q (ReplayFast.packedGroup 6 0x4a4097829d1dee0624269810e81c7295c0c8843303462a7c1d280e302d63cd479c863b0b1e222c45b87c10fde211c338c1d1051201ec24940e3874a10cc0718f351e7218ec2c7888f039e0c4e44a87c281c710cc21880e30ff218ea071c3a508de10c47ef8d651ac2163c0e787c10f8a22dc43887b3102a1fcc466815302a20d2414382890ec20c4c18b80df01c6083c11582290e5a23243384a9f94ae06440d18a9f156a05ac5554ab5818e36ca557c7ef050d2aae2198a0f0c76031c6f34a9f874a295c0c88a9f154b05dc0b58e1c953f10cc54f8e1d13fe3cd254fc4330862283c31d8e4d1bce244c0528ef90f2e1e3c3c8804b10e222d445b881b0f621f041a4815103960a7406d81291533134c0854a0f88621fe650788888ce320143fc82c70ce20a9a549c48501b1232645688c894af295c7f04a8f82ea3bea545c31504952a1e062806f01b1296e219888b0c76296a52bc47114ae3a92538c6bd0e45295e5388a57018e374c1da83a7018e163c2378de5090a16445214a5794e210cc52b863b111622dc42387ef150e163c1d5849305120fe420082291f3e3d4c541c3c108c601545414a87876a10cc52b863b111622dc53880990fde11ac1d3828704c603140098023108e11bc24284670b1e124c1fc8401148616448398fb49507175c1ed4a718866295c31d889110e21e5c2388a711bfe3a5451380a502e200f40b28e7b1cda29fe04e8a7a94e310cc52b863b111622dc3f7848508d629c253dc0e520a129c604d80d900de29c40624a77806a289a538c26314db0eac1434a579f4e0e9c52b8485076a163c5214a6981363e9c2358e4d14b622dc3f782870512098c11180c5003e004c010806f1bce00d411480a31eca1e5c438881b14c205940b890511e6929861a4829d04ba080252dce4d0f22294a52bc46f0b223f5a529c1770149293e072853d02b9292e03d81d2948f10cc31d8fd6948719bc6164a3d8f22222c219863b1bce393451cc035014528c62498289145726644264a278866281a511c6d70da615fa50fc29d040d286e01a8080922705a44a580df12251ede44a87b6942f134c0c5855294271e3c507c8b50f620c540a94a0b809e025a001c889112222d443887b10f2e000a503c9f1014527fe31d900d014927de14d8299006127c6806863a93cf08a40f249db90e2224431d49d784460a224d4c7050c75266643887f292af010447b423b804a005c23480ae827704ec11d82e48277090409d809692a7016422f894f89ba0f624a5c03d02e602824a2c2111fe924f601e80a7201a18e2498c871112124b623180ae922b111c227858091f71b4c1cc90908e671b4c399431f86ae0ad637b872283e70a5c1a882b7056a0c7c02b81f301ca00c2474c29501fe0c0415b42a1852e0a8246ec1d72015210e421843691b3209c42348d18082028c3c3c48d0ee71e6440f884e85430e5c18f41b5914a1e1a0d8c4b70a9d009e15081b50136026406a8593013606d404c80cf01aa009c00a801d085206c484f8307060a025a0dac773013a026c0d688d8804f1dcc01381b50542288c5458ac10e923e723b8c79d089322dc44541b5935206d2150c0d31f3906d60da8f9d0ee626640698952836b3e7401384510892160c4988945127a1d244ab4027a0ca06d401390c113ad009e15087710ee6009c46890c711f5009e7ce81b50ee6009c51142a18132026c15080d491b324c44a942a1854243043b988d1129e254a468cf9d004e06d604c8015003a026c46890c30ee206d406a80cf093e27c404b48d1a1860a867ce877311a20a840698a2285433e7404c809b0eb6033c04882a091a33e743b980d315151dce4a590650ee6237446888e9141e236446e894b11d2283c547873d1f392346220844911a2128a474c8e90ee523763b988dd11d30c1c4ed48dd8ee63e743aa873b11ba252c3828451089224f449690811261237604e809b023624540d5839f144d234604c809b0126033a3b9d0651296275c33189e713ee1dcc7ce477191a2283c3b888e891a327fc46888dc93ff072485a49f7929641944eb89e7093e005400e80990136033c04b89f1036a1c147ce88d914d242d450749f18c2614920d8c451013a112404d8583036215fa4f3c94b20ca275c04c8015003a026c067849f012e0c144edd09f13b506c627781b093bb134c0c749db929611442248f9d122a160c49889450e76255a4ebc4410132112404d899d894610a4067494f8b2a24c24a5c9991f3a26a44ce893d20ca12844a587390e96255c4a789d387260c241db49cd847e080218cc28f028a0c624dbc28f063126a604e809b035a02642ca80d4934b027404d89a1859e0b2c0d54915813a026c48a499d8132026c7ce87530e7a267486090d9156926767ce875313324194250894a918b231c462499992621654832497181360352498c09d013624c478c81931d1924c604e809b032a066473b492da156287a493c52d03360542479c2db076d1dce479825f0c261dcc541492381be054248fc8ed0145000e050800302a124663ce8827916e209a48ac391076e0b3c0d5491382a2404c3c748f791ee028247fc4d30aa123de1e788ed8f32207c41748d991b2097c4768f9c91e321b445a884491db236404e8099002a007404d88ed04f60354067849f0942025c4b881390382429c49848eda0b2) (ReplayFast.packedGroup 6 0xf042128952942705ac2188a1314a537b61d28099018e37b4143828904c6088c11480c51ed6007c0098021040202b482883151e7538b60b581751d8538765b28bb9037637fe0568b349bcf11cc2368a531ca5378e022842f025e0ff482a4db3911622dc423400380063ea23d4c785010b22dc3d44083810a00040414d6585b60eba001c0031fb923de020842f0aaa153c0b284b711ed000e6b280029b1f106c2514d658e1a3f826b0c0fd0f5722943d54861915a21826afc21704e10c8614b8320971b04bc3fc8b8983962b063d888b50f7d2af60e98ab5909e1f1e40f87c695572ea40568b2c950f026c5434aa5874a073a54fc0130042097410242ab85560b92530c3b51631253e7e9879b88de3f623b0c1910683099c059400380060d047d187611d2a3e9c4a78e3f08661e6c45a8a47911218ea3cdc4771f4a14c42c9845d08d61e6c3d88a470aaa154435e8a610322099c0598061019a374a530c5311d7e160a523c1650312060c7728f2103261fe24a7ca2714ee00cc020803d1ba63e7c77283c1083e115c4a747e1805a11523efc129020d0d063ef817502d60e940b28a6101321d841a084770866099c14387ef116e222c3f0863b148e092c79a8ef90a7a0c44072816095331bdc1904a8b88aa20561e3869a868302642198ea31cf60d0473647df94c21d8454583a501321d8421982870fbe1fbc3f688b7116a222c3f088150f3618ec1a28ea31e6a0c4423b8249148e002c29e80b30322060c0af4a8b84ce3a92534c267050d29863b0800314c205940ba8aa502ee383c04e8e491bfe039422c853708ee058472585930aa2155426f82b494c31d841d28a61116e1fbc143843314d218ec44888710f2e02941338dfe94d3099c7514a618866222c3c8863b014a393252dc8b71029283e5c6832b1711204e445863a8fbf0c5450783450fbe22d44094a3d860a0ec2507c4331515232681b88888ff310c4491476180061d8454f87610136000c3fc83a5019205d40b284331fa22af477a83418c7601440728537111e058444a831110320d0414e90a48ff3000c3b087f9032203241d284331fa218ec4458a0f116e3cc43e081cb039e161c23381830a6e15442698ef5025e2aaa3fcc3a500061d840648aab013611ac2198fd10c76222c44787f9116e225479887ef10320a1c1448349068a098c1118229053a0c440628f61003e004c010815b015a08023b0c0030ec23e9c71f8fa314ee032c6e94761813610cc3b08165074a2a940bb81751c9a383c31d80e50a6e222c4478161116e225418887ef10320d04144829d214a012c02b8d8f045238b23b0c00314c21d841d28a5b032210cc46480cb147a22dc3e087ef0396073c1448a69148e18ec2c68fde94d304a41d2888f1122225443888190f2e0d24052829d1c3a363c114812f1c5a383c02b80e502fe0412530c4331fa227fc7244a5b813611ac2198a5b116e1fbc143828904c60314009802100de29a4111888f1122225443888190f2e02946c7822914c238b2464c7610866050c55a819115323934464863a956b0e9421988c914d318ec53448c9912221c43cb80a51c960654507476180061d8454f88c90ec2000c55a81a301922af60b58f30956b23240b287610136000c0b5817501923cc453d8ef491931d8400188c9153f03247d148c98ec2000c54f8191034623240648f309193000c2198a0f11912a7e3b083a5000611ac2198a9f1192026c445888f116e22543f78819050e0d141318311018a032400f8f310a7a058a555c0c70192378a54fc4330ff2232631d80c91fa11d8604d876102ca232471f816902e63c8477281a314f5232604d88c903462a92464c16502ee2a940ba853d2092383a3b0c4330ec23e9c4ff8e3e8ec3000c2198431074a1d840c881a31532392470e8e4d0c762224445888f116a22dc44a87b10f821fbc40c815103960a241a480db01be0a7470788c90196363a464c129045223247164a99874a000c2198431014a1e5c3c7879110e222d445b88910fe6206c3d887c10c760a241a481cb1fa23cd414e81511226036c77c8a990196379a54cc12904523d94464c05715311d861d2809b08d610cc52d88c9116e1fbc1438263018a007c3b08e1d1c9a14f40b1863b0622295e447834513b7225440c476188d6026c52d88b70fde0a1c13180c500de10cc05287610f2e276c6f348c9813611ac2198a5b116e1fbc1d2828704c6031403788c91b1e27fc6f348c988661d84726863b0ff3223c44a87c590321f0e18a83448ec329dc5344671903e1e62001c43308e2295c0018ea31d2a19c431d472d80760f3a338c89110e21e5c44788951032222c45b87c108e211bc7508191074a14c45298dff013219c40b2816b02ea39ec73680e500a2058475383110b1e0d040e8829d02520412338c471074a222c45b87c10322073c2c78ea681c7133c2a8400394ae0644237843301c63e947d381a30c763c843388dd30006031c71f4003886205a40014671886618ec44588b7108e1fbc3e08fab0b1e0eac33840e388de038c523889110e21e5c3968de5018e294c725472d81c611bc523888f112a0e9444588b70fde0a2440c87c11abe3f5c04d8a57032211ac53b82291c963d8c23380530e5a05940b58175015e3ccc77b81a101ca14dc0b083210d0a1bfc18f8455076a2892396c1cb0692))) (q (q (ReplayFast.packedGroup 6 0xa6c07542b7852a0ada72ac6d51ff517be36a85ee87eb0f0c1fa43f187860fc22d3c3c70b4d0f5e1e083d687bb0f041ee43db87820f6a0efc29903bd13d636b84f48bbf0f042ef49538782254a729c3c11ffd225625b855090df22544374e4b904e1e122efc05b08be136c2ef83dc953f14d454f4e498f221e72071c45f01c5259e23f89669c8710e422285509c43170c2e9869a9c3f0f0426783dc8f2322dc3c84e03916e380a70ec0570409384e02085b30ed5380e02087918f22028a700c48f108e37fe45b8791014937b638285290a9d379e82f822c9bc7410c31c4db587f601046da848e8f1b207c3c64db5908e23dc0504d6587fe123a661c3c108be133c02d83d89943018c50d420b858e1a0c8138802840708f41724019841600641014aaf833e0b9254fc5330d3529ee0068154929f253c2398fe4949f05dc6f34a13853e3db2405c2c71046202a3d9c8b70f65167631186210b3a17ba4ffc98d1fd927763598722863f013411f820a8007000c4c6831f08da3fb2446c3c108be10940279072863f3f743348fd281bb0f0422b83d88007000c23a80dd1d2e037400184731f5e0c7c06580c9111a059406e84590a62164c2aa87051f62390453b8dd6911b0374001888d08e63eba47fc78511ef22dc3c848cb878a1152446c31f01922232448c3c100b60f6a446c003063e0374298859308b210cc7d88e41014a1e5c3c88871116e22443c2863b0e0a22340658dd6911b153c031888d07fa133c7d0488d806a153c03f88f7025e3e8426e8ee8911702745274829852e400240cca1114521d0451048018a62154206ec0dd063e000c23a847308b220040b28829198605dc0b581751c0639f47378099103120a60018473063e037422c880102ca026c064817702d605d46508e211c26206629b80e502c205741cb8597153215523d8c3910f6206ca409c3071aca0502191c297072e0c8a400c003063e037423984751d663fbc40080c91cb5200621980a50f2e21c4448863b0fe71c347f840dd863e000c23a80dd0b2a059422c85310fe615523fbc95f131e09ec4c247f38a6205940bb816b02ea1fcc6648e051d0239cc04c80e520a205840d28a988fe714c4064809b1c4a38540d190488f8b0a5c19147b1859e0eba1c1c4d30a9d091614e810a81bb03740c8831f000611d422c85310b2609141c18eb7074a20a421987b11ce62e340978e810396060c3e08555116e1c1440947b1831223fa3ccc31303951d7e16682708707000c18f80dd01920912153c7b101f622d43d3424588ea10cc3f985930a6206440d182451cbe284c7a2424588b210cc12287050c7627fc4478e25112a0e943e242458a9e27742aa422b874a0a1a06ec31f000611d423584330a62164c2c1879901923adc1d2888d0c762224445888f116a22dc44a87650fde232c40c8349068a20a423a8cc719961c942178063050e0a241c1820f045208ac75d875f0d4a1b7445388a9118e22f440087f7058e0a9c06e8245006e0042446c0c90a62164c22c84750e0a153c2aa84b70312060c7398e8101be133c74e8de3105303346ce4799800611d421987990fe7381475b80a50f2e21c4448863b0e1a3aea3ccc46b0a620c7c2c98459000610bc04d80cb1052397c6fb83a5006a02943cb879910e2207c3f9881b105e0a1c1448263044608a40628f7700260084446870506920a7410385a90bae2a7c7e5488d8a9e133c7e583fd11ed20a6235831f0196026c0018433085e29ec31d888b111a223c45b88a5112a1fbc414881913fe364c1d28349050e0a2414e8263044608a40628e350026008410385a90bae391401d8a9f87fa0f424ffc43313fd29ee3868e63063e1c340658dfb08d61c3404d8433014a1e5c43888910fe618e42d483a5050e0a2413182230452031454f8f7a94a7164447f431f800611b418f8fac9137226c34147c380a205ec072810c8e5b0084102431f800611d4239846d08d610cc396858714a602642338a7b1fce3f8c754870d074e18ec445888f116e22543e087ef10321f0c0c881cf02ca05ac0ba8f3b1dfe14dc072805109a605840578557021a1afc18f4a7b8b221cb2529c0d50b0e11b423583a514f639540bb8aaf14a529ee23685871b6a0e942198a7b0322068c721870d0c76222c44888b710e21f043cb8a53154a379e0b58e1e94f7026c1da8de702ca05dc0b581751c3e29ec7084de79fda19bc3868b350a9230ea6dac47508e611b42358e531d5205dc1d28de7155f1e5c3c88871116e1fcc3e08287039e290e1318191150d1cb6001872d08da11d4756472d8e5a11cc2368fe48f8702641438263018a007c3e1816502d6414479d47c3868a0d2414e8dec8e5b1cb42368fe88e5b14c43e18467076a11b4219842f074a2abc31d888d114a20a452181a31bfe05940b58e2d0aa212dc26e80c71e4e1cb46da4dff874a19bc5dc4a43948619bc70e4bb99bfe2ee2557c46d0e1a3fb2396c3fd0e591f0e23a846d08662abc3e18e011d563abc38689f114a52abe239846d08663f9c7f1870d13e2379a3e1c46d08d60e943e18e5514a61e5c43887f3050e098c54381910346284c79e47c3874a11b42198aaf0322068c721870d0c76223c448889510e220643cb8a531c3e05ac3e14e439cb2284c7a04aaf874a11b42358433150e098c7f6870d0c76222c45b8aae9c7f) (ReplayFast.packedGroup 6 0x68c445515f888a030c79951478d86451a8aec3d1105a20bc3e8878d03d2456e0058080a2b306440e5515387fa00ec8a9510184c644028abc3210dfe11528aad03303d1454e81685b31c954546028846321e5453e29d8454a29b011c2d983d4a297019c23a80b494a714c40c48a52a2930b7c0d9514783fa4182833c42520cd43ce21090f2a28b10844a9514384ce091a8a0c267227f18a4124513d82c243340ae513b847e081a89cc3ab131d04ae095820aa26f01c41e18417113544d617786da905720ac41787ad0f1a44c689880faa26715542a886bd0de61a6a898c00900fd44be03990478786411a896c0df21f50e6637e8399210544ae0d49084a2530e5c0b047f980c21fe2893c4cf08120f627f1c3bf00ce064c0088fe2a24b015423184cf08420f622d1c21d0b46077a891c40d12a544862c8854ea23f1c6c2688556a23b04fc09c82e4a23714c423285910aa2155426884c515171c548558a8aa23312d434d511786020ada88ac3950641444e1e58a14a22300ac06d8207053a03e2887c66f0c45133626690aaa21b14c42c88550a21709ec5ba510982fe441e0728160a20b11540b086ff0641440e298854ea203064406244c787b20f6c2e184c6a1ff07d401850fd832a14b448950fb832a14b40a8507382e641cc8634aaf83422aba87cc8591081215e43c8856a1ef129427184c110a6217a87ac6b90dc64182879c4d707b12b0656081cca1e3423c3ea8232a1df06640e650eda1ce0734875c3130f4125ee025897a9d5305fc75450e788ee439a3fcc1930ff202d2874c0df01f5439e0cc80b4a1cb0394871c04b21c3134c09e8106a1bb13a425a505180ce11d40c9816920a202d286cc4cf07b14356232871b09be155a869c55702c243361cb8854a197018403f50afa15e0282864c0410145431e097807ea037099c0eb901a81df075c0f280ef0ed1430e234825300a602ba860c041116d42ee27084b70a45419e2309066a17311dc0cd80b883e307c401850b7820a1b1408350b5871e0ec2859c2ff20c142c605190af91da0f42855c631215318bc34d5097820a041c3629060916f22dc051410f821e0792848ca9f0d3618c422a508988c24222845c02b040942262ee8890a0d708a48358ca09c3b387415b410f853a04260878017021142062cc82110bca1ab4440886d0b7141fe232865711971c6c38a8a9f11961a6a83ec5e307d141de1ca8854a0e723fc050506da05a41ae47f8a38a0d31e7447b8a38916f22dc3c748bb8f2e1e3c3b690151175419e2e78e7aa0cb22d46ffcdff0f39417e2e78e1ea0bb102c1ed505580b617741ee5051a02e029a4cac5cd132941261ce9082a08f105444d5045a0323b9a81fc439207b111c32d502f9106200a813c7b7086d1356318862f098f131c26a869aa03f20bc33880a0a00b17441025001809e135c7e84fff8cbe152c1ee4ffb801602ca7fbc05102193fd680a80b49fc71e7405a40bb8176403c1244e1f80aa119c70f4fd783ae09227e8c42307b13eae0388030801f40c43148267100e003c1244fa78c52201a725ce4b07a13e96133902f1ac93e8e1fe83ce8fcf1f9c12448c983ae16cc12488c90c711f9e3f388429ec721dc4404f3d890201cc13180c49e6b076c0184f3381ca0572794c03501413be622f805909ba0f7277bc06101693b9e03080b69d8b120403980c49d5740547094ea981ca041a709c26701713596314826704952e3611f80969533160c4adc6fd07320c824a7c19b124e251600480b4919b10541f948c7801602ea45ec62904ce22ee05b800b049122de80a88b584ce39f2456c267016d04ee025813a914b059c5c6476b80821daa08fc6d7023d228e2368d6491430ef4709489f8d9e256a44ec6cd1289226e23f90448bcf1b342f345e98d9a17a22f2c6cd0bc90f3e1de83ce87a70ef41e943d5877a0f521e8c3bd07a1138e36784e2912f1b3c80246db8d921b6a36ec6c90db9139636784e48e571b2c39547298d961ca21f2c3bf07c90fae1df83ea87d30efc1f442a3851a0a8a1f3c3bf07cd21ce1bd8ff690ab0a5c54c4823929e1e6e236879a8fbb208c3ee483f915a20fa3c0c8ad0f011df6456877c903f22b442a476f903e1dba40ec81f10391f9e40f87e68fa7207c3e947bb903e1eea3d2c81f0f49201e45b8806802322dc00847cb916e1f2a41dc87310751d9e439876690cb21cc432485990e6216241cc873107101b644b806c90f3225c43c4837912e20da43bc8bd113521c645e88ba90db22f443b480f917a203a3bcc8c70ef121ae43888cc903721c440d4769914a1da241ac8a51069201645a88048ecb22d43b24869916a21b2341c8a30d0521064508682907f2274341483d913e1a0a297c86b0a5d20ee434852e886f210421b4809907e10da403c83d086d201641d8436858f20241634803900e0b1a3c0c805058d1dfe40182c680db1dfc03647798ef201b23bec77d00d91d9e3c0806c80231d9c008476f8ede00423b4c76900211d963b280109d47027404d81ac9cfb11d480f4e7b809e0f6a496c099125939b636990469cd70274828415f813a057a0adc09d02b5058604e816082c702740b143f787860fda1f7c3c307dd031604d80c48e5f1b4c3974ae585ea2b92193c297064d0c9614b832482bb02740ae44b5878a12d2057c099015d0f661e083d881d7)) (q (ReplayFast.packedGroup 6 0x10041e74a7780820f3a525c421099e484a2ecc831202a019c8ee80b509c247922e3d19f20dd132e22c90748987119422786410aad0f6603183e8861f0c3c1ec888d1b510f662618f010b2e0c3c2618f0108b211ac2e38e1507b2128c20380c91df611d473943d98cc6171c70a830f09863c0420d830f00aa02642618f0108b211ac66e8cdf1ca60f6406486c1099639cc77084771e0a14c48e490ab0b3e3c1c899818d03063ba476483a503263fea2e3c30f09863c0422c846b0836128c01a8a4b01421e5c498830f0cc6130c780845919ba337c26783d70b5246b478386490b8e176454f854e94970c3c2618f0108b211ac0b2816902ee3b2477485370aaa1c143908f07144e198c6c7489582ca22521f6c78d01050c3e77884c31e02495c77d830f1b5244dc0658f0508ee39ca187c46b09863c0422c8597078601e418784b709a20fb473980cf08ee0264782853109da115491f8581073e226e37c908287db11ac2618f0108b2165c20784a31dc23c2c1d591b31e0e00ec33183c319ba337c03980c911360fcc70a8f050bd629dc2c68a9f014647b438287970f2a15544cc831302ca292c144430f88d6130c78084590b2e103c25191b31e0e01e43318cdd19be0c3c78284771ce601cc06483f307e238542f585f90be213ac2788a7707da1c140a0854f06021b1c54f52579de2130c7808597084e130c78084751ce6032c6d483fd0192385422c846b0946495c25b91eca4af198c2398f050a62130c78084590a9e1c1453b866d1e0d48de2e88658861f103c1e1889b00ea13b42ca9137246e147c1878140a4ab08a404152538786102444d525180e619d61e1889a898711b477d84711ce601cc23790471e0912fe2618675097d493e08b8896a49b118c1ec524b807a02843b991eaa32f060c8cb524981220c2c0a0524788f211ec27a5245834645ca921c8b30db94906850894aa47f14c423f857ea47b01541ee518da31a01fa91bc40f246d047e08f851ca477018c1fe807ea47308b470586dca46f13b428e4c03876a2cba598c4a509812b8e5988ae301e6300a91ac46f1fdd1e1e3c380a0a46719ac2494c0381e2300a571cae315912ba609781d295c72b8c07b8ae884171664105523182d21fe2917c07309020fc2916c20704b129a64cc8a68a4571b7443688a8a453078c1a447e18fc20582913c40907ad4896200848ca43f037c90f5223874a29a2910c057021600ac103521f862a053a90ec47523b9486e0c4810896632b2459480f5166148660318764a42f11c4246521583363bda909c45f07ad48460c58108a41f15d4906c39f0e692e8e233818d015d2c665d1920d162a0cac58c520d97460cb41988ba4a41701847fa8080a4130a5414d90a4a3f7037c01e91fd02a9233603988cc97472c5c5d1833717512e9e8fd8bbd174e0cac5d751fba3f62ea41998ba4a3f70cbc19c8ba29c9700ec7259206823b04048fd4119823a04640185207880200ec03f520588e202da7fbc29505363fda901c03b00723422900c1650aa5253e809901508ee253a3dbc7b7109540ce1e8903303d942be02090aea3ff048401851fd8f6e1e5405351fb8d8a0ae28fcc061016547de23880b8a3eb11c424751f391b2123a8f8c045079d44d63529134a3df203445c51ed8082247c1e751eb88da123a6e4c06700c237228f4c0610101404602b81048ed70ef43b54927a022249a1f6c4f507da149a8f3c669092147960c88580928b25140a851e38f2623dc8208847079e123425b91e18b0e154a2acc06707d1154e2a9843d0ab13fee13382870fde1fb481890151ff644fa8efc16901490c8e37b832293e327c405351dd80ce0f9a8edc77309214766314824ca3af018c1f351d591b20f3a3fcc04101411e9e097816701be03ec3d3901520261fe28e9c013003e14dc0c181611cd602bc2aa839706ae21528e8c417012e141c1f84661842208c232cc659087e19828e7c56f1cd91ca629e815e8deb1bcc37a845487170e2c39451cd8026008410451cb87f612328e4c3c108be11528e3c6a50db9471637689b68f8b0e343e251c386b60eca8e0c6a905e60ce447051bf873a421273dc4571cf546f61b488e88647056419151bb8866212424751b98cd2228a8dbc471091e460c05b51b58de21cca8d9c66d2363116c25151af807e028a8d6c4330c7146ae8ba88a2a3531c142a751a78aa215642948705148f201452351a58b1e3eca8d1c447234324542bf839f2105467e0ec82130491467625284c110a2466e846889ca25343143fd4f33a2523cca8ccc06320e600ec1de87851066211c03f83e7091a04b42c581c50142255c3c990f720821ab41e851738a6245ca8cbc5370aa146562278550a327143c2a850c7806e431a8c8c53d231f05ec799518da2f612328c5c53702c13fd67fa8782a31340c447b8629100e02940518149000a0932854c6610cb61bcc85451878ed21e4a34ac6950c6546167fa8844a3071e94427518181be3f8a8bfc193016945f68bb87d38fa6224a8bdc78d109d45e60319073806a41ca8bbc1d703d145d641a8848a2e7120c2c0500da01a028a8b8c773014545be80a87eca2db11dc0cc80b8a2d7002c89f5169876a2faa8b3c01f012d459629e81b2a2c707f40844d6580c23594133876d0f4602ca8b0c4751f49246601d847507fa3bdc48c83d09117) (q (ReplayFast.packedGroup 6 0x211c0aa8431091e36d41fc86751a7901b61f080410286222c97a80b9058a0b0c16083bd199e252c0b987930f2a23dc8c387ab0626211c6a8806d1f65222e1f0804102fe222c97a80411a8224568b8925687c30a4c1478041077a34840bb80a1230e1e3c47b805f2026211c92b8d2d07c2339c0aa8431091e36d41fc86751a4d0f8602080a111ee211c92b8d2d077a461c232809b034629fc6668d61096e245469b8d270b1e492c1f091caa4af162c92b48d9879e2364249531388ca1c844f3865ea0430a3c14880412041358666687bd82e635820cec43d089e197a036c58f0756124c24881cf07f611bc0ce806d0f794c4614782910082119432d8625204149b604d8a7f02fe49b297ac42f13b6028a4f3c0410c4a279c97a530fa3b60282986c01b005e0802985c293051e01040b491fd029d4c2624180c4a60f03940b153058872111c32f5303898a155a1a1c3a906854c0625b891f923e0f5294ec2ad003145560239154a3031cec94e44c788ea4602210c421098d3f8e23a8fe2a3a7119c8e94e4b8802392a8e8c07123a147ee0b691faa2c3019c8b04d51806e35423b4c0390ed1477623a91dca15b0bbc85652ff8d421b7283ac03520e91e9e01b87a6a3870bf48e152a385de4a8a2acc4750ab11cae1c3872aa1e7016487951c785de471a8e2c3872389437629c90dc94a7119c5294de39bc60f42950c48303520e74062527d88ce49f291ec35d2541118e231923c823b0c0408e51bd8d7e46f2663c0b9198d4bf6223865ca5f74be4247528988ca4a2270ece1d00314086051902104994be646c83d09cf7010473d52f78c4a4bd6147829104994bce0bf90e4a5e31c142ab4d6180820a4c1468d610ff14ab639092ec9cf7028c3cb87d11cf5461e14982910082461c3fc514382d233f273dc291051a00fc0f54d619ac21e4a44aca77112a1fe24abc3bd12ad1dbe23883bd05260a4403084010076123c3b7884e925b01544964d7d80a2062423380ae9aa30a4c1468d19825e03e205cc0b91a6129fe0bf8a7e99b705dc1a349e78eda4ab23f1c41f1cf51da6148828d13cd10be147828d02ee4bc205cc26722861db43d18e7d1ace10bc0308c870ed202e40cc91371af91da62178061190e00048a1876d0f2e11c40518d73019a3292217d1430eda1e8c3f18293052222b466d842f0ed1336e8a1876d0f46099c05988ad08e211dc6b98d7d19b63294020803f1aa2224468c4cdb8322033464380370326336c8c88cfca5e30e9419f5143851e0a448a1520780c6481a977c46d07fe0f62890c53122414bb629b81850aad4bae23d84caa5d3447404b50e1827a43828fad17123e94b9e23c83f0a5cb0aac971c7b722554b8623f8454a5bf0fec3f248bd908a4054423903111794b163e687e2855711bc962407780ee0aaa96ec06121cd4b6e23e92d9884e132a896c455102b0f1440a50d388ce0624072853721a6463a895c167225924561e184810a6216442768455122a15fc895854ea5af226445c52d584a6197a969c17b11154b4609790e982ce43a2967c07d001607a2966c4790995016e02d9126a597004c8934891883a175c44843db80aa0f6a964c5cf14950f6e230841d0b9e0f6a82ac46120a9449e22f9126a58f20944179041202a1e3442480b7010209f4247519788ce465a8aad15507a14b162c5848ca3bb0ff48ee524d80aa133c92652c38836254a960c47701694afe02880aea57b08a4030808120371e0c80a87852062406a80cc267203222b286cc41f08ae013c86c50ed833243b283bc35720ed42b695190ad22693cd623480ae80ef0f0c03b8f3489df13bc2c047118dd61c4295dc561249d4ae63628101222d4ade109906ea56b1a8436dc2f90db51b7e17c86dea5670bd436f52b189a60ada957c305213d4ab63cb80a2a557144c08252a9901a1fd2953c07b04654a9635590dea5471a9415152a185fa418635f9060a53f0e54193529d8dce1ddc461871094f740dc809824b048e10d453d529b8db61c4443888a8a533010405188ed2299402680481ea8e571bb4395529785fe1b0c0fd82b8a5174a2c0a8529587220eca822c78f202a1e5c3b69044a527037c07e529186060ada947c3670aad276e4ed8794a51b075c0f2528b886202d2944c7210cb94a1e0c181aca50b141c46f528389a6147a940c35f07694386025916721c149fe05c916f050d28ae1d5849114560a1a93ec18d24d549ee38f869aa4ef14c423d9276a4f308a414442a9855208f410052778b26160a93ac183015d49be0b78193074a04bc937521588ee4852939c267050b22b48b78284a4e3198c144526b80a649aa937c8a5039643ac77b526d83420394882526b849e02ba6f6c0df010a1ecc52d80fb02aa0d1425b8deca4b3018c1ff925885bf0b7c1215259a4b2228a934c301056549560979254a4cf037c04287b314b603e40a781bd067d499609481d2a4c7155c2848554a4c31134018406580ca065c05a4ff59fea01fa92fc749183d1cb6009872ca4bb11e4209807107e5496e2388061091e49668bd8080a4af11bc248521388de3f1a8ccc46d23314796147838510151f8610885e78b32179a2a0c09d0a820c743f045d988ea1762448c45711214726102801903ba0abc34d519f874a0a227e8c04908c63f4283ac177014d363e3348629092236cc31c4cdf8076) (ReplayFast.packedGroup 6 0x345640e8892999b14f42c8927d153233323dac12f22561ee43da87d11a0b06d496747c38f8605ec23385371afa4a3c8694d039fa60ff46f74cfd89a649f4869401f803e060c05e8e6a99f3134c8694ceb88ce49d2671d27d0769333e0638cce919318a44644cdb875616340e74ccf9cae29ee21b840107f629ec6f44cb98b22119c298818d0aa1080e11c82029793031c7274b5788ce2d560c18b538a6e155a53dc0c714f52b4e77d8fd91e6e2aae971925694f70fec727843780e62f2465c80d9208e10dc7f442a7825e44ac0b380df054d223e0ca852d0ad910de21b8f92901f0e940b58315050e29ec3f6477f874a0c545f244f1901e1dfa21bc3f9090201cc1f985ed0bd60fc41e184f109d610dc3338fec886f37bc01d8629086e3db411485b322fa32da21bcfe51bde10dc1fc888f1e7e065466780c504e20e3c1ca839d15563eb41278b5d16ae158c2f885fd16a62d545a4850309ee0f2c03d8ad2999f06bc1cb8391155649f47d64aab9e7e0e940b587791555223e6f7888f199e0312447c62903222abc66d888f0626338a0bec0e502fa4042671c09b08ce060c29b927d08aa3eb44769133074a0c3c2c3812f03a1336e11e86e30c7216a48874437877a026c21b8191032a031479f8ccf84e20e54666c1830de714dc0af44378c52138421b8f3f08ce060c29b84550c6644cc37987bb89ee155a21bc52d058a210c21b88890f7621bc31d912b0ada1c14780858709a606242a94cb99792031c72b4caf8a7a4c1a5e4cbc9195d32de2d98638995f100406c8dcf08020fe46fb848100e60fcc2f59047090201cc1f883bd195d32c68998454995f19a46fa862908de495c42388450892201c1a1863b0a5236e438284670306155c27b89e69793031c0398bc91c76397c65790471cb532be2d9846f0b16363a5e4c0c71c76031c72f80c71c6a0fe4240807307e2013411f8097208e031c5e4825d09fa0ef472d86290cd2495c423884508920d0c31d87051c4a140c0c28552979313f472d846f0b16363c1e58503179131ce0c88ec498df0eac1444c6d93ce154438f8a9e93cf15542a984d1153d276e0bb81ce91db14dc936481f8a6e44223f5c3a9039d1fa604d806f009a27da3edc1ff21fd1ef600b908a8efb0a5414c82088ef30c5479f476982c60a6c07490aa8ecf007c0b1443d887a113c32e470f8daa1b5c03983f68d03119432c84c30cbd19fe05388ed079d19ee2368de88cef01042edd171091d17262329090885f119432b844f0a9d0f8621c92fc868f4be4155434388de0b162968804858704bc863800901f10b06296819502a50af614a829706e906c614d829702c101b60368cc682ab0fec247406d8082028c3cb881b1a620af41478d31204210d4036804101461e3c8098293077a0a443b2805f02aa11f43cb876d048e098c062819102ae032c3e88251036231cc3b48ce28363222c0aac15503620104051879710360af62178d4284db0fec8f541b18082028c47b8847077a0a44149878f0eca1e5c40d876d02aa119405c82c505860b04147828d0c6a0934123843304da1fac3f48871057a0d0c0d8870519b6469215ec67b0cee0a3c1468fad02ee0d1c19f83a90e1d06c640f8041014623dc42383bd05220a4c3c787650d020b1415e82c30cee19fc146809f036212dc1a185870a9e154c29b818f01da13021a1c48d244a0fec3be41b18082028c3c990410f2e1f448f68cdf07aa0fec3b387db10f608cc0f285b882ab0a4c147804101461e3c8099021086610d4312834302aa33f40c281b086870a3c02080a30f2e1db414884650e42091c1318d312042189421a8433077a0a4c3c7876500be23dc42390130fa20a340b281b107c20d0c331827d0cae07940b48ccc87c305a4679434385260a3c24885870aaa111429880c50322055c92b8cf88363010405188f7108e1e4c820872108ca14dc9768555096e161c1ea85a90cae198c2488d7280db02e40368cb7068606c465c434380824bd20d8c465017201b4149828f00821c840d88cb102d202843c79013199d06c697684b709a61ef4657416d814e276c19f406d808205b40d8806d068602843cb881b085e16a473d8778868716a473d81770ef101b60d8816d00da116c23e809b00820d0c0508797103610bc02080a10f1e404c149828b051e31bc4f3865f0e2a1c6c40a84550a5214dc0aa8cea868705b40bb8d42836305b403680411a4205dc05087970eda206c97b83e108b60a3c146865f0e0a0d0c69b416d80da116c020816d0b521c8473d888b0362176c2e48d0301421e3c3c9901320820f5425b8d050e42116c1458c6d153e426a682c4b705260a3c0aa85292135340e4459142836301046718169261602840ca87931a2a41042c9853103620f52445c72108b6061429b888a82db05b4036488b8b2e15520b6c7210cda1962036c06d02da16a402083e11cf64bd43bcc5d11a0905b603685a902da39ec2e88d0e82db16a405c8681058a0a4c1618677051e0a4402083bd1cf6222c864878f0f26404c3b2904107aa0f4420083fb0ef2333442884c102da333e0aa8435204133362e88ce2911716a4390846500824c0497643e18b5239ec2e88d0280db4c4c9888663008201b469492f51f5901b602083e100da4bd4149828f00820ef46758169261602848c381950f1e23dc02f8d412026))))) (q (q (q (ReplayFast.packedGroup 6 0x34aa244c2a5101e19ec423882719be12dc224866920b61c144428847089219a482d87050c52209c66f84b714f6119c1de8489031a155c294880708de3dca442c4672241203e152867b101e0aac4428fef14a63c1a442c88519be12dc5694885825e20bc3c6888501052b4e097803b110a020c3c287cb15a63ddc0eb81e5053e3ec2569c2ab19723fba442c2291eed203e423882719be12dc42481b50f9600ec7bb822903ae0794041829d025204bc90d8f068fe719a48cf42a5854a19a433d927d0fe60aac24784930006161c2c78669110a49f4407830f14a63fc2452c1dd0b4d22162338669030614dc8cb8555096e1c1466f904320b5203e03990471f5e203c7a147f3854a19ec93e84898cd2211c224905b0e0a209c66f84b7109e1f1c42481b520620ef44428489114a294c798846f0fe63eba452c6690892416c774870d1e15122609790c70106002c89f826304f6122476248858cd2211c224905b0e0a18a44138cdf096e119c1de80031e62201c29488850a9e155c2c8818315a520ae01d882b19bd203e1d2880f1a5a2292798c4490c52416c40387050a5234aa442c46d110936ae29885910a9e1c1482d4489832207440e5858724010a9693e867b054a0aac7d88fef074a16445298f07025e05d47988f3d0f061e24418831303a6072c24481911b5645cc2768fdc9e7b04bc863920700be411c7ee4f31914644bc7ee42a5854a2bb63358ff2854b19ec01d8847104e0f442d48cdf0d5a12dc42787c7109206d43d9808524fa3cc479e8f630756163c33783b5185a307428a84ff0a2e30e46158aed05f60a927b1d27d1fde162c78487c31f62171c7a24f3da4fa04bc7f7912b1e8a465c33783b51fe60eac576851718393cc623380530136120c298859114a6153c2a881651be63c1c161c12f0586020c14e8ef58446081a6f9c02f03ba115437a86329bab0c540b58b2c9b57475c90384e10f1245cc1899158844b089464944ab89563d8a52bc3a714ad19ee33d8df714f6370a6d1c2ff0485328e25290f9166119ee6fb866919460aac33d848e9947328c237867b8cf644bc6fa4ca3a4fa211c4139031194612dc8f883cf000a47646eb8da906220c5440f8db8994719a43148847089218ec38283bd100e14a46958da30cd218a442384490c761c143d98ca30e1a37ea6d1cda30e1a36aa695c4670312155a651c4670aae153c0c185911b5e44ac6ea4c9b94a637ca0bdc17b220d29ee3348a7a992b01a406c48cd89022332442c0630076228c92c8847108a21241128827106206d41e783d107b2475c86386ad20de2cc442c888499273fe4837908d10e901a60348d2b018e01a41fa8ca3192a1c3c64d846d0cd2055442388270fca324c22486d10daa40942d4823f085a187a034c0c700d139ee56c882c999f1f94667882c80d301a472b4de386ca081a5c6c04d085a2e32034c0c700d1363e81b913e9ae70ce48564d618756163c0e84d5d852a0a641034d5183ee0bfc1b282b29a87189431d4d4188da3f7269bc66b14d92abe1d58c1a80d301a472f49b784c634f221bc42d12f501a671d83f5086e01a4236866902aa211c4138d368acf219444b4069886e0fd4034826308da19a40aa88451062211c8188449047e10b4812913f0b52002c83e89b687cb081c09fc5a9204901a6334843708da05544238449204a16ac2d885a90c5218ec1de8807109e1f1c4228831104e40c43d9823f009a01bc1fa842d12f6025c09f8a87090626dc2f183e51c2a32a46528e5b0ace47c42c58068936f19bc30e413f8cd211b40aa8847089240942d487b3009a04fc103820504ba0d9470a819108da19a40aa8847089218a431d8705204a16ac2d883bd100e213c3e388451062209c81887b323e212dc6548ca523c201a209fc13f0532076c88e8aaf1c2a06a4712912b1cb522062c7858b1cb920fe21692e8886f10dc72745c7832a067a253c18b0aa109962558f630b8d01a637484a710ee20fc44c888110be204442885c709820fa41f2800b00d244fc8ec84e304ca44ac4db8175154910de06384369a7b18a47eb4437886e397a53dc7e5008e16cc82091bb1bc510de89b843707ea29ec69bc7e51c6910de0638e3b086e397a698c2871a5b064479e4c85855a48420cfc16b154901de04d817f14fe0394086819f034201da21bc66907ea44dc21b884d091e32062378e5a886f19a4498804d082e120481285a9047e474488743f5886e0fd43878c81190a0ff46ae4c8188020fec640470f89021c3a1fac43707ea34ae0638c9e87eb1b5c36a83f900de0fd41fd80c7193534a62d98d03a2fa4092667c047199b16cc56cc9310c522b648124c998e1a18ea491c16712452b663b687d122ee09f47eb4a7b9c764104424866924ae396a21bc3c9013610dc16b82c905aa1a2c34b8a7b1ae2327469580c719060ff46ad83c300e627dc02980511a2217841218cd7028208a42d9812f15b129ee20083fb191229ec0638c9894f701bc04d83c313ee01246534437886e29ec6678d028fa718a48bb87d30c79205e01d859108ce294c2988ef5025e3334798816701be349c7b0914d096e32e42a78fad0e0a0e9414f834901f21eac40b4d2794a63bd4798816724fa3eb41d28629062a295c7ea4ccd8b22120c0d19197199a12dc8a68f6094af199c3868a570c75348624181a31999) (ReplayFast.packedGroup 6 0x3db209dc069000620ac09d804101461e5c4cc809f1fca120c54382631fda22163338a6c827701a402080a30f2a0c4c0018191027604a409e888503960eac0018fec910b05cc0b48eff03463b0a09dc42d105601bc0018fe5034e06a44428d751aee3c0409d8436910b01a40378b8d0322000c0d18f6d0082028c3c790130f2e24c479f8923086a27fc65b482b80063fa2243c53702c503860b490fa8007000c20080e11b9e01a407084871f3220ac86488f7108e207492b482ba26e3e5a243c0e100060fec7c740e181c219a457644338d761782161c3fb1fbd03860708a1f00d103860348a1701c20b0c89b8041014623dc42387971262495c2438433196e3dca243c041014623dc42392570922163c89b8ff085870384240806f226e01a402080a311ee211c3ca83130f2e266404f9257171a04a45138ff0839b04f457940e181c201a40018041014623dc42383fb24ae3f62070c0690082285c0518797199a156c00183fb01c2221207dc13d09a6149a070c06f171a04f409480690006285c02080a30f2e24c43ca831309061e4c3d5876d013e03842198487061e18e40b983cb039a03ec0c8800d05862a1a070c06f171a04f4094806900060fec50b855b0082028c3c987ab0f2e24c43c783bd0c52408482d9025100a35ac77d86a70dd20f2c2d5817301f6038406f882a944f0eac6b08a43050d285e0348041014623dc4238a2724ae285a513c00307f601a402080a311ee211c6a084910b1e3f7a442c8851ecd000e0348003143f027c06c4a17a25e3fba3b5c2fd05c9000e03480030ed6010489b80a311ee211c6f3476b800644dc03480410ed619a405188f7108e219e247849308de163c7f8476b95da01a400191370ed6380c423476ba46a123a001c06900061dac7c78041014623dc423881d23d51dae7c6876b02ca05a40b98f1b21ca3b7a3b5c46d0082028447b884710ce1232001c0690082287c33480a30ed647b447b85b10b5612dc42391eb091e124c2188a270006161c38283290f36359c6b5858f0a62154c50b8185061e3cdc25c91fb0e221bac96b4a1f9fba01a45768a1e959719ac2c78492943f01044d4d17123d520763328f9c821307dc08443f58e0a12dc2a942a5a5720adc35f855282a31b44292406987ea01a41528c9502a23e4a40bc3d10fbf410c31e477983aa287a377c7050aa513e60ca84f8862f05ac3bc41519bde3fa40a887e51ed905463778def062e3fa493e81510f0a1e24189803b104e0f3c25b87b31f5a0e94028818919fa205c79f819502d61f7c87d41519bde0c5c7f486ef24fa05423dcc349103a20ba0a8cfad00a200ec269818919fa205c79f83a5032a14b40b589a902520424083829d01b605443dc901310361efc1a48aa50e0a478240bcfad1e7605ac314831514ae3f9a377cdef062e3fa440b8fad00763f9437787850f121ecc4138313079e12dc78083a5025e05d489581d30b0e465c79f46ef9fca1bbc78049a9832a01fc0e580090f821ecc87d46ef9f5a0e9401d812f02ea17d479f81830dde465c25b83cf20a644c240bc7e524fa3db23efc1cb01b61f7a3bcc5c70f821ecc4d446ef876a300c28b8ac88beb06545c4912a89f305ac0e543458bea0fda18bcdef1fd21f942418317068a3c440d1853d25a63b4409785910306465c2c084f909fa2b4457881bb15950d1618b8fe91bde294c1a2882f0f1a34846428ec2868b49f47d683a514a6164429884670ab600ec1de83cf07a212dc2d885ab0aa2465c2a781651d8633dc6798705225e12e4693800300c6431c3c28a5b1f4e0d14377882a862f37bc7f487e514a61de418b8ed08fcb00ec3f285b3045220bc8aa878d22b50c5e0978317105e1e34863808300c608a48978f60862f059c097859108ce156c01d87e5079e0f446878d13096e12ec25c85ab225e32e400188171f5a018c1d290c70f0a1e0c3c48ded10620c4c18b83e703962104432924e8ef349f47d6816b0ef218a418a8a571e051de60a18779105e1e34642d0c700c644bc6934779825e49f47d6816b074a050c2c88467007644bc40b8063218e1e143bc8dec901f0e4c39a44c98992203a579c4d3190901de02b80768587098c89f42a580d20fd464a82a5058611b47c7807308de411c7cb42c3854a34b41618f3d15e6379a7b1d1f30fc93cf66e78f4f0fca294c4178ee10f1a04bc863920700be37ce8238f8e95e7211c41387e51e9d20ee25b8af285870a94161883b1bcf0aac7cb483b9a5a0a946e782c310752bce23381830a6e3d8a41dc847104e337c25b884510d207846f38f971f1e01cc240858b082a0fc4270888f1e3a33f48cb8ee10a063e74337812f0cca2bca415c83b10810b0e6e7927d08ce00ec2c88a53058648947bf8ee1025e05d441584b7225e465c7c78f1d240e037c3c283151e790b0e52985911b9e14c4233848300a600ec04d88471092021441381b519be0f4425b85a90aa2153c0b28df305863b827b1d2f10c75379e01d8847104e0f4442481b5108a20c403183d9240e020444e82110266379a79ec7b31bda07040a74c998c523262798c4e90d353b1637f83249a5b0a947cc4d2b810216d48ce4ad382d626a618a82c090cf163c7cd480f81ce437233dc1890aa112268f28866854b0a9433d880f0cd229ec24491b90556124c2c78f69110b44bc7b948079352)) (q (ReplayFast.packedGroup 6 0x4c04683414b852e0a6c0ad81b1017a112c4fb40a9890a035c100809905320a6c0548ad7006202f468d9125040234cc04c829905362b5c018805f00e632249018c7f05920b54121822901021e0c5a4809905320a6c56b803105920b541008243052e2dbc4ae805f05a60b5c0eb87650296007c6504ad785920b546998201048632244af822917460b4c16483af1a0e228e1d2898e8153121406b88a300a202a49888ad726154c4616982c9052e0a541db836ca6170b4c1648297052a0ebc58c8c7695af34cc10082d305920a5c14a8ad704520af41d78b191a0d2b5e10082d70592050416a824305a60b2456b8b0703860edc5b84ac785ae0b240a082d50486342463c8cd3045204bc5639275260f059c67748a385920b5469982010486449404c848505320b5c14d80031a9e342463c8669045200e44af92591a8e01cc01880510282334c0978ad68403449404c8d33090a0a6414a805324fa08044fb80d7017a4c1c10485d11afa228a983c2d305920ebc14b829b04a602b4001815b1a7233bc980c3a51ba90806699927d224a1214011820104a6112c16982c9075e02b406b81b1000633bc69c816b074a2442100d1250132014c14c829b00620f0c63f8d33090a0a5410482010c12035c2e8860f1476000c3348d4e914734cc2428073000631fc6a38d4f18f2334c33488a2a5fb02b458052f98302459297bd00f1a794bd61ff88a2a5e319a492c52e987fe431a973c267173906ee0dd81bf036e2cca0ddcaeb03762b2296bc1bf15b9413e64482291a352fbe14b829516e202b48274b2d852e0a545ce8be517de2f7c056865506622cb2965c05504a64b5a7d5c0991f55300e01a83ff1805494e9659252a5c70a5c14d8486a3c3010c8f04fab80923eaa8b2c2d305ae0a5c14d815b22ca06c296bc299052a177410452cd852e0a6c0c88193033233bc9668d4ca24f01548934c7f98fe31e41ff8d4698ff100463f4787807a1e1a55ecabd24493eae14c829b07863eaa93ac18324e94b4e20088d0a59f01bc8fe52cd8a7a058a596cb3906662cb2046c18524e90226044808d13ed4a3e001927b84aa3cd293ac53703610af60c6872104aa0af2854c46521521c6c32c526d8b9a172241ec2cd05b20eca34ac6910d291eee3dd8554906f20dc41e52398d861a6a074c4eb01d1409e0c585568a5f202c29744c981361322545c4450aad132624185310b22288c298846509a61324890871b15150b0629690270581228e03188a322f6431a884d1251bb903a60749108854b0c0415245858b0613dc2c252358346031290dc3f9198513a6223859109d246828d4ca9f235146662eb8a4a8f2301041fd8791233145f6232917c885f16a42174d1382ea0a7c3868d12a1bb005c86e5217a24243748b851798b52292a793c3fd22f1345618a8f269a27344c68a863ea4231afc15d5201a15640328fec3c1009e27da8fdc58f092147ce4c481e3133547ae3488722a2b3063c8ac40f9808605d414f80f8a3c30a7c0f55009a01238340218e2aa01300fc01e8ece82f305e414f9009014d47563328e6299ef011c67b50978236425a8e5c7150e36191c89642e59b0a361c17251bb8dae14828d2c18b21c54676390846523394436232910ca33b4bb4284917d8e42290a8b8c71924f5456e0f1887ea2b30ee458c51438d0e18ca126d1a51f59054e0a78153001a10d4126513f80c2431a898d16502c144761b2810a912b116464285930f1e209444a5109898a12d2883c4590a6e440e269909ca1ff01c420992e6a1f70f441e785a9096e1a0287cc46d23952cae19c8b2a990b11ec2c98c84a1cb1f2c0f250d38b122342866c42708f616548d94cc1997e330434d50b1889e155a7fac04101461e4c82083d111ee211c3c78831202a47b47fa9216a12340544188ff4a1170594829507d88ee3252829c42709a6165c72184ca9003164c400504386a60432810c42d21c140460dd81c51929403639084650cbd3fe639086809feb156490e914b1cfa3e6e109906f212a4aea7b0c071086d27fe14d89fe9e7b06140b0835725d93cee36a86d10c413bfe14a82990401380e0c989129bdb29fc40f90cd143d379e08990f69ad7109c966476b852a1daa601c0a311ee211c3c7901508e2300c77b81bf242d359e85080a09a8305c4696c31523b200340a74d278e6e42b2690c471108e211442488f7202a06d47948ef7036e432a689c70d07520d22687c6651d7534066808fd507fa37c2680c3fb080237aa67bc5b31a7a4b148bb4cf385f248e240bc5b3102d2d4e5a9863e994333fc68082e4992b01847fa47b9853e1ee2642c5310bb1300e51c88ff21952e262d490b096a7010480648bb9176028a576c0a30f2e1e3c3b6901515d92bce8ea848e95db45ac05b4a878baa1afc00c45c58baa171434d48d589a22352536c169032a336a33fc0410a9e155425b81650cfd290e29b81850aa905f6156817c870711642cb8382943f05fc5a9492388b2164c881410f8016043a034c18b0aa5000e00180691f2504ee09e8b8c80d301a409d8a1e90570ff465045b98b321ab42dc90a310f503860b491fd01c104ee0348041000620ac05187950276248c09e812906263c040b98fed0b1a0eac0e94a27878e0774018492380d201bc0018b8d0082028c4918796942f16341d581d093ff0a540854923999a) (q (ReplayFast.packedGroup 6 0x2246b84d41813a441269fc17524cd34e66ae91c89a2f005c8884d0d889e44ca683c6f908a933c647b91ae99db08a49394ce58b2e4a0a668d0a10ff133160cc8e12998311c4030918524492b06895858b02ce04bc5604cbf8002001480c4cbb87f63fd24d4c04107f626a265ac12917192a0e2128a82996700e411480808b831704936411580aa0452650c48f22f6432a64bc4710cd222f42474c7f84524bc263bc46d07fe463263ac2530cb531ce22386568f331e643d04c7188364932487c4590b2e14dc267854f08360f5c35d83c1013a132c37a890e98d30fec53b4c3b9bc60812618cba718ca2fbe5d38bee97d730c46328ba717d530c639f87470e7230fa5f7c75318d52e9e3ac8743174d2fae39f873718752e9e3a78c68973f1cdc3a08c3087ab010480f83d48507099c14188ac96bf0f0c04c81830a6e165c074845523a644cc2d083f2903f207c976443d887a1552576c26715d92cb629e809d07864b82580c2551745129e2c984a695af068c2c14ac787563fea557c18124d529ee037930893ef064c8a5481f83160394821881e939b04448f29242936f1d3c6b94971854644a411848c9919225c4617874718c125c63a2875d188123263ac87570e7e30ca420c3b50b1e2aba090c4b3024203aa3bfc06125811a660448d4a8c4346ac977446187260e34381400791ee028c003918887cb01cc24083f2853311c4773428b85320a5402b8206840312ec649411588c2173c82e4089890a02241008699000604546a7877f01b104566998201090a1a640018299052a19a408a828b0efe342402686210f2e24c411f83e48c431a64145811504021214001877f1a121fa42258621014a477c0b281b119dd0456044848501b221046998621235e23dc423878f20261e5c3b6893103c219a410084850d32000c04482d305920a5c14a806f0efe495c6a68483018a06440d18cef04b6416c6a08705022a34e2420c621235e1e5c3b689b68eff026c96746998112159e24280d4840334cc100829b108108063bf88f7108e1a64310856704020b4c1648297052a0edc4648371011a062c4b884910b1e362a4b8c43108da0c3c6b48cff18e6244a464c72104012106699877f0f2e266469b8d8a8eff188410080a5235e05940b4808d2622094467246999a6618b63358d8a8c57023c04580308c430224653456785aa0b4c13844a99ffa188218fc041215e028c0b291e2850745bc141429b84ce3322100c29b0112080412b82d305920ebc242828b063e0352112c22525dd0c7e69983a505320a5c14a804d0fd2272c4f58333144a195489d429b811234cc1008257090a325c145831f1a7e12a404d806f23fa34e402083fb053626a2254ccbb20ca05940b4916519d90c7e1e187e901a90a6e3358fb28517022454942019a8a1214699808905a60b241d78299052e0a5414d83a516322e9c4b8898f01b20354037803100964564971854903462edc0a3c58f0b163fc208ac3b706dd02ee12885d1063d02a61fd8a7a8113045415e81151a660b541699125015202ec063826f1f561a5c349868b05921a641d781470112099c65a8cc11976094c1fd83a5051502267d580990402343468383fb074a26c40448bea8403012414c829504a61744104414785aa0b4c1378d091a7232f412983a525cd04566999125015202ec0638fab00920b4c1648147022a0ebc254846d0402353c69c8cbd0cd20e9413392cd24fd12a616a82d304de0a5c65f8d3f04ce1dfc93a8cf084030a6414a846d0402331465d866902aa211c4268449133240943f985a91de9080623688b5202a21140aa866b0cd236220a3cd091a1a345c65a83fb00ce080208ac04905320a5412789cc817702a40638d3305aa0b4c1379125015202ec08a804703ae3eac04c82c9057a0ebc2548267028e02b45ce8985074a022469f83fb173d051e16982c9075e0b5c14b829522ca06ac0a383a517ca2f7c1988b22828f0a5c69f8ced03263f8c5af8147160112a669982d3059202ec89280a9022a0af41d78fab0d2e1a4c3458699198232ec1fd83a5051602b414b91651baa32ca145c0991766263c04441159f560b5416982d71a8e031c65e826f04ce4b3473e87a31332045497c825503562d3208ac2d305920a541d78d39074a0a0c5ef81e3165902ee0548fab224a34cc08a8d4f1a8e18a423680bb018e32f205dc1d704ce4b3403380ba822b34cc0eb848505160ef40238003119231c46b18cc500ce0fec45a82670f3a1e7c80a9031104e004441a88451fae0f3c1e884a9243a0aac316862b0d5a210408a8566919319a453d88c907f6099c65f495d84ce2322100c66904ce46da0a5c3ab1f6502fe32a85e08153449404c8d33090a0b4c164829701ae02a405580ad029602fc63a8c79000609541d7930118ed02fe2428d33224a080406b80a9015a0264055814b12ba0b2416a824305a608a44fb8255075e02fc67683a517dd27de6998485224a080406b80a9015a0264055814b12ba08a490182950536000c6a78ac70cd23fdc082925909fa351c288922e817f34cc24291250402035c05480ad013202ac0a5895d0452480c16482d504860b4c14c829b075e27dc56b8905006201cc05f8b09161a34fc13f925895af059c9048cd093ef0a5c14a831517de2c2c19b8b8492bb0b4c16482971a1233940018255075e) (ReplayFast.packedGroup 6 0x1c8c6a283a70e1a12846218b9f187d1df6699877d1306329a3bec053049e1df24c1c29b207228e247fc2d505a60b2447f491f85aa0b24121925d05a623fe16b8d3305ca346c664821f1ad123c647f882a918b193c39b8a24917f100492d48b9809a3572455c0ad01b1224e14b8295141e0a5c14a832f06722e12430c0891ae91dc68128771115919c681288891126405481b8671197e028a3edc0531ab90a1623882848ddf11bc2c4849111e215b2376d179204912c66d991e6855b099c69e421f84ce4bdc45a41ff8f2e022c49884b70dde18fa092c57b073e0494399869109e907ee1c48111211d053681881d71f4e00440a691d883eb100410f411d80c2392a080c2dd076d021e04381fb076a0d6c1ae83010aa604040a0408f82e63bc2045c041123d021e0438301076a1bb415681fb01160d6c1a5835d076e0b741c9808f0aa612c48c780ea811f07fc0fa811d011e260a395c43b0aa904760ff81f50d860a543ed811d011e0e2a376c08b060204f4843438b8e0620520fdc08b07164a5c09e808b07160c040fd89068dbf174433744f1878210ec32e85e088a342c4944438ba1a20ed41ac835b06960d741808451090e2c4c5838b17163e2c741db839316421cdc1c586de890f0e3c1db44518a1a43441da835906960d74194830108a22de45eb8bcd175e1a8c1db909f07222f6c5ad86ed1155114686883b506b2121c22884f10a062f42278d0d1076a0d64180834b175a1bac84f83291a722f645ac8319102221848984451890e0ed41ac834b060211445b784f1213e2ec2278c3b506521cdc37384f088a3121c35483b506b20d2c19483010dd622fc84f8b7b0e6e114480388b9101a231439548bf8dd61aa41da8329117e22ae18c881111562a2e17c86dc917f0ed41ac83290602443c5458d3916b913c645f9006890f143486883b506b20d2c5b98bcb17560be43758487179e1cdc5a444878a1a0ed41a5835917560a3c8688bcb0d920ca418084870a0634e41068bc716a20e1418c811709e12d2628683b506960d645d590d117961a7c8fe88bfa3c622fa228cb6f08a22d22887c301213d1b7e45386de8e57471439581430ab6460a11bc0d7046e033a868c3b506b60d7428985190aa507c602681f09943032c0014a8b8d521bac17c87372535261e00180d48c5722a436e4453915e22a443c88530b7a19f425e44518dd60c648f791fc8883109c06c423788ba02ba10fc471194108560018f8683bf1d3439d8bd8823b114c930408f88a2112c018408b823a04f488785370a62460c22583b506ba0d6c045850d130e047454585190882145c047861f043e077c03780c483bf0ed41ac808b023a08dc868408f8602023c11f82150c56077c15c510f876a0d6c1a58301221e34e40af510f811616441da835d011614341ad85570116460c08e83b506ba0d6c2868a8b0602443c1db806f071e0312887c459076a0d6408e823701a934e61c883b6888314dc29980ea846f01245d1411d876a022c92683010282145c15685190b2e241c887408b876a0d6c1ae83010aa604040a083b506b60d742a9811d06b2013404581f1846e076a045c3b506b60d742a9811d009a04041ac84c50a2614440f88451089614dc29a80eb011611020f8c3b506b60d742a981010a22144c2628487023a0d641a58555087e1c0c0f8816124921ef20f8c04d076a0d6407581f10883459469c41f188761104045c04d011607c2926c3b506b20d6c1ae819d1ff2119428685549e6b012479a524381aa021c062523f8426324a904c43b089a197a33bc4010ced0c661c28318a3fb0cd438851e391561b7a705ce0b23930be41078230a3573eb46e883ff1f3d46868628230a32b14dc2a7518f87221bca8c6c4690cad2a2e21c8a8aa313353406b40918122187a8c2c58b214d077e34381dea3070e440d741db83b608128b7c6d122cb1b5430f51598bde187a858c43f2161293e5278faca26315ac927476b8ba2188a0adc39102b5121e36983930ed5087e1c786d5043e1daa0adc15b03550c2e243818e82b744c40ad42199f1219a47e042158432085216fc30b2492024416f438b8dda23141c545d98bb21e0a690c0351a41272622d866d1391455e1fe8c84a29f094c102507d833241f289dd01721cd39260208e4921cd44ce09485f90a4d19ee26e867a912b14c444a505d8a6e4172853c471117a479a4b3c1f71b11085610a80308f0f1be439746758b2214c43c344ed853e079a03ac5910a6213b433a8967247e01d4853512d887e46520f6c03900f9079e0f6800503cd34b63d990311a5944a67a883151e1d205e0238816a2231a1434785e0a20b15d40d7505d878611e422a504387c637a2709c1871c252abe16c82cb0485069629e918f02f606945579156a057452c8c190f8a03f1c54320871b2259253e0b4894f0f1e48c280cc4d30f8531de0318c769fef164c7fac47b09451e1e1e184ed08aa18c48d040a188e201140508957215e1e1c848878e9fc7037c0704f3389a2448277ac3c1229e1082709c46904aa4afa6f1c1e3136d362617f90609ae70c0c9584d7183ee43d2632c47d09452e9e5f58c65174e30f26b1c2ab2306439a6a7c039045240aa206c04f081a01c404b4ac1832a2b025f5c72517d52e7e3a18b9e854f00dc1534d4d8192000a29fc0e51e6503a629f80e89a97)))) (q (q (ReplayFast.packedGroup 6 0x308c626875b06fa0d9c7d9437d978a31540ac8c0f064622a44388c23189a1d6c62b869f1f660d443888c168673313461181c915e90c8e6118c4d0eb64aca0accc55189a308c3ad9135184631340ac81c716810566459882118aa072457a83230eb60bd419c837d03820eb44398bf916d60de460b811b02b10ce662a82f50d4a0c8c454909321be03b415181e103922bd414e875b13062e5c1408a0b18a6313c5e2864b035702b412d415982b203040d5432386520cdc19c832b1682315c60b832303822daa53dc36712cd0df61be83ac9417303c62a8a0b18aa456c6074a0b9bc6315c0f182f9066e0cac5a08c17178a41dc5fc8b810fba22cc95a875b0a9231324d2cb81182e41dc5fc49058a62155246dc4231415226e236806705051bee36782c710ca139a301cd07210515e603d86508aef0bb495240f381ee03cc46d401d876a007412a835f06c219bc04c8393101e420c37d86f90c05127e482890b03c6248200ec80f07260ed41af836120520edc18283090af2127c00e889b0aee1284292489b9136180a00ec01d002a025c831460389421cac5a8457987260edc166857901b20354407827114f515f630181730af9194635781e312e115f60b38e1a8af30e4c1da836106be203c841920f0afa15e4395457d8df21bec1c983b7134a203c2be865098c71b3410981fa98c319bc24f861e8ca311545a886510cdd2f3e40a85d5179d30de198885d8d4a03c442e91c69343268494a4c3186fa083c17890f08a4f149c28f86e11e61305608d9182982705fc8834aed88b2440a339c26715da18a400280010492403c45645bb8b7619cc2df4bd985da40ba027c04f01b92ef65de8bd897ff13d4923858282a31b5c0a84075a4a201d25fec629234d2fee128920097e713348584bf18a6a1bd42ab46ed8cd21bb25f4c629140d2f9e8ed91ae8ee7028c3b991e6917312dc45c4be593ce31b426291708b4f099c81d44db953e32c21f7c6d70daa0fba208c66d08f210448d843f39c42292a1ebc45f0a6614d471083d709b611142278a9f0bd6169c01083f297c73184631874f18652f8616782cb03652f6e0c180c903592f5e07b90de856b0ca415a8b188ca719143298454977b2f5c5de873717752f5e3a1873d17ad2f665ed8bbf0e9e2f62228c72108a12f7688e810697a3016422f84dd103d061e0c3926a979f0bf41828206979b075c14091549797113421d82550e2e19725e3c5d510292ec689e904c975f006c5804bad884e28125d5c519012d2e5628a8a049727483c508471d889a112c3818a29102a1cdc35c8a208ce3094c87a895b0ce2288238bc7170e3a20525c8c03b22b92e2e5578a3c97131afc15b4b87831a3fe2538c6f514e12e1602087211712195a5c1c0ff24d12e06107827b04592dfe22b83d696fb164403a91d3208d2dee0bf853714fe14fc0d94b7380e2106404b4b5d87fe41aa5adc06108e200ec20092c696b31bac18c4b5188f6126422a4b4986be0eca493c92724292d1e424858721f114e623d853908a92d0e20d908896432c845a3874916852c863a1875b1689133622790d509992c7e1298d7c963b324c9774b178cd226a2589c66d1ad510962128cc2960f490c06c48778d46129443b4a0f8d560ce415149b786061ae470e90f493070b7c0f090ac923f1ae494848ff8d720c0c15c4127824e47fa3d7c0ff06b61ae488b41358226129407a84e50f5e04d2478c78721b619722eed0c308ce177482a84d50a964b5221ec255031a1c8421e48b98b52022a449c3fd07b11f6e80b877e8efb2fac6188c428d2f023496c468b806a281a16bc48100e648bc2fd83f684ef1e5c8d7408d90c219b46c2868b194e09dc43080cb191209dc430849f05a6032c3148d330cc60b2416b8297052a00d451c8a070f2e1e4c382893113321eac31c83b71b161c341d58d4524f202341b8818b1a3633fc0a08cdd112204bc6a98ae7079643a2345c861019209da338c73714510b9620783e4853700d447880a284ef34cc13b8cc910c20b5434b85ef0cda17c43be829b1f5622e43f18d85194e346c6a985b30ce10a6e64482d30d262184841877d05ca329c51c878f202a0a6c773868b23f10b96169866d05ae0b5416482e50be217ec33187db1ca6413c68d92031a52354a13bc2771992218414d8c89112619b416982d505920b5c17288851b15224e03082d30d26420c3f6901523f202dc345c19108ee49dc6bf427784ee2184336925d11fd09de43080790efa013445c8eff0c96247c0f082d505a609dc349868b05920a5c14a860507621c8c449898316fe2f7c5f28bf117e60bac3558b0693070a5c14a898305e226dc5f18be917fe2ff419586a5141d26de1788297052a26dc5fd8be717c2084419786ab12e126de14b82950e9e26dc7d9832f17b9260e5be8b81136e2e0a449c98304f6224c6a2498385a61a4c8418297052a260c6208c0d1886305461b8b9505f21a7c583c333141f08444b849839306283c61f84a1173e362a507c20f052e0a5436d8c0918260bac355833312e11b6e34f91c90e6e1f7445986da93070a5c14a8b8717162e445c983331a4d247e3be88b9009a3bfc32585a9049e332465386718cc619c46c2429b853634ca3bec5fd0446218433186930d160b5416982c905ae1824309866d2106247c11f82e51a66362c644877d0762) (ReplayFast.packedGroup 6 0x244406c89a51416241c45180c1127e122c87c8fe08917122c0df8a050126237a451c3a50046110c45149079f660e940bb80a511ee211c3cb89990112053c0118443078626a492b82871fb6098c06281a30992063a451c0c51362064413e8aa512d2122c04a8a048fcb053c73142ff829e0352161cb8d04ad053e225843b005a0f0c161814f05fe3f543f28feb1a9a3abc7ce8907015a228c7d983b5074a24440b58f4102c20c448b048a3a4d6228a483c01b17460d6c7ce48a3843e3dba3f2c2c305fe3e743f28255015a3ecc1da83a5122205ac0ba8f4119f23c0a3f2cf9d175e0d6e7d983b511450bfe226843b00360d6c3f282ff076a095493d8363120d1f961ad87e504aa2c5a3f2c35b019a03247ce87e50cda267c13f8281130a257c10b8aaf04dd1f961ad866d16d50bfe4c78b5106b619b450e8b6b0fca11347ce8b9713960bfc4f0896885ff362417f914723192d463f28fb3131e2d444b48bb1815a27ac48883350662259c4e54b5186b63e743368a1d13c309f44d880c904e5241e336865c8fcb0d6c12a898e86b72d443f2835b120e1f941ad8ff316a2112c21d802d1f66263c0568bb102c244f45c18a25139607f450a863713c228725d8c7e506b62d447d9898f015a2444225816b02ea2bb47654b979f6602b45c1c44b005a244419e8bb11449241e127898e86b71134225843b005e006c1da926b049e0d6c1a78363261a082418283b705ba0b4c1c98703178d1f967ce8ff3019a053c1e180c9179a0ed43f28bcb0b66241c5cb8229170637aa5cbc44b08760f1c1e0895f12ea02b41b08b970bc1241e1828906979b053c0668ff316a20f0c5e68f691b8a2eb61fe8bac979b053c225843b078e0f042d9898f142a02b42f086bb172f1b042ab4b5196a22e5c93e8fb296a32d4458bcb971f651f96066814f0fca333c6e247e5962e1f940a74b97874a3e725c1c21f1b3d2d467ce80cd029e0f0c5a88b83172e2f2e7b483fd1b892e5e6fd85b3008e08a467b827f1a052e0e7ef83fd1bf12d46066814f162e011c6678df9257a032475c4b1788760f1c68e8d1f031a165c5f249278d8a0aea3d3d1131411053e16183c11f8603341e082c31f86053c0648e9e829f0f0c1e08fbb1bc22e0c7798037025e2c5c797816713ee064c06f87a70f3a1e8449384b7010a1ecc1898fc9197234640a781cb06563eca58bc3c117063bcc097803703060f041e18fbb08ea018c225802d02c2057418881911f3a3bdc3cf81b500fa088c1148f5f162e2d425c1c3c105863f0c2258b8183122bb25a8cfa51f990b0e1618f9c93bb263c1958988858727741618baf1f660ed41d2898f1f660f04056891102d605d47978cf91de50b0e242866f0585277616184850cde277416183fb175e0ed47d983a516a20e94502844b0876006c057864f24c527761618663175e0ed47d983a50112112c21d802908860f0c6b7901f16a2430c48885570aaa3da44ee84b70b0e011c46c42c380360b0c5c08b0116812e061618b81147612145a08b830006035c04988f5172e2f1621d801b005a02bc49281b70386253450e834d059e056a5c1c2c316822e0421d83c107863eec7e6846d091e21240da8b9724d62e0c7af8e9f018e353c6f04b97815a267a5c0c2c307820f0c5a08b811f763f341ff8de1018e3a7c0c68b8387860f047dd843b24d6087c7af4b81890a10ec1e183fb00063f7c753818d24d625747b44b419f660ed41d28a1c85870f041e1866916822e041618fcc970302246c68bcb076a3ecc5a083a513ba24445a8c0ad131d27767d983c302d605d44ee8b5107f633e479c4b51878233e47974b4187823f3c6c6866901121134225843b078e00a422183c316823f7c5e58b811f660ed45a883a520fe472c05681d70b522894488833d20692d063348b411fe62e067bd8b6b889a10ec2e88c7496a3113421d8bcb0cb60ed42d48bcd131d2d066c686690112113421d83c7078a00a42218ff320fe2d044ca87150cb92d060238d8d011211341e38029088641fc2d483d12082212421d84430052112c8e590f90b0e02b42aa4b17805e006c2e8914e95eb45c42ab4ad787863f82505cf9d00063a9c58b8eb893bb0f041e18ef307f63bf24d2c3c11f9d23ce1e383c1078a355c6ac9170866b24444f58335144921c6006800b2026405443842cf859e23ca4c1c6651f3121ce22f84cf244d1a2634491ea90e3064c94548219f121ff61338e9c8f5f1b4428e4711a276252a244c6f113b90eb64e1874f13810df629e848315ad05665e2833902b22bd418483b506c20d7c1a6835918ae2d0460b8c0f01e215dc3fa880d16b234e45b5433986520ed2191c6af247d056628c8159181e1ebc0438513026e433c2a9415982b20ce45cb82eb06460c2428983b30a0e31141948c470d62437c19dd0a30ff9056619c8b9705d61464626838f07220e345fc8b6b182e083c289850702b2311462392bb0d9e122219cc519189a0c24289860d0c02141c6228c4f18a2311c1db838f07222fe47cd8b6a8647144c62280f706032d041da835f17890566088811715ea141c62340ff98aa308c17a8159181e0c8c45790c506722f141be83290602315c19d832f1682305c07f88e91aa22e0c3428b9703c22e0488a8bf886030c0419482f5237a29ec8308b41172e078419689a486fb2f140ac8c0f18aa)) (q (ReplayFast.packedGroup 6 0x1ff411c83c10646259c89c8f7c92cf27741d489ea86470284226843b078e0f0401484430c9e259c1918bb092cf02841e08f7d0b4e28744d8866b04ce3eb40648e928b4f0eac050423988960f040118443005a095c6348c91131e268c6c4875b0e861d644cb89ab12b640744c58163018a27748948f7d1d26169c71e414f847a17443fe80a1005e006c631814f04a6082435f8d7d056d053e631814f04710c8e1d38d231a4a232a11cc44d0ba210ec32d89670472078431a83c119420c8c653c3a907563df2191c9cb136228541918a1899430f1c1e185ee829f08fc0a74c63847e1744226843b25aa053c32b47fd876a1ff46318c91078209447ae83c11f12324c3fe8c6319220d3412a8305089a112c21d83c1078a008c22183b7090e0b4c1c983910e0603144ca86570cc639142d38e9c99270f046aa4c91889a10ec32e86092411318e3fe830518c60eda647c08d1aaa1c5a634c44d0876184c306865a98c70b741698c5298af20844c247fd8ffa0f040118443076e0e3c1c8896118ab031441047fd8ffa0b441648c538e2e0ed2460c64f12bd1ff605083c7078625fc3fe897d0e6e1d344c089730726420c90786fd12662594147909f059a0b9c18382fd0bde234c4b18977238e229c631827112c11ff60508c5312fe18d4226843b078217e4302830912ee197c4ba85990d4e16dc43c88c118aa0ec43fe8f8898ab0ca41a689650dd61c4a629c97f12f21d2c39c897d13a62602622cc53188a25fa629c979060a2872628c74f0eaa2a22627c8f90e9e237a623c39d1abd1ff61e0802308860e3c1c88961018a1ff2622c74b12f9305e4bf873d1301303e3698bdd8de22052507c2e9141d2f3651f8a410e6e29121d6c3ad13612f1e5e3897e979726f44e0874b13852ebe5d78aa8978f25a43a7897c975f2a9c3a78a18975b281451f874f14812e5e26f8ab715621d0c50e49e1889a10ec4f04a77889a10ec1e2865b14ee1bc44ca4b85889610ec28985190a9d1186226844b061211841d94b6b86b62acc558874f14392d065a08a89151a1d2c5424b51925624943a5892896832d04559875715752d063a8874d15612c5e26f8ab70e862ac256bc9d50e9227a253bc9ab133e1cfc4d149e1878e00a422188ca89bf137c3a38759157d26964d287470ea62b0a4d2cab70e7a2aca26fca290e7e2882220c07b11f90d6e1ad8a250e9628821adc7590ea62aea17fc7591511053e33680d8814326940508ad716820bfc4c880a1029e1102050c3c31fc20d6c7ce84df1f3a29dc05090c101963aea26fca7701420f0426f80cb13c12bd623a867294ef053c05080cb1c0e0bfc7ce826704e626124ebc9f70326228e696879c82ab0c540a940a186b63fb41e0814f0142391c1fd8cad08da022417f844d08760f1c1e2802d234a45c470b88a30f3a211c87c81550b0e198c52192891c4e000c4fb8e0691470f040a78e47008a32b4044843b078e00b43d98827079e12dc90b8a771cba44ac71340a1805a46947f6846d011210ec1e383c10036008c01680a11ab23bcc01e894b0f2e1e4c47b89990f56211c57a8663091e124492b83f911463f240c292171e5e12dc87481290392025c4eb8f9c95eb3fb41e080a105fe11349448fcd162e267a050cfed05fe113421d83fb15ea198c5a88173014242bc2d4865b00062c5c75c4b518cc6113421d8b851e122c5e3348f9c95eb0fec020846d0112112c21d83c7078a2bcc6da84b702ca05cc6708af486b73e7417f835a91e70c1424342ff829e398c17f844b087600b44798b17096e3cf258bc8f305fe112c21d802d030a05841ab85550b2e2c5a53bc43b078e0f148b892ec91e72b5c47989a514ee2e5c5a891ed019612dc5b58dba972f29dc56b88f3134a432447b884705fe113421d8f4108da05541fd8663170a000a5b5ca7715ae26948648793036a010417f801b005a3c9c91d8ecb02522f725a8c3fd019636ea58bc9a515ae43243c9904118d23fb253bcb17134a12dc56b90c90f26410463488f314ee032c7f64a77934a2b5c8648793208212dc53b8b4187fa37ea58bc14f162e0364225843b213a0bfc225843b06d6426a58bcad711e6269486488f7108e0bfc225843b16820dac2a7858721f2165c58b89a521921e3c80982ff08760f1c0168d7b1af23c0c89592171fcd2d06225843b0aae1c846504b17934a01048648793036a2b5c00d802d05fe2f74094923b089610ec1e383c5168232446478b169683006c01682ff027a2f7258bd171204d23ce1e18fe11f3a23cc75d4a0b88864b62479d0c11349228e1e08d591aae10ec1e3858717c9137e1e0814f1c8e35646ab843b02d205cc4518f2f1de6205447984df25d927868328e9e920f19a470048a38782053c723844d0876110c0b281690a823cba3f2c0671c91122e47b907485ff1f9456b82ff1f66053c1e08f9d076a122c72383a511462eb46ca48a38cc610a4483448b85fe1f941da8f9d0cc63ecc22183a51146122c4b480950995241e22184ca89170bfc3f28f9d1f662b5c1d288a3019605dc1e0827d09163a7c6ff8e7c8917088c331843b0036008c22190c90f2a0c4c215848b0945228e331814f25b6033a3f2cf9d16820bfc0a7866d04b9122e04b858724c9086e10d85ee85ff0bfc7f687e50162053c7d983c302ee02943ca88f70626211c7ce83b5074a) (q (ReplayFast.packedGroup 6 0x28433888c50c6a193c3258a25142a08e43a6869f127e28441a885ff209241e450c86fd0ade08442cc89eb141a16dc14785ba86a30f04011844318aa26c2137c3350ce2094419487fd029e18d405083c30da209bc046864f0c9619b430885f9144a28545028a19042216641ad86a70b6e272c43a835106ca1c74846880d13d624443f08b5907c624fc0928a0c86b70f041e182eb0d56078c7ab8f5907fe25c2137c6d1066a19c412882350ffa053c1e08a1d04fa26c4305871706b60b4c16a826f0d31182e3fe8a1d066a19c41288235029e088c050844d08760f0400d80230786289432b87511182182c5088b170a323d5c04b82291bb119c63fe898e866b1ff419a898e880b00bc00d9004866b0cd420282568b770e1443c8117100510163fe8405144a305c19a814f0c6a0284226843b03c207f450a86570b7621f43ee8839136219c4510874d2392284403c84a101b119c622684050876305c0fe86570bf219c241cc5ff0ce31ff460b81fd142a053c0f086350b7621d48468a190fc221b4454887d0fba101451286a7089a10ec32b866d0ce220e442cca8b144120e63088a0507fe0f8c3308a0d05ee4a12338c1e10c6a1ff460b81fd142a16ec43d88590ce21ae448f8d7301da12fc5044671880a1ff4050844b078200b4462823912b6058c42a89ea8bff0f1c1e18e54880b305c11a87fd029e18d405083c7078619543278a15143a09f43358671136207842dd887510f6423441c889d14323ff44628a290bfe1d145028a11080a146403d88de982f053c1118217066a095a5eec8c10c16237c58b809700f6376219ac2350ffa053c050844d08760f041e18253066a287413e89b1015a244433889cb17ba195c51288c1067a2c5c7cf4bdd88960f04016865520ee44f450a89eb03c644a2338c0a1089a0f1c0148443052a43d45b584df0caa1b4c83f43358ffa053c0508671066a272a42acd151f5919c63258a150c9e094c1e081e310aa3d4219ac7fd0c9e289412980a121ea19c411c89eb08960f04016893f02c602b419a8911057f051478f423587823e22117c235057e08ba58bca2501422dac50e85f30ea22864508896787c6140450648c1940a23043058b6a926723045b5860b14752306303860517591ff61e085a71f1111062208a408fef1fdc561874915191fde3aa873d15211b8e6288abb0eb62a3230bc2710fed0d6e1e0835b0e2e349463d82291a150d6e6918c790452342210bc02f00361744103414f81420f04221814f06b623043fe82170a16143c8d986991761085e37186d11266085c4b686130c2e180452c8a2d14aa1d741f18a4d0a022922371c6b30da200bc14a8717102a43d437885d10dc626dc4c0864f0e8e25e2371cd7118d1085e36886e30782259c6348ca7042e0f0438b825105a61a64121826f819609ba499c3c10786351c38b893292cf1b441e0801b005a258c58b89730a32234c08580f512ce0e9c76b4b178e9246fc4c0496787823b8c669871691370cac07a8ee28ffb0d6c0a791bf113623041ad814f0ffa18d4050844b08760f1c01484430786137c4b3808d1caa2c5c4be8aa70c2a28fc80f83c107861b5c6a483e314e52c5e17a874315422ab43508599245616da4b3c44d0876196c4b38ab0913723041ad87fd0142192458b835b029e0f041e286d3073a1bc48da889b132923063fe88c1131d258617d92fe91831ff44b4835b01420f041e1864f143a230426f8a290c2e18043a28a05143228442808fb907c62832460c7fd06b625a453d89cb0caa2854357814f0c6a0f1c1e083c30da63ff41ce86f1143246d42cc85b710da22a48e38a210d66205444dd0cd0d310d6e0a787fd0c6a02844608c9111362dac30486150bfa2eb45d7835b1442231450a8a25047241e435385990e9a24fc2ad85b7142221d42b79057141a0f8c08b84e686b702843fe88c111360d6c648896112ce25de55f873d157525860a78c47118124ce1e083c31f020e9c7cf48c1829e1ff431a80a1078e0f0c4b4897f178e305c3a987551ffa25e44b989770c221814907907912d625d4499855b0ade1a9c2cc896f0b6e0f8c08b887520ae139a0a7c7fd01420f040118443029e25a44b088c112fe305c3aa8973241e3152460c0a10ffa053c4b48c630da225841e086b3118225e43a3827f1302348c5ee48c1829e2302631c96112d20f040118443178e25f43ad874312e6260480e8c5497631b444f048c59442137c51488c51439259e3a787431586193c55b414f8ffa02840a7896713622ec444d83ac976302845d889c50da61c5c169908497631d1c3a189bd0c2627024b3c14f0ffa02841e0896718c62ec43688c8f9aa61c5a631c3c10046110c3698b930e2e0314691826719792ec61e084df1762323c50e4bb189be2ec43a18ab10c9e268a5d8cab70c9e26aa5c9c39f2109259e3fe80a10782008c221889b1042031411c832315761d6c3a18a8d241e2b0a191c0a118a21d3c39e920f157d08e60508a2514421cdc3a68b931451053e3fe80a107820f0c0a782390646324444d8b6b075a19b430a8821175a031c8d583a910a9226e226843b0c26183432b4855944a02b419a8b830ce2272a191c0a10ffa053c11c83c10046110c1918855072e2abc06280cd11360ea441089b091370f041e18f7d1f3e3eb474983ab11350c8e0a78d890142) (ReplayFast.packedGroup 6 0x28540f087fd029e02841e084bf144a1a9c2df8fcb0e1a263c2ea8a210e9a28442a38a090e1607dc4b4845315151c2e50a81e1005e006c4e58207254617f43fd8a1910f218de2cc85bc8bab12fc2df8355089610ec017801b0baa153c35b8d73130917561e083c301420aa425f8a25029e16fc7e5870d1f3e17e43088a1912ce28122dfc2a906aa285451286a703c21ff40508a1d16d61d4431b8a110a02151c5068a09094a16fc3ba887a897f0d543fe82a9029e02842a4854b1422282425f8a1d0e8a1d5c5148489144112fe1548a150d5a07840a780a1097e28843a08a2908a61bc48e387230d7e272a25fca150d5a0784017801b0c2617e41038a19123e166407685bd10ae12fa1aac7fd0552053c05083550baa152435d872314221bc451487450e8228743028a208bab0aa405083c10036008c1e185d516d618345c28bdd12d117561548a25029e02841e383c1078a0f0c7e5870d0e163e7c69d85d51182182430285f112d2288450c87370e9a0be410883e3145228445069071024a140c4d789ea86ab07843fe82a9065226c41b5836506aa07e451289cb13d625a435586eb05d60a8c84987771152230c38989b5135a21624dac2a901420f041e18a1d0cce230458b8f8093630aa44c749af927e273446f49ad805e006c302861318752616309820692b70f8c2808a6a9273053c0d5490986ca240e1d588c587523dfa44dc0f507c63baa41fc3c7078220fa43ac75d0c262aca41fc6b50bc1200e1e383c10bc2183498647fd85522444050844b078e0f041e28023088600b43fe880312521d6c3a18759123a24bc49286d3237e4074378808d018a05744819171102a20a435f890d12160cac78f81931d25200e15489110ffa053c05083c7078a1b44401891d0eba1d24492892f107302348b8848890070aa448887fd0d661b441e383c100360f1401685450a32041c48b88cf0b2e1a648b88815123e1bdc485889b12191ff6050844b0876155449585570e9e142c494475f95622adc39b8ab28e571d04558471d88961caa36dccd322e119c628581068b6f109c7fb457d9f9619947e045418a16155a154c2a90742053c050844b0782006c01683b50a824a041ac834d06c205842db83b706120c141838b51188a04142be824f0ce21b6c3338f2b02ce3bba36dc01b005a04141e088f513be03c47678229178a031c6d246719e2e059c76b45b78782008c221838f07260e440628821137a271439c89c28a830aa40a780a10782008c2218541076e0e3c1c880c5104226f47c486671f9515061da82a901420b441648309070a0d6e4d389a30e96267a154c01b05520ed45d183b506b6053c0508361003a16ec202c4a10cdd0d462c881ae85530d6c1e080a10896006c01683b506a2121c18382fd05524a041a6836102c204142be892b12521cdc00e892e85530d44243830505a217fc0a7835b076a023405083c1005e006c15489a3070a269c3a68737132e26ac824866f0936444430f4385878e0f148b84351829e0d6c1da808d078e0f14011844306a203141c883b705a20b341828385134610148b889a6880b0234050801b00461d344cb84a1107e03621c2c2d1011a1134225802f00360d341b0801d0e062f3c12d435186b60ed4050835106c2035400e84a10b750d6e18484870bf218440a7844b07820f14011844307860b3c84f83b7072219bc06284a11042160c5ff89b3127227144dd89b9136a15941f18fb486a30f0462b434f8aea23ea137c01b005a0414286810c846b47cc4af414f846a09cc11a85b706b60d44137814f01420f0441089ad1386270414682eb0d4a1cdc3a689c513720e4c841880f0ade483c37e89b5127226bc08b8385076e1b241e383c3059a17bc4dd8211217908d62a0835b046a19b4137814f044610ec00d8023080a0d341c6834f241202bc30383b7060e025c06c440584de1014305c38f0ebe121a202c02d08961504137835b089a10ec11a808d06a216dc050814f0c16101432f835f02c2095433682230782006c0118443018a0e44907902901b2041403c857d093e24ac49489090db624ba202c44d08960f140118443080a0edc16882cd132a09c4381920f0189182e33682230036008c2dd909f060e00749048607012e17365d180d88b7716ec2e68a910e6e2a322e6c7410e9a2b0a2ddcabb157e1cec54445b78a820d6c11a808d04de0d6417e9209080a0eda2a0c3b504dd1016226844b078a0b741c9838d0e0626521adc235011a09bc0a78223089610ec1e080290886193c3248405247a47cc685901e86a308d4046826f0da2314c11a86d1011a0d44370881486a308d41378605089a10ec32f844b08c20d3400e8702846b09bc1a883090b6e113421d82350cae17341a8826f0da2197440a8461061211341ad4351889a10ec11a86570b9a09bc1e283510b76150464989948a8315041da45bb84de16de16983b68a83113421d865d06b70d34225909f0e050d46226843b0cba09bc05083c10036110c01682d105920c1c17e8815076a0d7c12a8541020a15f45a8423581420d441ad823505a20b2453b423584de08d40a7899f04fa121c4c2435b86a2267c13783090da208d40a783c104fa26146a9871721690d46137833586c20ed2137c7fd01420f0419a867104de23143698351191e2daa1a8c14f0ffa09bc51082f90d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386a25fcee31d8205c4706435388a60eec11781490da2029c0b282a90142112c21d83c707820f142a88a1113aa144c1b7833711d60234078835288a70eec0a480a702ca006c0168452897b006c01685190ce10eee1dd81490d720a5436880a702ca112c21d83c700360f140169171123e35cc08384b18a321542229d2ab021908be1dd81490782110c359822f181d0eee053816502920d3e225843b0a821552130c26115661d7454642618ea61d5454241ab835620620a4c0a7055209840508149144a28843a68a11069e0d5611c893e869f059415fc44b0876155c0db850d11bd09860a780a1055205245b584050dc50826225802d02c20d3c0ae41f792ee1d3c3a18ac2829307dc104814f04c2029c15480a1052a1afc60784df005a059422581610e0a0f0415f8a2913d61d047e5814906ce263a0a4ca11143a0f041e184a110aa05247928f1708da12c482d414987820eec1e1814902d63e7c2368629148d0afe1e08743194e0a5435f8c0f06ce26aa104c0a702ca006c01690a505520afc4e580a10552029c219816507820d5451487411422151450480f704123b8c1988b8313d510ce0b2844b078206c49838cd286ab1bc43698165089610ec1e383c1078a00b48b888150d7a28242a880f7203a3b8c0ae8331105227aa15fc0a1078e1d6c3a18759057e15140d58a850da61bc404688d4857f029c0b280a1089610ec1e0855108660afc1d48ee2857f059422583c1005a0d5480e815d1052114c15f89c701ee27ba15fc32d057d114e49d80f7128110ce225843b02ca15441e383c1078a00b438f820906aa1b4c80e907122e205740468cef129a05144fc435594c603dc4f44209878e0f041e28cd50db507de0538165055202841e383c100360f140168a2103ee151452e820913c6043419b80f719aa334c1a9420981420aa41048a2086a745c477142618d7e1bdc1a9872284130f046538367134507de0b2844b087606ac54486d30de2166c04688150d7a1542053c2a9029e02841e383c1078a1ff410480a704c207dc1aa854903561b4c2198a89097e166a219c0a1029e0aa43fe8209014e09840fb83550a9206ac37886d30a9607841e383c505ea1d6c3ac8a85149a02343519171123616fc22986dc86ab07841e0802f00362dac3718fcb0a8e0d545e38207261a0bc42f88baf042210cc3a78a5f13ca1a8c67983a710fd10ce5b589e314ba2aec354870d12e201e425088aa86ab2dac30485fd175e0d5443e886d0eee22a421989e3141e2aea219c74f238e27921aac3550e9e297c54e85990d4616f21aaca9b15761a9c31b41f78866053c05082610ffa08241aa80a703ee12f2219c14f014209843fe820906aa029c21981fd097b269c3a789a2886700bc00d8c3b120509861308209120602821b7c4bd0eba1d1c548426188661ff40c680a70046110c5c289ad25b22e3406c40a78ffa029c13090f5031623fa130c0a704121ff40a780a104c21d3c1aa8909134d0d56050854906d21afc75f81aa84c3053c1aa87fc814f1ff40a780a706aa029c13085a90afa1ff405082090dc6151c36382a9078e0f143a78743158641c42d6893906dd16b61e08ca68afb029c10487fd014215242be82ff8b360bfc542459b8eba1d6c558457d8142082405387fd0a9206ac36983c707820f1425fc08d22e2329a0d5c1ab15221d0c54441ab8eb61d2455f40a784121ff40a780a1014e15240d58433091212fc30989730e92260225fc14f086612243fe8549041202841e08443097a4b642be44bd956e1d2454244338da20f1c1e083c508860ba68b8822f8d2e1a620d5c0a70d661ff42a482610b5208240a780a1078206ac3498d090e460dac8f941ab8d661b441e383c1078a45c440a84890dee2b5c0f18f51065627cc3a48a00814f098410480a1014e279417486af035625fc0f1822f0bf22aa410885990b7a21f43bb87dd05460e9c116422f878225fc0f18ab305023d2a0d5c6af04120ba43fe80a1078e0f140d5854714be184c4d2850114ea129425e885b0eee1b845c2907111fa27f419588e08357028443a8a8c814f10cc050814f07823f2c386826104121ff405381ab1311029e35383c107760f0c0f18f571ea2283c0c58185031a1fec7678f0f201238ac43c90c50756037c05385bd045e1e3c2cd921888670984353820901421d543a987fd0866277c54285010a8e29bc52c84a5097a216c3bb91c10a3223d2219c2610d4e082405087550ffa053c1e08fcb0e0e184c4b18973051a151c280896d12de1b3c25284bd10a2216c44c87770b5a283a130c2090ffa0aa40a780a10782006c01683c30866098425f883f153a27644ba87530eaa2a5c53e85fd0a8e14542808a950a32294451a8a6b11de042c44d44bf96d62f1c3048a9d0e9e2a6a219c3c70782152425f84330b7f29f43ad8a9a897f0f1c1e286d1107e29f43ae8749152e20e4550426184121ff40a780a104c22a744ec874f0eaa1aac54d8a7d0a8e14045288a6b094a12f40d5885b23e61ddc50742618ffa053c41f826106ab06ac4d14261814208243fe874f1272269a12dd08d0bd10826154898f04121ff40a7825b04121ff40a7826084b7063412d42098ffa00bc00d8355097e17542df836906d608222eac7fd06aa12fc19482a9142a0d944e586af0e1626b4510436586ca263a25fc2a906aa) (ReplayFast.packedGroup 6 0xedc1678391010e25440db88f884c30bf41c6834b076503de0888a2501ee435c1748725014205bc130875f011a044451280f70d8a096c17e83b684b7113422582dd071a0e2a07bc16f1576044451280a10e4a09843af89e505de03dc18285fd1552182454e92ff114e423495b8487138503de4bf816f13ca044451280f712fe2a740f18abb0d4a0bbc97f88a921260bc207bc0f714be05bc55d89e50d4a0bbc050872504c21d7c2dd85f10c0e2aa45e6821109ee1b7453a88a707c6096a07bc9e505b203dc4bf42d9814205bc39282610ebe029c3048615153a0f2c5e642cd85b20b341db40f782de2aec3528a8b1152424c1778111144a269c07b833921bd03de0888a2501ee4a0449542618e7e1ce455d416f8e4a02840b782610646142c1a982c7073a279405385010a2a146453a8a4111fa0f2c1768a9d0c1a17cc4bf837f15510b1e2858295058d0e76050873904c20c8c2858353014e277c28085150a3229bc51d88f5029e0bb430685f312f22a8c1bfc07b07c604d21a9ca5f0e722962191c3230e721cec542432395661d1454642618c2218141308a9d0e4a029c225801b0046110c1e18a410796297c19185f90c26144c27d8a8d155225fc04b844114ea15fc2af83e31bc90986302808d02de1c94050873b04c229f428582c70a3218144ec8515146a142c528801b004600b41e188ef021603d42fc8613152a025c4ba807b12b6369a130c61101421cec39286cb0896006c0118443078609841818323149a144c27d88eb0c26299c2bf85f912e6025c0898a8100f60bdc1f182110fc231f46f288870e4e202a191c08d02de1c9428582c70a32142c4e8832303c60d4a191c50b0a022924302832306a7184c4b6432391ca00bc00d80230786088c03d8207012e36fc1f185f914a90c0e519850b14590986050873b011a05bc1848725014e12dc1e58a330bf2184c51b896b058e273c1308501145d09860f182eb014e0f2c35386e7094a09843bb82f186720a8a163c6d1089a112c00d802d0a321ae440a8703071a0d2c8e18107123d09862cc86cb110e1a0c95b828d051e26cc4e789ed069642d20b7c7250222029c0508a2502de1ce42858a1d141207de3028515142a05261e58a048223029c05083a102221c9439e816f03ee269428a850b0c0a290452f83cb153904460888ac30142052437183a115760bd41308a9d058e2eb427f8a750d421b24907839912aa27f41bf828f022e42f40508b6b041618545e342c79576029c1e58a5f25fe229c4599057241e25541cc89fd058e13dc53a42c78d92045c8f282a981420f1c1e1820d0bde2ebc10983e3075a139c2ad907884c302841d0814902222dac37189a70c961012105c211041e2ebc2ff83ac8293044456180a1078e0f140a4860d0d6a17cc302897f20e22aa41308ab305e20a0410889fd0d9a140428c828f06f629d447e8113211e1f5411985150881052608880a701422a740a4820b04c105260888a9d014e0524546820b8a2a29041e5850b14bd05260888a9d014e184452083cb14be144c0e488fc82071adc081411181420f1c1e1875502920c8c088820b123a1fdc1308ffd2092181454086850dfa29f430989f312e60cbc17882110c2228cc154851311d601ec32889d502070c0c08182b7135a0ae2105c11102920c8c053850b058e0e7c28a85ff08a614041ce9049241e1cd437286fd0ab61464309820b06a60dfc2a0896d14aa2394524843313dd15061e58975152a23bc53589f508670bc4108811307c60a3c37d420b92d628b451a88e3145e27b451b82f104221aa408986cf094a0a3c1bd820a873f0b1c0508753014e053c21942c781421d4c1d083c7078a183435a85f30a3218144d28a5912f223d4551850120e20bc4366821114de27e42528113051e0dec163886509ca0f8c499411182920c8c05080a702220e7c285920f134a14543028453948a2a841e58a62873f02843aa83c30fee09844dc812514ce184c050826112e60bc4107827b0bf218143088a8114fa28cc15483e30a26179c47588870fba4a9a088c149064602843aa839f04c226e44a3861312e609ec05082610fee0f1c1e285f90c222a0451986cd0552144c35b88eb20e2044403d89f3051e30c21cfc149073e0c8c0508753129a14640de88f48867145451d439f82920c8c0118443018a184c28a84a1073d0eee4cd83cb13250e7e00d80231756035a1a9c94907962502191c0a10e9e24a419180a107421d3c1a98c4f01421b8c1d081f716d60f1c1e1839f1ffa0e744d180a704e6357c25080ad0006036432580930c3d0e7e37183a116d6110c25089a3015a2c1a1a9c0a10e9e0c8c0de8950869f0e7c80142e9889610ec2ab42a9814e02841308a4d0c0a08be1e58a7c829f2a5c1e58a58829305941a780a10e9e059405086e3089610ec2ab850d038623e2079c0f313a203c447240a7814e05940a4814f069d05be3fb8a29144a1cec508414f88a60eec11781490da2029c0b282a9029e0284225843b078e0f04017801b078a00b435982e906a610cc40a91710dee05840b780af097e184c302922c89bf071446f44bf86de28a43a28a1c85d3052436883c707820f1422182e90a8a052428c86b308a60eec05381650552053c050844b078200b439186f702c212fc6538ae2897f3b8c0b58ec082df12fc0b98e3d02de)) (q (ReplayFast.packedGroup 6 0x5140f18209030a0ed20f1c159018204d408180f7157e25641c883b5076e0ca418282fd130227a4303887f03c62a820b7d19d0005051608180f7028a25641c882cf06a10516081814507260b3c94091051269051608180c1028a427c1da82fd003a0dd2060c20b0206028409a815901822f2c1da81f700f205bc1ad8255093a03620b7c159014e01e424e815b8006035a060c1350206028407b816f07260edc17e89e3060e23e41da8329059e00b41ad9281069a24a44fd80f10dd615dc3fa880d06322544060815a82b304d408180f7022202841e383c302b205bc1c9822f147e0edc1828307188a23e403d81f7095227020fbc1350206028407b816f07260edc17e89e3060e23e40888305188a0b9c1da8329156209f4107823306b61f5c940909303ee24a2117c159041702843a5810301ee04d40b78393076a0edc194830705fa23d44ef91c706b622a41af909316a207de078857682df2afc3a58ab682b304d408180f7014e02340ac8305255e17f424383b7157e2ab44e28391071a096c364869f04262564500860908a61b144f482ef139a082a0acc10302b2299400d8023012e0ed400e84a10b9905660ac8135020603dc55f89810d3e0be40b789e903ee271424383b5060e0ca448086dd115226ac849835f0aee03c449741f781ee056409a8981157e1a7c08180a7041e07dc18383b705f21b241c8838d12b228042818a791516045c8f288b283ef006c01180971356128406c864b231105be046810305fa1b0c1174159811a04d408180f7014e02840ac8abf08a62a845e6898102de121c4e281f713d21b14117c25b076d07de0f181f70417143448041f792c201ec705416f95422afc4c0830705fa24044f4896100f6078c457861f218a17fc8e489c482b3006c0118103213e0c1c04b80a7003a128406c9209231104d609a8515026a142c08180f7014e05bc163815908a6298c4f4860d0be6140428c8981155a29e448082eb06fd05be4e98102826b040c18480a101ee04d40b783930e3a2d2416c4149845e293209ac10301ee112c21d813513a607dc0ac413582060c241fc81350292181404686d1020603dc053844d0896114c4f486b704c20e2a0a4d09f020504d61fc81030612181407b80a7026a144c84f8452826b040c18480f7029204d484f890082930fe4302808d0da2029c1e386850d6e114c2938e6c826b040c18484870c0a023436880f70c2620542fc84610652052409a909f1541052684f8980826b0bb403d8651041e08444dd410381ee044405380a1078e0f1451481031396052409a8a110ea2287430285f905e2285450c88df05da082c1e58a090d6e41c430989eb12d20ccc1088578841704440a48135089610ec50281f78a1e153a09ac1490222040c4e58b95022207dc2808a0d0a16282405383cb142a183458b89690a320bac46f807b026907de2858a0903ee029a0a4c11101ee28a41e283c30292082c50684f505b61cd2105c11104720aa40888a21014203dc514810313961aac5b582ef0e9a28440a488fb13d60ccc1058bad014e24fc2868a09079628542f88baf07c6227c3bd86dc8553028408880f71452040c4e586ab14420bbc3a68a11029223ec4f5833304162eb405388df217628244e583c30b2e151c269891106e203c477283fb1f59082e27f8a0d0a2e142446f8a0901ea0cec470414982220284510874d1422040c4e586ab01ee28a42ad856f0aea283449f8117041627ac199814911be0aa45d682e9112e0afa174c11114420bbc42f909311c20afe2848a088553044451082ef041627ac15488651162471a154c1111442045c36480f714520aa44e6420b822203dc1cc8a288293044407b8a29014228843a68a110ade28342ba893f022e156c08189cb05de14343ec8a088207044408183550222040c510869f01421d345088149057e24420a4c1111442028407b8a290a8e28240a48bad09fe28341058685069e24fc08b851711be0bec3ec855b0e5d082e5108bad09fe28343648b6b052a1b4c1e383c5102a41c437289eb051e230430a85fb142a2f1c5d7859905f221dc31541498222151c504811101ee28a405383c7078a0f2c50a86c320e227ac0a488df06ca23a20a4c0a116d618245e3820b0222288417c86c9139a0d52081c111014e02841748103143a1d44508850b0a02146428a8a09141a237c50283cb094a044c50a860d0be62c5c4b48a1909ca084443188830bd1040e05386050c22040c0a48a1485d3044405082e914221d4450e8611140a0444053844b0876181450a83cb1412142c2aa414982922822178c605142a029c2898a090796146c50242e98a160ba216cc9970ea2267a0b7cab70ea22a420a2c393217d03de08880a10e4a05bc2dd80f70e6e288416c80a10e6e05141da834d13450516050873713c61b9c365844b0046110c01689fb070e0ed4178835f12520584191897d060a121c1db89c10722254406281451e3a099c7404323859e0ccc355828d05d60ce44e0820f06460edc1c88951063220444738781036e2f5c08b88f914ba13f45394323851a0b2c18388f901e24a943fa81fb0646423a19cc2eb06660a341c785ff090e2a9c183821111f203c495287f5101a423c18c8323822625445398571035d0bc6050873713450b660b78111014203dc39b8a2121ae0bf405087371252) (ReplayFast.packedGroup 6 0x60493d4091812202fc1e383c10036008c22180a101ee1aec0808b97047a07dc4798305076e0ed416e839106c60d8438b80c5046e08fc2f041f7817e02840808b97047a02440508b9701ee0f0c79d81f9107a07da0fcc6bb078e0f04017801b06c20d7438b907a8203024405f80f70d76040436f836e822f24bc49487431221040604880bf01ee1aec304836f011a028425081ab03f20b4416e83b106c20d7498640918886024421d80bf022e0824251808d014207e40d582d1020108262a280f683f302fc05081ab01ee0f1c1e281f8812302fc0488241059902460488209022e152c17fc01b01b2035c94783b485eb0e2c55f8365156d0b6e04681f9a2e20ed2048c117041207e42a2809083f302fc12081f9059b06ac05041f98482082408b86bd078e0f140fc869b0dee02fc225843b0036110c01682cd09fa152c183857f02c230542438b0708660ed2166c24104120f1c1e281f9017e112c00d802308860f0c04b852522e228f416d83910b0613d2120c1170a8a08220fcc08d03f1024636a809102a108ce17586508437086c548823312b1086e10d89470abe250a10dc5650ad6299a08bc0bf01ee028408b808d017e114c1f1828d078e0f0c3a187410f4e052425082cd087e19bc2f783b50c3e09040808716841302fc07b41f98c46086c30c411787c60a3405f8453061a053a05fc0bf03f2045c088909f02220c143114117841215140508117017e07e4146814f0eb20f8a104c117074207e417f80a0822f1b4c378834f017e07e41468209022e27641e589d10a8a0bd4050434f878e0f141d742f593be1d5c4ea4209817e0f8c510837f0726110208bc6f1017e07e4146811706fe053c3d3839301421d5c0a491cf2052148a08bc2ef05a60b240fc80a1076e045a05fc1f90da60824378838706a60b2416980bf05ea277c177834f143a0ec48148363065223d442e8924869f08241c385a71a650bd605f82f50eb2028217ac2f503f202fc10483870da61bc41a989cb05de028408bc2d30de20bfc399901d0ade156c49f8a0d022e1f642a28a0885eb113c104423d85a6110205fc209070e34cc16982c903f22ac405f83b7144102fe35d83c707820a044be80bf134508260fc82f506b604440608abb076a03041c9829d089a10ec19481b70cba08f4736834f0412255211ec3c122224c3411e83b684130bbc22683c70ab615bc53a811710fe1f640f08a5f0d8213c20dbc0c107264a0481482cf1256082447e81b7220a25521adc1f906b32d0405042f58182279408882fd072607e405083b306b20d6a0fcc1f905ea02341c3801d05f703044d342f583f2030400e89a703f20074046828d06fe0eea0fcc08d051a0de42508111181e0dfc1c383e30f4e07e4202899283f30a341cf82f50d3a0f2c0fc86dd1152424c17d839c873f1afc20f83cb073e274220fc1f9073f0cdc1cec549122e0f2c4904379811a0de41c3811086f30e74146808d142a0f2c1bc8a08873b023414680a10dc6303c1bf86bb0b7e0f2c526875b14b90e1e35d8c0e86f30dfc0884371811a0e1a146c379011a0dc4146839f073a0e1e1c38110873b0a341b88a0514660e7451f439f940a28cc522874901410de61b88a05051a28cc1cf8a3a86e3129c1da836113210c0e0578986851b107c51d828d147e0c0c522830d8e7e0282181c41f147611841468a3f01421d649578a04851b107c2c3828d148a030428583031482146424d428d88c2180451b86cd061a107c51d80c11482146447180a10c1a14043a38a35145e281408988f306e20edc4d989cf06f2084c95b828d17b1118623084a781822902230c461147e25ac20f8a3b0b0e006c016851911c602842858303093629143a38a0506120dc424389cf021626cc07a827d1dc1126e05088e30d6628ec21d801b181e0a541698d3313fe273c8da866b01ea16dc66b4461883e1b64311841f1476028406087590e7e29045028a45089f1aec1c98c0f08830b241db441f8942030420f8a40887f128421d801b076a03641b1843386c202ba20fc991080b193c33743e394ba28fc1e58a9a83f31aec35f89d8817f07e405f43af852a1afc34d43ad8da246ea1cfc75d01410e763ad80a0870328543a48aa086f70e041bd8a0086df0f1c1e086490bc10bfe17f8a1114421d5c50e434d869a0dbc508438f85a20b741d7438b87161d1439f8a8887171cac54243878d66303a1bfc6bd181d0dc6867854909790d9639f875715210d560018e9086a70f1c1e282952471086600182191f0d086e1e383c30435044608880c1144903de06080f7158508ce2b08a7882f314cc1194043808605e21a8c44f23450d362c384be86971ad4401433b82d221c219cc03b24750cce3358982864709545c342fb8d622f5a178c3c50a710ba617688e085cf4b2c2ee42d988d24b52163c6c51ae505663a38158828b14c40a242bf80820f42154c4591001013e20f804e81831c140604261881e2d7a12dc0370f6903be3e680ee847314cc98142338d2213a2117c3bd230d082e21f8d0c83ef3cec2ce41e388da36d20acc66317dd051622c84a6826b059c2fa4103889e1da2060c103014204d406089a30e9a265a081c1030182112c21d92810aa903060ac8517020603dc0a280c1120226ac94081b7125d03060608103003a0564060849b0c0e482433741458206))) (q (q (ReplayFast.packedGroup 6 0x55a0b7d041168d0036006824682c31c04192415b88ce19ea0a7cd7d09ba06248b18ef8829312140ad41238a3e1844290411b88da0ffc97d8af32102188208bc29105261d92088c329064a2c62082c1bb038206f40dc8acc809f43fc92e87e3009e17dc27e840c818306246be80990a6e0302080cf8501ef000c74640f3875205ac59940c180360394028817b02ba14fc0d98be10236048c85b81f30209029e270842719c9028600d817f0a6e039489e853f14fe119c0288d410aaa457c2b98be1212e06ca04ac4651bda1c8450f409186c20972017c01b043a0884018402d881e48ba00ec6d70f5d006e053801b003a0442014c46d21f245d41f44023807607d200ec01b004600740db82fa803b00a400d801d06b100a64e98022803b008c00e80c10036269a011c0f7003700a400d84270121006e1e383c50da2006c16d8a0b0051006e014844300360dc496c401b83560254014801b00460f0c050802d069a127428c850b0a020a3410485f30c1a20fc04b81e101e600bc4b488df141a286403d9042805f1b2c3a3837b13f223d45378aa312f20a3c01740f39452280453c890113022ab41bd828f0d9e00be03d82f3022608448118660805b00b43688216805b02540508489035600a4382844b0876165c1a684270cc6184c302828d01e60e041e6802f0202032408b85510a2613ec225802d02c2110c2bf81ad04363ebc0a784df1221045e2a581f882030974080823717d23ec2017c029084e112c017891f136e08f45764101805e006c103825d046a08dc71440f38052025424480a1084e0a341a686050292144c2a5816e812b00a404a849d01221b444f08029012a1274048850b0142128416482d305aa34cc86683b7236a082430686550c2d02560148443139100a60808029012a045c07980a083570a5c37b8242822f06c408b809500520404225843b0142464c17a41178202184408b416f923a23ac0e18a10822f040404a8029014206ac21682fe81e70d3430881aa812b025408080f306ce142428b801b005a045c5c48549020d045e0508095020214540798a7b00520bf45cb86070c9e17ec63040f3812a00b42a481010a2e006c2848107219e00a401780a10a2a2e5c07986070c2a0812079c6bf052a0f1c1e282bb05720b448b840958a92040428b8029048205bc07986f70a12245c4858911119e1ac404a82e9212622a428a8929022e44d2079c0a104b20404016801b020a1424079816f0dee1b94120858700520f0c76d8515053607dc76c902b1cce1c540014259820214240b786f7048200a428a80a105360eac51089cb13d6237c35182ef06621ffc17441f783ee28844e589eb11be1a8c198831925520ba20fbc14f15ca07dc3a181bd120107de4f189fb0d62437c954831882df040400d802d02de34cc28b81050a1207dc079808919ad07de016801b020a023448b890b124a233c31680f519ad05be0b782410052040412180a1022e2e5c0fb85170a1209bc30a860701e60964327815a84b30db412c429b94c629743a18a0884b300bc00d8207046e08d4766416f852e05bc1e383c5064e0c9416e917082df112c016816102de0d5c89e416f8876006c057844b005a040406a816f2279090e36886b31029090619a82410e420ed2120c43b00360c0a11bc9dd1315085e0468384829f0254485832d138d025619b832b121900a6080842d02b60404226843b0052025430786150cb6053c36989e0829f088c1e182c905aa02246ad8c830486094c14d8c9c80530404014842d020214441bf80890786356c36986f1069e085c0a78d33078e0f1435e9071190608dc287906d045208d464e896512c6234c4be80ad05da30dc24f40298202112c22180290a0a145c86d8b930b0108de1c386551a660224641822912bd00a636986f1069e006c016810b00520e1c32a808919ae264c4c480f511ad00a6369844d08760f1c0148443046e022446542378da61bc41a78237046a193c016801b021611341e38029088641fc39082c905a634cc66b80a11f5a0ec414f83a7139508de36986f1069e085c226843b078e00a4221814f119507de2168100829f02246884101812207dc08081b1020208f4048844d087608dc12086f106e2196c2a5814e848308dc08082410a96040211bc101047a0284048860504b21acc11b8c0e84b30964050423d814202441b583b50a9608f432a8605091209662a4834c847b0dac1da80910d66028414687a7047a303c120c54903f108f61d58d32846f44e4699414f81420244368828d02220dc4359834f181e0d2c6998d4b0cce053a0fcc0f701420a3422981490e921e9c0d8c3630769040605081b102020234699823d1a96199c1d58a1c820302440fc86b30da20f1c1e2869b0e320ed40fc80910d66303c0d880a10036008c080834d0a32142c104815b0c1a025a104c28d0f4e053c3a38452820307e40d8802d0896024436886b3078e0f1434d86f702c20404146802f0036184c30282070412096415a4209805e006c103802d07863eb41fd84011ea6374c79090e3093e059c77241b184120284225801b1a6608f404481b119ea0eac488816b02d23eb493d8c9c841302445d881f983ee0242080c091020207de07b89d30221040604882950da20f1c00d83c5005a04048b8891f058e041a080c091089610ec28984b0817f) (ReplayFast.packedGroup 6 0x1ea487442fb9506035a175c0c71be90ba61668fc685230e64394412b80ca04ac1488e4508be22348798d931c2a475497a42919c6a4754148412b85d204ac0328e35069a163c731412b82560ba60328e5f00ca4b24722412b80ca38140328e5f00ca38ec1fd806505d638d4174806f008e396c1558347108e213442785b50b5e1ecc52d882713321f1c1e7812b05f63852095c4b70b1632a46528465225612e47128e630cd604ac9568e4085f710b44bd8e63044619ac63742e99b26396c2c582e885e7120c169800285d7022470282db8136120c72f82d38b2214c4511846503e60ad623282f505b5090e6ed8dd11b62053417d416f82d6275a0a6c58b23ce2ad42e3411b8b2245cc0c88d611f9902a601d811b24b101960b78065029a02a410f826a829b0bcc0548243056a11b41df83ff00c600e4863812f0f0a1e0c63b88310b0e162c1f384e1224a3a747e39245029a3cb215ad1251de109ae8928f88848709ac0638269048644946ef426ba28a3a72134d1451f11090e01c8c7e815344947ae406582de02a41fd80671ac611b41df80b90486011c2d992df105a209482087d10eda405441881d70c520ad48bb89f700ca156490e876503d6476440b880904d609a436684ad05d61bac297424387f6019c6b18f7314a6164476a8045048619947bd424387f611b41368af3108a12dc80a919713ee3c52054c635090a090c0548354848718d46a68e8882df05bc19b832d1eee0d342c78ff2823b0fec033811d218e2d6c3c1909119bd05be196824302de0bfc89280b1104239f43d189991a6e3f3a0b7c2d3069a02c4139858f07f6051c7ce8dfb02de052c133842d22d10d361fd80671ac6011c81590f90052065c4238845104e405441883cf07a239f490e85af0427084c44b90950bc90b4e8928f5d07f6019c6b182d285df0ed418c8c1a85a70fec6e18f4f1ee63dec216859102de2102121c32d069a090c1ff806701620bfc6598783202a39f482f882084870ffc0338d63048643e42c782ef07fe294c0b782d2869b44947ae82cd0b1e3dea1a5c18921c10cb600d832d066f44947e5432d8036353475b405588ce015218fc58b062d0c660a588c51f3905be1fd82c902de0b52163c30d090614c4163430d88ce0264183c531090607ca181c64717e5015602a85cf1ffe24b2163c5cf125a118c26a85471445090614f8c008037006c16341178c5e235200dc01b0482045c17942fba24a371a179c2fb224a031c6ef41178036051c1fd801b048243e4423882705aa0c0c08b82f286073a440638dce822f19ac1d583fb008e43e4423882707a216bc2da83cf109e1f1c426899914b6045c02f8303060e12e418680c71d2e332c663812a861b322c186430381420a2411184371bae37d418b8db8822f0fec02390f9108e209c1e885af0b6a0f3c42787c7108a20c4426899914b611b41df802907ce1b342528303060e0c34063811702563a5a186cdd7190e04aa183cda9018e39ca181c0ed166221448cd828884830ffc03182ef05fe051c12091251f9d0bfe82f8f888483090465942ef828e0ba601c806307fe11b463b802921f204bc42388451092090c4138831036a0d1c66f8d2b23ad006e00d846705ea16441648089076a0bbc174848304e644944108e9f194e163c5f642fb9b3a223474e42f58e363cca177c3fb01120bbc42390f90b1e0bce6fd80c71d750bbe02385910592294c2338a5b104e0f3c25b910d22420594382871b05d2120c7488e731d2e0a7c1a483ab1d750ba62c8853108ce026451181f305b705e4855401b80c60ffc03c85910592294c24282db05d214c423380991c3e133c890801b0906035a174cf8905d20bb62c78fce85d332cc0da884924660b4a16dc06307fe16441648a530ab6090c87c858f05a700e47ce8fb3045232cc785878503ae0a7c87242c7858e44941698dc3018e3a2216ac72104aa2c040c6803321f50b4e16982cd1eb90b4e2c7858b1ee90b3603183ff08da00ec87c802918ee211c422812f104e20c466f83d10b720f9a163c591059214c4529912508ce02641638183120a44f411d864703e6120c74442c7876a02641638f0d1d0a3e747aa84830b1e0ea418a81f31d8a3042163c2c71ef60eac2c782cd1d0e031c6de42cd87f6306c2168dc28593119c390818d12090b1e7bd858f1eba00ec63b812f1da90ad697b8e7c853739d40018f0e852f19ac75c42959d6e0a4e0018fca852311b41fd8f62851b039429f81f484df04bc83e411d923206fc08e4259802e459a121c03b00c60fec2368847108a21244138831036a337c1e891d7240e431c2da8de682970e940a54241a2f648ca11ec66b1f9d089e2c78f9c82570e940ba829f233e08ac552833f03a60d24113820f07121bac0954237847e45ba00dc01b0ca508d600d8bf08443006c26d421d8036180a10dc01b14e1049e00d8126834b006c0d241198036046210bc01b0b81082600d87e8840f006c47641f9803617220fbc01b0de907d600d8d4083e7006c22a4031803600c20ddc423211106e633485da836f11b44d491ed11a20c7c33184b70b0e10ba0d9c485035703540bdc06f02750036133800c82af20741fd862900ce11b41df826d236e211c422826908923e9c41886390c76156490e85ab0b6241bc38484aa801b0c54296819b21721e743d99031001a)) (q (ReplayFast.packedGroup 6 0x4412981db07be027c054812a8127001404f812b24fa3dfc00089f70f3a1ecc0c9816b243e3b5c113902a802308547474005a24a11b40028669091e211480a884d1332211c52d903108920194008807901260014334801125ea000407b4093a4fa014c334800113ee04741d287f302d6037a008c06524fa11b40028669091e211480a884d1332211c52d9031089218d424280110126046c78f8003192e39e208dc0c7000a19a4236848f108e112464b905b0e1a3a0a049c11b000a11b4334848f108e11248188a5b109a2664422901500ca004493e88270f6644ac4fb80931f5e031c93e866908ce3a4c8f884b71b55024e23680050cd2123c4229015108e046c0b384492062296c426899900ca004441383a50fe608ac11180c71042014c022809307a1046e0028001023603de07b8ec0823700142368669091e211c224903114b621344cc8845202a019400880c7000a19a4236848f108a40544fb80011ce5004693e86690c6a00042428011023636c46d780030456099c6cc411ba4fa19a4000816713ee046c08ec635090a0ba400182ea8237014c33483a50fe6037e111902501270c542d491d90ef20cfa008cda11b4a27dc0018d96800b4494032927d03c2024c00082011f6200440028ec71e5639fc08e82cc8023024c032820100c601e4000846d090a000c7778293025e4ba43c1878910620c4c8eb84e1023500160f08063077e001406f8037025e06bc974926f0f0a1e0c74d80111062392c25d81d9163900160f080010009080603c83df0151061e18c83b5171d024e03280931e8a053c0638e8124fa3c8c1d2825324fa09cc1da92e68127024c0328055111a056e1e49108812701940ad8092829f0f7c15b40938126061c03280df0402053c74d4201890a035c93e83df0002094c029809903b708fc2e8842d0032076c3de872d123e289c8ac4187812601940008e7302b70f7c0abc0c7056d024e04f8157025649f44fb879d0f66037c818815301263e820abc9f70f3a40c43d98001013e04ac93e81531dd1053e0498eb6821b19ac7bd4005800a3bba084c27d23d103de31a8001090a000c75e8c971cc900160028e708127011403383bf116a1e743cf8827002220d48f883d103ae076410085588003019467e800107f20fec1ff8065012611b423381871afa254c0c484d314a6090c09e81090695024e0c490c312a6377411f834a80034064049800114a63e5a049c0010126043407b806508da0efc15588470f66055c78b8953029e3e9c28b852902b5055e233818715a63dfa086c09301ee022400082fb1a5e3e1c4a98ef900ca177c0a785cb153e145c0ad40f780f20bfa049c00108ce089406380f701264004745409381ee0894086800108ce01940c380931efe05bc78b40f7844a031c086800105f6119c04f846d090a0efc09581871efe055c73b8629062a05ac1608a5301ed055e0008467013e043409581871efe05bc6748ce702ad08960008dce83fb121406b410d80020bec233810d1f0e40046e6410d80020bec6a68e8f00ce358c5298f948003406411280010cd246e4423844904c9000600082fb1afa062423380510132022403281871f620e94136895309ba3be42ef814f0b9607f4086851701ce154c7218221209a33ec1c78dd484db3ec4795831f14a63f12112c46d044a19a42478847089219a4132c46d077e18a47d3852909a6201a112c2fb000208942338065030e099406380931d3509967d88db7063e326a112cc970162000417d8467013e121445a879d0f6640c406b812b030e3ec40a98e3f1e55054e0c9831502d6054a049c9530126053a002c03b16b622d466f83d10f3e1ab40da8835044a47a2000c2fb1a9a0624233809900ca061c00085370182039453f81a5227a15cc2aa400188ce0bfc032818705f6062423683bf065a0d1c334862904da211c422844920623e9c418902520b614a437485ab0b621c144038555096e161c57980050002476401483e7051e1b3413243479a9a3ec473f831f14a63ac2196c8b50f3e405441a8845243a43e42708587085a134c09e851e85ff052417dc18905cf430c03242e18cd637ea163c53b03e50ade89282fe84e3120c91a41af80c600dc097832d25d101562ef927d0bae014c77c8089090a0b9c12982fb05c60b4416e82e119d6015416382b704e206bc22391cd01890bfe24280a9029b053406b42eb9b364bd4734426b8cde0ed460e414d829a09aa149cddd1dde3cac5608fc484d71214001826a829b121400182930cd2053477892f51bbd053693e8cfd02990ba677192f51ba105362368a531f423f1c0a68f2c8527121414940a9890a035c31a809901120b4c05482e90b1643e417f858b21f20bac11e849285d70ffc6ef40a9a4fa094c18c90c3076a05940298ceb1afa18d40f0884d1092213c4cc81b50f8e02a411182e90b16073c0ca8355068e2edc8cf85490cc648da174c1e1028e0ba417540a9909e1f1c93e85d104a60c6486183b502ca014c6be863503c2081400c81db03ba247c2f7861b0cc602a42c581cf032a0d4a1a3cdad068e3af21a9d27d04a635f400c891f00a633ac1a987870c822ef47a443559e3e0b346d74353a186094c16c8549176d02a642481b51bea018c05492e91dd90b4e24182d2869f094494e434d996a074a1a3c06325d10cde3358fcc865b) (q (ReplayFast.packedGroup 6 0x1d0461c426984d20ee404e81f2867f10e463942ed882a0bb2166c01705990abe3a982ae84a3120412842f588ca0bd2034c4d300d10cb61d6852685ff1b3c65142fb811a407a130c47904c10be6023903285db49445be40778e1e01da175c40b07ad069604e81a485d311a463a42e7944e446216dcbd5176e1cf45e942cd8966049a07fc0ff059a2e7c92f42cd989a312c39b8c48824f049c27a42b798b20adc62d42c79c4e05cc76542c181a607da15bc73718b90a0659d8b390e6e2cda13fc27d166a2c4413d8b2684fb0a0413f827d16190a06584828116450abe39c875118650a6e59f8b2b165d0a5e5f18b9f18be1cf461742939192412c62c8743185905665f5877d174e05643a58c40851f0a3c193828f05960e348438376851f0dd41b982fd210d09b60568b0a84d70aac3db8ad284d31c04190426580c2358a128c07307ca13fc1fb424583ae099c82242438b522372113c19902ee05ba112c7c10f7e1ecc80a8944842b02b4581420182a607ae14f81e382ea2ca20ecc58f0cd628aa01fc03f07aa07ac25b8244836f099c0cc927e8367095c32c41878b520f4a0b7c58d0fd5054e23282bb0d8a1c6c2ab414d815a2d3a089c2552511024e01c8092821b119432b88b90a9d03be232872103b622e432b40bb8b1a074a049c229115a406c3cf80ef00f9023e04988ac80ab1e5c3ca802993320c4c002c3ab050e44040e74001821a466404780290002001402a803500c60ffc08681e108da0efc3c7879311ee20c40da884723ae0f6450d807f091a0bdc1088113045a1f5484690570bca19f4313815309c5001601480011806001400083ff08da023c47b8847091e02ec2428337002102ee00083ff08da023c47b8847091a022400282ab0b1e3a7c04d82d31f8d023e0008a39005100160008791005100060008ddf0002373c014800105c226a2000c10d000a00040d9406b8a62336454f4005800a1094086402f805e17ba002c0290176053400281731dad0016047806b000a00a20a6c08f197600a2047c0bb029a023c014414d817601ac31a802908da12141fd8041000606e40b98e66817701ac236802901760fec05288f7108e03dc7e740bb80d600a4236890701763b5c40e924a817711b4014806b120e20740f1409782ee025a035c88d00d5025e0b98ee880d701ac7e5806b01123e2404b8067021a174411f802908da4194456879d11ee252c778834f02ee3e8204bcf89021a00a423683df01763a747d0809b05a605ec7e781471de205dc335803d261d01ae0148cbb090a01ac0018011052e26a4014406b811200a465d83fb005211b404b8e9100d6234204bc3fb005211b446889a90cd63aec035c09b05a6051a014c485005202c400080d4805305bc0a6800103b2000472281b70002397c08681e111020b346c98089021a17441fd81e107be013411f842d00de025c05d8319076a061c60d85190a1a187c60f8c190bc60be435186dd005222bc03591a0817710b42e8823f22de11943908251017606bc0f8819d0f7a0abc318862f17f623542f784b50a9e140430f41db88ca4ab20dbc0011c0a06dc00081d99c8a18d42428002836f0224000848505b603520d7c251201905be8cc810c82b718c4163411b823639120abcf171dae4bcc6e3412b8e5e1e1c29a81f2823b03dc7e4410d821a055c0868f4f023a32ec08e810d02560fec0db815b1f3a34cc0698e9105a63e5a0adc3fb08da434c7ce412b823a0fec450810d0792121465d8010821b0434095414d80023812086c14d021a04720a6c14d08da04741fd804116ba0b842ed414d823a0534086c10d13510536236811d07f601040dc8089000212148d788f70bb632ec423866b029a06dc39082ab02960ed421680d514060b4c7f8414d890a000c75c411d823a05340abc0011c75053608e814d111a373c1ff806304d241cc77041538aba20120a6cf89023b053411e814d025604748d788f7108e11b41768490829f16247e7414d825604748d7879712622d7401f888d029a4b246fb414d991a322422f846d0cd21dcc2c384cf149616a42e985c3235218fa08ecf5d025604749648f76823b01544468dc2823722346c940f78cca47ea054d2f3053501963a981d280ab11b41ff80350371001623686728003000400283fb00aa3e22002c00107f60154054801b000a000404f812b24fa01541fd8065030622d43ce87b320623cb40a98fa080cb430c7e54005800202a402a83fb000a006e0638e9c800b19a403380b10002027c095927d00aa0fec2368821016e1e8c4cc822b1f41000600080050152031c7484005800200140c180650c6a430c00d406581ee031c000806524fa3adc2428669029610b413540f780aa00140c1848500ca430c0a6405580ca0f7c0ab888d03f90006002818305ce01547cc806524fa01547d88005030602c400083a504e63c1c0ba8267076a2c8a049ca690f4501560498067000a0194000846d192e01543148a83103a02c48db848f1042211c0228af3089220ea049c0b103f9015664b8ee0800b001478e8065000a01540498635090a053c7488003111a3e2206fc88d1dad024e02a8005013e04ac93e816f1efd0156049809f0256014c00284670002015476f8a830bae056c1ee84b7035d02a61ef809f056e04aa049c3df013e04ac93e8053000a000404c84850126) (ReplayFast.packedGroup 6 0xd9c7488d2124490406242847108de04021d4c46f1f2d0ad6298830d09060ad21cfc17502dd0e762378ff087370bb4752439188ca11fc2988415056a2cb403a438f89e60d421c6d0c709810e2e0148e62871305940c6831903a50e1e7c48385a24a2a4a1c0c16b0326228c8bf437f8e0a1eea1bdd125068d0de6267845f084243741f9437188ca12041b84345868a48ba1b8c09b0ce90ad62c88a2305690dbe81f83ef21510db6242866505850d9e2388e90864300046f4426986421bfc13441638732058a1b2cb9d015a2c8a1aec0011d490ade23782b686b332647534353895e153a13bc5b315b209da1a3c0011f710c5e2d483d4861310c421a88ba85d716cc0ff41f5808e07d216ec0011c9d0ade2388eb280233e442c58011056e3e1a166c5b30fa50b0e02d8f9c84cb09946fe42b7833233020ffc1ff21910abe0b481771e3d016e157805b1f9d0ace01d88be855f3fcc0018ebb1fda46147f84279809a08ea0cfc4770a5a05ac0cf423b847e2dca0cfc225033d07d62d98e7b229906e63b888890016363a0d0d0a71d3104fe13c839b2291016e02d813f03ea00047ef405ba24e223409f8e61027e016c52585a91bf206847bc413fa24a22340fa81b9027e365471b822900720004728866910e616a4681413f83ea00047f081b903ea19a47f8823b1b8a46bc3cb8931027e21ca11dc4090cd211bc51c80350f2e1dcc498858708be133c439801d0b5218fc6c5870505d6153a0dcc1f50372000402d8e50837307d47f8800108de016c6f58035243606e211cc12f026907d689281f4821f04a408741f5a332223452585a91be239647b781a184522372015c02b059905662d9902481e73d9c5f38e4e81df3d9c7d4829f1df5039e964805180a23f9401480e706320ed40288faf1f2e19ac077818319f22cd40ba8f0481df3d0c0b58bb8805301447f280f300a2163c0448fc71f2e396c6c1866b008203bc7d781770ff24c3c06a80d90f2e1e54235806f005103ce02880010b1e3f1c7cb8e5b1e863f64335804102d248c498787970f2a11ac238899906263acc0398004810b00ec20092fa80a3014404280e71f5a0ed418c80f30a6e060c86180a102a63db40f58f0081eb060c29b84651e6a08ec06b8e6b0342030c0fa40f39f5a16347c983171e7d039e39082bd06ca1b440794085810a014407340f385a20b7436983b702b1039e2c68f931aea35dc72b83ab01c23cfc07980e7219203bc3ca8fad062605dc1ab89db03a63ab40c8812914fe3c040978def00de0b0a073c46511e2039c1da8bbe81e73e4c0708f3f075635dc6ba858d0e4a43243cb879510360c4c0778fad076a05dc1ab89db03a63ab40c8856b025229fc780812f1bde01bc07980f5166a30ac2a4850117d503d639c8b8d14260d22079c3b506b20abc4648c29069213ec074c0f51849039e232872103b60614944865904721b0485540e194da4284918408580a23f0203bc19925ba43ac0b74051810a00041d580770cd6162404480e101e607441b283b5018e495c426884f13321f1c0288fa90b8e3cdc0c18cf9151e2cd2028c00103a211a404c848104a2014429b818301d207cc88f90aa80a31204039800103a20eac23480990cd60acc6be818900a2134c12982350512168c1118031082a039c4ca835485671204039866b0b120acc2e38ec902ea0012159cee906ce375a0e8c70f1ad903ce1ae835881c302141d580770cd6162410383b524ae213442789990f8e03845b281cf03a206b45f081650182430c1598d37180e03c41338e7281c306540cc8e811d2e03040c18e7302ea2cd203bc08500ee19ac92b884f0f8e2114434884711ee0eac06a809b0002119423785892192393c24080e101e60ed472085c701b2389420b8537245e30740f9850109ee0d1c3c3864502b103ce232872101b2105c91784e109ee223c9768e2481c30d4c1ac8c2d0e4a1c848be82b71c4a0c240ca83b707222db203bc08501aa022404d800108ca19ac23785891c8a3ee46aa8be70902495c7ae8847109e23dc3e3894b14da3bc4796853702fe01dc26681f2810b03847c48e3b010a11bc2c480891a6a03ca1b3cac11e45081e0c682551e6a035a079c3651efe0c641b38253011234d41b283b5013211940008f8f090203cc1288415018e17b42f5922f09d6140427b81f9042e188c38d8da30d8d03ce18c8f7f015a03cc5998f1d02ea081c77043679afa031c7708dcf025e05d455e4365813211940898721031a09542238239042e1962042c46f0b123a440cc8cc11b9e01245808f7f076a0c641b282531e9e021477080c1031206b478e816b16050216023819902ea0a7c042816e86cb01245808f7f03323cd467581651e3a05bc296822486bb119421e40858f821efc18980850f96405442590e70556002c00480fd079647821acc3b5063230b2070c35b0136027c237858901123e2469a80011f1e01cc24080e11efe0c640bb87f90f2a23dc189884702de074c91281950252373c78e80e9171a085c12b90a881c30104237808906b23c74969852d01c206544898dcf01b64694770435b813e03521accd3501df076c26884c5215603ba1abc22702ee33421aac61d0c4617ac37081f90d361c5419f435398ba203c616434b8fb628e21a3cc350796309a149c8c905260d1c3ad874918cd0d1e14988c9187a))))) (q (q (q (ReplayFast.packedGroup 6 0xb720bfd015206e45ac902414f868e052e4468010816f02b41f04011802202dc1c28dde8293099c0dc9024822f1c146a140b7816e2a4a084c149174102de0a79125029605fc030814b022e0adc8928011070e04243348821016e1e743d18449133249f41438fa11f4a0cbc82d414f829644940c08061029d06060a5912502ff004474e414ba24a00440008fb90022449408b8415245e3f1c2708011242604241c386690b16495c4238845089221a444784671e5a14dc0c1837f20b5045e08b814b05da045a0a7c011070e04243348e9d029e3d7208bc1170002393c008837a829f11c46764117813e00d405181170f2e24c408480110dda0e1a0a5d253022f0044000814b1f7104260008117021237a208bc0110002042408b8fb7224a053c08b8011000204248cc8fb6829f045c0088387000204247268f6504523edc1218a4a822f0044000810925923ee208ac53d03e504260848df71526045408481168293442c5db41178022377a084c109224e2a4a084c1fd00223f2c0a5814900220e1c86181091f8e49f40c18116829700440a588211d3a391403090692409052e0a580111c8a00d405188f7108e04249098fc7029e1242084c0b1002204220a5c011047a0e1a0a4c011070e05240a5817f1eb63a6c133822900c20cdc142417f80223d740088387045200e441084691d3a11c4030920503ae0a0c939879d0cc61f2c81881e903ca3f5c12385a90c4a0cac32d82551f41052e7ae8e9d1c8a09148d74149802202245498fcb00220e1c8978415245e13ac46685eb08d21204387809b042e07e438d84d106462d547e381179f420c7c7964109a25e3a72008c011029102862c5858f1d69008e242866b00b500460088023064102161da81e28047121401180d68107060c86180a0804700440418023090232342348099011202146dc80bf0302005c29b81db231607cc18e8116810b004404180231c2636a42408c8d013202240c6814b2236198c5558df4804712042428011191a020c2348099011202140088dd7004636e418f83711be9021629b80f503e6191c317863111aa2d52041c0111b26008c86488f7108e020c6fa82e124ad020e0448390802310040088001010604240428e1324fa0b5477d8f67105e04bc11483ec810b04240418011090a035c00084851f52022404282b5104502160bf800100761004042848f0b52211c4268999233e088c1148f6700a6430c129801919d6062414e8f371df60c5469f417f800208d2084c08302120b72041c1fd00221004044808306e22a4c709927d05aa20bc820878d1092052c331848f08de0c3c92a8f728297063412a87210cb20a34228408388022a4c0bf808300a6430c1298ceb03120dc412681470296124c097884f0f8e0e22126cee91f5e4b94791414b9e0a09ac764408382fe2a4c240870f002210042428371010609447aa824d0452052c5184251828e124c426884f13321f1c1288f7b1daa0e9c0ba812f021d0946249884d133208a48cf40838136119401d8401011203fc0c48303076a051c0f988d90926058425b884710921f2c0da80831eaa3dec78a83a71ba905fe549870f0022100404486630cd605fc02990c304a633ac2e8923705d242a438a85491f660e3c128417f802219ac7d980110cd605fc1b8839c82ff09940088a930cd600ec2008f7b1e1608a40eb829f172207942d487c90fa220b44268cdf244a12dc2c3919702fd0a3603984810e1e026c10b84af068909960088a930cd6120438784650802022407f8303061a3ecc128cff104d63d22087cd310395020e1148cb3021e020a084c109002228e447b8847080200045658fe0846b19ac7f04109802208d401d840114721e3c3c988f7202a06d4423810915963aea11ac011080228e447b884706e2219c33582ab1fe105fe044870f06e2120404d83bd0cc619ac7f8839d1e92233416285eb0c4a41fa084d1f502120a62090c5b31a2503fe29b817f0519008e6e78011870e00ec20083c9090a03fc0018121020200441b6808515e6123c35685b3108a212480a81b504a2099411a80610ede0acc0118ef7236e083c17b822d0faa1f5c0fd88530cf20e3211ac3c902021004242801106da123c4238449010a16cc7ce8003046909461c383c901fe0484080848500220db433b42359d0a49f464c8f7e82430ebc1c380ff1f3a12140018367066619dc71d401180223e5207fc0ff03f904461fb85fb07e103fe0008f8f070e100401d8485075a0ea41e48f9d00a2198c57984b7076202142d48323076a3dfc04c846509020b5c19280ff2186130c11a81f30a6e0484128871b0c9e0aec0884251a18601cc04c85530d0209442d180ab006103fe1928465075a12141d88099090204ac1c383c91f3a014416b870f080200ec1d4866315e612dc04285a906460ed4247884f0f8e21141de8d330306233420a84eb015a17e42f581f90e3603fc32f85870c4a0ecc1a18f1c87673b740978388864b12141c383c9075a3e7402882d709c211941d8809909021c3c200803b0752198c57984b7010a16a41918d3303121f0c181823503e60c9429483b30dde065478e43b3876a3dfc78c83191ba909961328e3887630eb47cb8e3b07520e1c7ce858925a50eb61d783ac860706241818d7c875f00041768f8e875b00041c384011c763e3c7ce858f06e2) (ReplayFast.packedGroup 6 0x10ac8d9411588f60452102c1770e1a27c2100caf709422bf20fec53d153232ba0ecc5b30fbe453202dc98d00b505c623d81d882ab05c40aa41eba4ea07aa041ce13010500ae012802a83e3193417d41eb88ce09820f4c46705761afc3628b5483cb06640c98f1881430ca40c9816b014226841b241dd8b2624120ecc5930552086c4824001800238b20e8c001149d06ce0008fe8835f00047d641a18002395a0cfc0011b2106760008d7683030004201417f80023e0a0bdc0011f2505be0008fbe82b300047de415780023f0a0a7c0011e01052e0008e10828f0004781413980023b6a08ec0011f8104460008fe4821300046f740f780023fb2079c0011d8503be0008f3e812f0004788408980023f4a043c0011ed501560008f6e809300047684029800238ba011c0011ed9006e0008c9e80233ab4000c01b011212140088023013e0004024809b03a210b4077848107ca48bc2f584eb042e07e438d86e109a21b1c01481ab1ec20ac42fe81b28053006c044804901de120400081d1002210b41f285eb013648bc27581f909a21c6c10b86e10d8e00a4331907f06aa0dbc6a890b080530154237801b011201240778481004600040e88011085a0f942f5809b245e13ac0fc84d10e36085c1698029028e01045f3930f02ca05cc04b90b1035e3b5202ac04901de120400d809b01120b4c01480870046051c020801100de3c147f880a302e619ac02a40ef8036012404d808905a600a404380230002051c020809f00223f843cd866b01e64c3c0bd81731df500a6242801b010e008c00080490136027c044814b00223ee420c83e505a63f1c7e7823d0052495c2fe88471ec223dc4a58ef080930564011c4850022021c00d84650112008c04d800103a210b41698049018e12041f2922f1902396c2f584e109d6162c0fc871b0dc21344731812b0cd6039c248884510d2223c712853703b607cc1da864317790126011800117920042011c011010e008c00d8e0500922c040008e97074a0e6c15b8eb3028e3aec1da866b0922213c3e385c71d02060c29b80832186054c73981eb1d11021e00d8089090a0044043842d01ee010400080ef01360b4c7c783a907ca051c7ce80e70cc617f49878f6102e63b8207bc01101de031c71d40ef80463a42043c14b1f11008e24280b106b60044011804d0162006c04480f70ba208fc216827322de047404c90c304a607c439682050f7a00645c681dd027246f40439237033a4c1416c863101de187c2f791370222051c2818108823b1214080c0b101a903de0088023009a006c2e8823f1c763e7404c84692186094c2c7872d003200045c68f8f027246f46f98087246e4c14095811123a2140c14b40ef8dc2144c28382e681530eac0474023816212141ad802281434bf45a640238046028405484850296006c3318051002203bc0248b01028e0ed418c8fb31ef63fc40cc819f1e92020c29b818304023c2a077c01b00460284242814b0cc60e2a054c4850296006c0118663014201447ce40a1804600040089137046a3e3a011c0b1090a0d6c0118471014202a40a38491109a21144cc9015198a004400d80491602488c7d740a988e2396c0cc92571d562112050c02308e2006c0088f971c76162c0cc8049160212447bf884f0f8e3e740b7816b02ea3c740418ee08047000423880110046027c89b80f30b1e3f82011c001003600440f291370b220bd472782c914a63ea407782bb074a3f841da858f1809006e01184850036052c14a4023815211c400d8011014244dc011822b0922211480a8cc51fdd02a6238801b014200041338fdf03b202867cc801b803602a40208011090a000c0bf80f7047e0d7489b8f61056e343c05089151cdd02860b980a1261d03de24280a90006006c0bf8e890b663aec8d788f7108e1e5c4988665235a03da054c01b013e052c0088485020202a40d5814f226e055c77840a98022006c08086690296053c89b921302ae02a447b884724ae04720abc14b242600f43b9858b1f8d02a600d817f0296004424291af23be02a4767410182fe006c0a5801100f212140c09137082e068410c922f1f0a040492b84e10b16211c42288f710d2252c44781568343052c74541818002052c7c0417f803602c40acc09f0acd006e0bf801b03020db400881e9009249f40ac81a10476031c0948eb31d2e162c92b83a5063e213c74087c70182074c0ba8e72834305640f4801b24fa05fc0c0836d090a068400180011d423a5492b884708920d620bfc159003606040f4918524fa05fc7d741b988ce06e20acc01b03020db40f4927d1efe3e5c92b8847089206041b68c991f39006e0fe818106da07a4242801b00063acc92b884708920564744401b8296006c00841fd83fa11c4058818106da066492b8847108a112480a91f7048a22f40ac8f4e848b052c41041b98a6e06e20fec18106da07f4238822b0922211c2248159214e3d32115c4850b1e0b0a0fec14b1f8d07a62428987029639120d0c14b00023ed4008858b0002052c06381a083c714c42c88a2317c905fe334817e830300440c09137090a078c00181e5000219a40f4927d1f523a940bfc267045605fc3f641e9890a078c001801103ca44dc33481e300023d9c4ae8ea483cb004400091371f1d078e008814b000244dc7dc41b9830615520c0c011226e)) (q (ReplayFast.packedGroup 6 0x3761fe821281ab008c06a80071c6903567bb83db0b2e3dcc7ae80cd1b8603542088f6681ab4b743cf8835036a02e419c91dd1daa04a405340d18a3e088c25b81870c3902e602283fd04dd00fe129803e816715ec148407780ee3e72049ce130c523e62045c3510afe01c629d86f903e501661df84750125013e342816e807f109c06e403d884e19b42e8833f2365009e33192d8800f001c04f80258162033a005c0151de1001e0038041007a002c45b80271dc1002e012803d0016001c0138efb226e3c14785894f06ae3b244458ee8804b009401ec09f016203540058007007a4334336803f2182013c3c79015229606647cb404fa1161fe201fd0c90f1e405401f8fd8807b2c4c0054025804e053a005c03d000e0104012804f00163f6482892f31e85002e003803d00160094864878f202a01647c78f670276017c0388f3703260d02038c03d004a002c00380591ece04ec02f8f8f013e01c4864878f202a1d840454059813e001c01e800b00e243243c79015008241448a5819100b23ddc0458f4480b311d404f803d001601c402c86731e9d016600390c90f1e40548a581910082414423a803d00b2022e09e859508f605f40fe40718356008a027d0c90f1e40543f2803fa2da099c7c74025800e00f404f8f61004a261a005c03d000e002c2d98f99036643047ee8f61004b49742fe8d6a801700f409e804b000e00fc864808b20161e5c3c78793096e002c19d89310fa2410472481e7057e0a741fc810b004a03940778f45022e3d0a01fc223007a04f402580072192022c3cb8793096e1f4482082bf07f20964083816503ae00fa01ec0270079001e10a804f20ce013c00380271f8e3e2477891371f724bcc04e82af20c9013e003804f1f8e3e247e5913715ea3ee2027c027258600f61878ee10ce63c1a003c0b106b6001c027855b00e24b0c7c38027033211dc01e852d02d2089404e8f7f044e3e72003c55b000e01c40598027111a3bc2059c19908ee4b0c7e5809d1f4205dc9798f2d0a5a08945368fce813b165c059407188ee001c339804f25863e22027c02701bd00f678b8c131dad001e01e804f00e202747e3811d08ee304c2cb8f2d242a066c3ce87b32062001c0aa8fcb1f4202ce3908068813b00f4030809d1c92044204ec03d009e01c4609809d1e863e5c01a82670146411419d878e813b00f40cc834a80e301840138f051c923bc202cc6731e39013e01e9145009e009c0a78f05242a22443ce8cf11da9013e01380b1009e01640a78f0508ae165c26785370aa24b740c2879d09163ba202cc4d700b204da027c0ef25863b2201ec109004e36a49618ddf1bea253c6098db8804f027c05880cf03aa05cc038802724820272013c1d501a202cc0278173007a009c7e38f891f9e359c13f402783aa034422c80b308f205cc92e807912961e5418980b91f2e009c7ce8d6b0b2e06644a7812b0b1a0d5c2fc8f1d039e3dfc0c28b208173252c3cb8931017202cc1ef80d11ad6198c33681151b023fc47f788a1253216cc5a98cb7030212ec25c87070c4e20da08ac94b0f2a0c4c3cb893101a211640b980b3129e09fc7a48ff3022a08d20ead137016504563128cb6813b3dcc7a7827f1ef501c606880b3022a027413c8129047e49742f58891009a43fc038913709fa140c6b585f101a21164059847903aa093411a919503ee18ca0eac173007a252c3cb87930f2a1db43d583131a2e00c40ea91411f3a3e5c2c690ee813b02cc04e802720b244dc751824504ce24da08ac4130431040e22c854e81c706142cb80e2802b164c23d85311446106c00a40b38166040c04f80b102fe3e22081c0b31f1e02cc03387111f2e02cc4a5878f202a00f406890512296064423d85310b2649dc058809f112a0fe422c80cf1fea198c013845903e6189478e82171f323e741cc82050436057a059c26712961e3c80a8797133239f40598fdd110a3f82059c94b0f1e405473e916d1fb235b43cb876d01a200f422d83091c063cdc04e81150c4a092c1248311001602cc0c882f502050346068811d12961e3c80a826b021205ec8608089226e0444133916c856345f428681da84d702c404f8ab881a3027c058888d01a1037622d91b30cda174481e4015a5d6023422c847b099e0374890801503ee0de208bc45908f64bac298912103e6198c08b4215911a04720bfc88d019d04de754813716f505be34384d9065905661da83190429055e0bf816f04d605640cc817f158e055a155c4d302890a66296800f8c52099c00787e70f3a231a14ac58d07562d8a146c59708b22672109c5d9227d065e1fe8475007604bc89f8c950f0a1e0c0cb8827202a20c41e883cf1cfa477444985ab04250a1e097819925ba43ac50b42858852132a10ac215169d0a0e0cc858d0ad909fe0cc8cda84f7373c0fa8dc282c33b140b081f284d7199c161426583ae45dc962914084c3027429b81f2847b08f43984247820a2b141238b0284a309fc2508b33164a09ec587423b9ef608ec6fd424d9e8a3f2c4a78fee848f04a40e481c2848b064c0cc8f42847b05cc0b38e24843f087c044423b80c208a480d81ec83872b545b181c3160908d604e905c8457199c7fd421b830a3dfa032c0650c790866336823f082209e428c876a834b03040c4846724fa14c48c880e5034a44f42b981b8842f) (q (ReplayFast.packedGroup 6 0x44463885971f8e0ef40428fd908ea065c782818901a6134c3318bfc810b00340888faf016204dc7a18245035a035203bc00f001a00f493e81111ee631c401c82291f8e16cc1324075811607ca02dc5a10c3d003e0038e3b001a05ec7cb8c710b2e294c298847b019a3e247708dcf05da03747c7400d80ea02dc02d808525ba1e7481892c3007a003400782ad1eb9003e03b8075016e2e042948199010a11dc007803c801b01dc03a80b7170214a460981992586021423b803d24fa0034007c3bd001d00360428f2d001a3e82042c08500ea05ec9618f8900ea05ec0cc805b0efe1e945c085290162156c60981ad08ee0ef44218f1d012603547bf405b8172016c0bd40b98172016c0668dce8173021402dc075000e016c96180b9111a067a05cc4d7258602c47e880d680b7016c05c8075182611dc01e80070332046c71283bd053102e6080805b816202e406b855b007a18d40ab819900ea4bcc0818075039a016a081c0b10ab606b40d780ef01ab05ac0ac40b98ab602c405c81ad033201d40c48d7d0b2e134c0668553066a0a546fd40b9982601d608180b700ee03547ce858d019a02dc03b80751b9e018409780b921da3e3c0b381371e3903560838103016e01dc03a803d02260c6406a82870cce03346e181211bad044e0838103016e01dc03a803d031a03340898597232e12dc13d812f050e08ea089c077016e033408180750ab602c40d681150b2e044a08ac03d1ef637ec7a485b30452096a089c199050e16346dc81671609041e03b927d076a02dc03a855b0162066418c81071f3a3dfc2cb858d02ea2d8c9438b32820f066403b927d007a08ac06ac0b700ee01d47d9817501aa03346fd4103816e01dc06680b700ee01d46388f891bbe0a1c7e740d5833204bc3cc92dc816f01dc05b80d524fa016e01e84770ab618d4011817b0b66016c0a440d5807a11dc2ad8635035e05ec02d83a5036d034625b870503b102de03b80b5a24a047203bc03d000e38ec133916d0f4626644428e6280eb3b8403a83ab1e1501d605a814f00ee338c6388ed51de201d47704077829e01dc7708597016a03442ad80b1033202dc152827304ce0d9457081c517d901de7708077016903460038e1501a23b8403bd27d00ee3b52068cee9000e3854770814f007a02c40cc827304ce0d945ef8331019a35946d440b7830606b40a640b5800e385203bc0071c2a053c6388ef100eb01d40668da880eb00f40a7822925ba454c3d18efb133249c46b5403f82ea0a7c59480ad174900f601e81e1007e041c24b807500ee111c089845d01aa02dc2228b81242231c41da8319092a11ec23c80cd016a3f1c7ec8faf1bea3c141fe8240816b00fc03b8107088a2e046388479019a02d47858dfb1f9e02e47f040b5833200fc083849700ea01dc223811308ba035405b83b5063202d423d90db01621634081813a816b00fc083849700ea01dc22381131efe11e40668dc908ba035405b847b088a11ac5c08f9d06320ed486d8293027e060c08a8191016a1e8418980d1073e3b82068c03f00ee041c24b8075088e044c22283b501aa3e7423d845d016e436c1498319027e060c08a846b08f203346e48191016a31c424a8f851b9603447c5413f807e041c23d807708ba01d406a8497016e436c2238113076a0c647ce80b1035a079409dcb6716c61d145b241158aa2144c0828247159e07140e140b7888a02dc2aa4107807e109c06a803f236601d206ac597007d01d603b803f019a37dc06a8077007e103c09b80751fde00fc03b80d5026e041c2968f44820f018401e803f01aa3e6411492dd0f3e06d40f681290f4221bc23b840f025e3c1c6728ff309c20a0a06ac0d500ee00fc0668df681ab3f747cc803f007a08a423a803900ee31c47e5902d07fa1e0c905915703323fba03bc00700ee397a050c2e305a205040a8409d8cda4b62042c0071c7501de003803f1c7601dc72083a5007a07848668e5b033202c4139825704ce2d343d88b9c80ef00fc01e8007016205fc04e888b1c8a385471280471626393c0eb84c6807f001c0d0803d036601dc0f080b1040e06bc01f808303d205ec0a783a5053e021201fc0b1040e00fc0d74077831a06bc0c1803f807e03ba01ec03d01aa06cc080805304a633ac077805304a649f40d78ceb007f02c4139817b074a099c050403d81aa00f403b8597007d03960bc82f080ef041c072803d022a37347c6927d05da04dc7d88f951e3605ac03b4115827604547d8413ba4fa00f208ac1151e8a00f40728fdd026f07ac23c840f07dd0456133803d016209cc0a180b1074a0282083c0cd0079039601e80cd1bee03944488fcb007a0ff45298c850f0644fc78340e59fde22447e5803b07fa109c23a803d24fa165c1da819905de0c645b0901117b62cba069c18920a503463cf883500ce11d41fe83e923ba178c270803b0f3a1e7c41381b52196020409480d0807b001c72f8597007a001c73180e51b2610a4655859708b61c8406983b5020e11ec29881f11fed041e0038e3b075602c472d858d03320a54081c13f04ce2fb2072c5971686001c0588e451c76109c866866d082200f486d8e4f1cc609cc13383fd17ee2fd43a28bf881bf235408140d5800e035401180df219a38ca06fc0d5004611ec8668595019a294c29880151b823b4c7ad82ed1eca) (ReplayFast.packedGroup 6 0xb7c5b8802584520b4c0124033807a04bc0a740258092025c11c8086803f020c00b83290306430c29b815320be03d400f80250c9e014418c83b5028e00fc02a40258012005c19480f5003e020c0c190c30a6e054c063905f023a2d5c01981b8803f002400f85370306120c0d182710156057c1ca80248067143419485090a1613dc18c83b5245e00cc1cc920d0de500ce019806f1802302c6068c090e6e3402037c33d15de03c40a7403385360a046804017a0be0304318868f0d0a1a4c348868d001211a404c85350e2a07e4186847d035e09540638ba3031a403400b803300de155c25b85a9001211f408e8e13090204240a780c307fa0222061c11d07a620948098111225603ba060c00908d2026406081af04aa384c5d1927d031a1c8400b80c3088a111c982806f051d030e06081af04aa2e8c0098017001211a4390818d24fa0af470980c304c22d5c8c5831b0c5e06bc39080dd06ee1b1406982b881bb0edc069c2d111a9030e0d7872101861a04069837506e61b1417e82b881a74a7c19383970189030e0d78721051d03060648008817717e408f406f83e6030c0ae400980de030405c80370116034c05880bb21860164114829f001102ee069806f0162022c1d280c1017204bc05d808f026a060c05440d3818202e4037818d01a6023c39080110b2e222c2a980a9096e0a9a069c0110b2e0b22060c0cd002102ee866801080df01bc00890cd011d01be2ad8011012635f470980c10312094c06680b1011606b4054805901720e940b5819504522c0c5c58afe80872b9c60d81bf16c100a604c809b01290026004928c804f0ed4564401b821200440638109002201bc021803d035e00a400d8483034614f413880270176047400180d31abe16148be853d0a1209640b140d38a7a068c241806f2542161205dc48300de236c2c292a11abd009e28684fd2489006e084801101f20684014801b0212010c25b803d035e02ec08e802702f6028c8f687970f2a0fe44cc831302224bcc0c282b1029e03dc0b980510756336c33182890322088c12c8e6a81772234084402980360424446811d004e00a40d081090086134c0a781111fc603ba014c1090022223408e800308ca010c04d84830b22035c298815b0c5e288c43088d48037042400880f9021206ec08e801b008612dc01e81af039a02ec01480d312ae0f541fc85a9046d034e084803d035e073405d80290086134426281bb023a004410484b7062e2fea05dc01100de0ac45c6401b821200441048043007a06bc00d80bb098a13442e88bfa81770404084403d8212034c008804301e600f40d08023008600440bd83a501ba05dc26884c507f2422408e87f90f2a0c4c232820900de067485580d702222e3409480bb01ed037602180dd007a010c25b81a102ee255a080c01101f3010c079c00301bb133c08e40d781360c1a069c0d309a6010c08440d5a28a0472069c10910c2004406380d302ee05d40a540d38022223408e80030086134426280d3033a42aa069c04301a6152c1948011111a0474001846503c212dc12b865f0b520f540d040d38652078412b832903c2010c4938b15053e04e41d28a60801304bc3e787d10f5a1e2c07c800903d9034656d87c515b902fe0568ba8800f001c66540b9800e367205bc0071d4902c60038e968153001c7404095800e3812049c0071ce5023e0038eb28117001c7484085800e3aea03bc0071d39019e0038eb680c3001c6cb4059800e3a22023c0071991010e0bd80470022223408e80030136010c10482d2808f011c008888d023a43243ca831301ee0eac021806f022201642c681af02ee0d32021c88d0022026c021886105e60472021c047008601664468011023a044407b800301c2076c0774043808e00f44468011035e0c641da8257176a047400190c90f1e404c0888ad3004603bc0eb8095029e10b402183cb1765011e0d0803d818e0042014c17302d203ca008c0070021009e02080470051009623480bf04d1003e0038eb8801b111c222810c80172d140c283b5063230ca003c00700160092003c00b000e0684005800d226e10a423d84cb0cc6003c0038e4f1cc611d4013400d801a001c0058e5a804f019c054400b80ee003c01e80270016016404281af021249f489b821f0045016603b805905da022a02cc00f00c201dc01e800b004e294c8a980591daa49f4774408b80ee14c404c846708f607cc312800b004e00f47d4818d24fa32e40ee80d11ecd018603b85310132119c23d81f30c4a03340058027007a375c0c6927d197207740688dc280b3002c00681970079002e013807714a6003c05a8c71019a002c7d08ddf05da49f40308fb900b23d72013c07714a6119c04c800f007a18d41948027016a31c4066800b1bbe49bc796818302e1009e01e802700ee021408491370112019c23a808b03060e04077408b807a009c03b8085021244dc044806708ea294c0a7800f02ea0e9419485310b22119c05889050aa21c1425b808b004608fc139808f076a09f2045c7b92299021603b8a53007a053c00682ed032e0222013c077007a294c01382ed001e0ca423380990c6a0e9421383b502e2060c0568bb307fa3bec9378f36804f01dc23d800f074a009c03b80cd05da37a40338475011e003a03bc00d00ee04440668df480ef00f4006807708ce)))) (q (q (ReplayFast.packedGroup 6 0xe43f787f10f963412020cf9d002a001c0078041083a254c6998c71007e174c2e1889121b200142d4845708fa3d3c71d8d351f2e3b848d78a9f0b1a05cc09787970f2a07cc49883130c4a019431c4041807e173c7cc4037807a01041d0803680832dd45bc874d16ed00fe20d84cf16fd00f614b803d0e9a1d043ad8c42807b00f43a4875518d500f661f873b188100de01b81df178601ec56f4037978201ec037402f800e003c23e85930a6201d2015c00f000e11f40fb85430e46020c0244029a25e001a010c00f000e0b4c073401f800e032c00240118192001a007c09b000d00361148d28800f003400f86350022109c00384d30b2e1164025813d01f63394370800f004208fc3098d6b20a600ac0c590b30215008609e804b12f640844df8b730042062c09380278a6600f2007c635000e134c008845908f60aac890872305820212006c011084e001c269859708b2005c006847b219a007c1559121001e04f4160804f0e45003604780070022304c00692c30116021403b80e10151003601480108013091c08281c3038a071c5674007800e223400f40078126007c004801100ee009c00380cd0129001e04780670116001c3338084800f331c003808b02e61fe4033879506261e5c4cc8079008a02142c683ab19b622140e98289041e04c40fd87d5199a08c2004c07701160044004809502e6165c01387f90f2e1e5440d8313005e0a34006808f010a1c14390858d075602c41da81d316660d242a580e8805f19b400840278022005403b8011004e00a604a80cd003d009e0138005002211ec142866308b244dc21485930a624334049808b010a019c0b9894b07561e5c49889990512088c12f81f300ea045c31284fb09fa24f465b82590b52016430f804d0b4200ba013c079003f004400f809508ba00240148005007e024c045803700b249f4058812f02ea0e94020822300a2009c139881304a202140b8858d011d0146002801f012a00fc049808b006e016493e80b102ea0024033818300a202a2020c005003e025401f8093011600dc02c927d016205d400480670c52014c0c180410151014e002801f012a00fc049808b006e016493e80b100220e940ba812f00a6117401480af004e204c02a81ef1619009e93e802680ab204c08c9249161900de045800900ce004463880770b2e00dc11485b300aa02c40c681f507ea1f4a02ac00900ce004463880770b66022c114829f09da0be43e483fd202602dc1768137011e44ac054403f803e02540028d7d011600fc058824f00b200e41148d7d049e0164008800900ce31c42cb806900ee1c14166403f803e0254008808b1afa062400283a5007e02dc09b859714a6134c054808f035a154c0b58195066a2c0a01fc00900ce00fc03b808b22a601640d280a902d601463148041862a295c042403f98e2004200fc09f019d001605c801f1bee014408480411b524b0c01f80a3000a042423e845900a236a46e792c31bbe010401f80971b86015c0438db900aa37d43ca831314da37ea04bc2770081014602881090b2e116423e809b000a007c04b853704c246542a8808303ee06143914097808243f46dc4087903e03fa005c53701c6243a002c087017200142698da8800b014402084cf007e028c3c79013000a44ac6dc400580aa37d422c847d04c218940208173099e00fc6e780a30f2a0c4c3c7809b000a0efc02a8473100a165c6fd812b0b1a336c2b4800a800b37a4043800500a301546fa4005808212dc00283f9080e0142002c0b900e601046e7801f1bee3224646847908b20f9491784af099e377c86487970f2a266418985eb1bf6163433380e1000a36e40b2826109ee082a020c0411b25021e00f80110006021a046c66718dd021e2678dde80ab010402a8d9281071a148a14061834e13ba02ac01b084e0104067801b08b2006c04186630136015429880d700c218943cb89310c761c140468383010d023604d80830cc6373c03087971332088c14483ab1bf5021e04d801b0b2611ec041853100ea015406b86250cc601843cb89310c761c14491808d120a133c27d84b70f26377c65b803f0c721a9c2d487ab144601046d480870c3e168489788d50bde01c4106837d1b72063c8748329026221fc11982a3173646045cc408782ca12dc00d8593008200fc6d480fd2526036c6dc81a3030a0df41cc830a80c3006c00f91df014a36e40b2806102e1020e7fb801a80c3006c4a590c9014a377c0b28bd10b26018492280b306f901be5758acd04022bec1da83630e6e2be202acdf7003f007c0844051a3da377a00fc66d084e165c00f4049813611f40f940478b2e037a020c0b90192042201fc041006a377a01ec68906a500ce0ba81771c2d00965e08c1b06c20d7c2aa401f88b6319400480ce802f023496d8046800305ec00f80ef002e00f403c83a5003e0ca40b58315000200cc5c59099004608a413680248067005c18a83a5006602fc6ea40338002005c01e8079074a007c194800908d202640b082a10772120c5578023022208a40ca8b4a804b2dbc84c8b7080032c7c0a7801f01de005c0048001018e00f41298469003e0ca404c831502f60e9409782390222120c0ad816101a2204c5d4400182f6005c19483b5002e00f41d280990012007c0198861000200fc0568ac905be0094586403f95ba) (ReplayFast.packedGroup 6 0xa4020801f0026001422c802f009201d42138663001201c42a7855509fa13ec0b2800b0106003c09280650726011c02f85a10b3e187c11183ab00860a243f787f111ee06d47948e4500760ff400a807c8017004c2c880750a621164004855502ca000c017854f09f613f4331801b084e49dc01e805125020edc1828036801316440098075003a109c2988459009200bc0468017000a007c036806100360004005808901260aa403180810b4a167c27e84fb0c3e03ac0049277009e0144018820300b900265c982750011007602980868017007400980010056000c026801308b2016484182cb172606c400d802900820eac298859100c20dac0058bb7169e01cc96b401d800606c400d802900820eac00980750a621164024808d002e001400f859100da018493b804f003a0dac1b4800b22e22efc5db80eb0b4a167c3a08031177601743098018803b004c000802a8007000c04b80138036004600080790025000e0008003084e004200ac12f1c1d004600080030b2e00540b2801109a6154c382801d08b201dc331801b00762fa404c4011803a000400184590b2e01dc3318011002a012c00d803b00663ecc01382c704c2290c3128705140e398a013c01502d2059c02a401d8002000c0088015000239840b981691e1201bc7a34015802a00047f94015807201ac7318015007201bc7ce84d30002000c2cb8459002e012c3fc87970f1e1e4c3ca8931133206d4189802700ea109c331801d012a022c7f8807b031644b463682eb03fe16a44528f7a80f7000400180750cc6006c18c8fb3051201ec19c84f91e7101ee1da83190002000c21380751062006c2cb812900f6048c1778c2309c2158c8eb8fe0804f005401c84d30002000c013818b00fe0204299859700ea109c05d402780721fe43cb8931002a134c00080030b2e116403a84270bf2025428e8027023d005601c806b1f3a134c00080030b2e116400b8067081e001c6b580150cc60c6473187f90f2e1e544cc83132266023a01ccf9d0002000c02584590072098431285370036165c01d80750022198c04c87f90f2e1e544f8893113320c4c3828cb70c72465433f8a430b520ff418c83b505120974111807b15ba023c95c80191ed102660008099000500e60008003007202660088e6280ab000403c8e1680733c2c7a4801b0ff21e4c3d5879712620004001803b21fa4b4425b80391fe100860b48d6714d9007e00080788037007c00d4001804219b40004023859e182c8c180548043008c07b88610041014e29e80530096126404183990ece019203cc011000602d2021c07900862b440e08af080f304a402181c9037a2da2039c0790281017603c805c802b0054039402b8a9a00aa04bc0051f9d011e00b8046812701340f1408d88b2025a044c459012500be22c802e80c30134030400b8556002a040caed001501fe0a2800a80eb012c96c40718706002a007c04d001d01be609800a80db0134511406b8022002a031c5a10415015e01e8f9c80833e3c0bd8011008200fc01d83fd00c6015c3c2883300fe02040948133025a38ec0bd8597007e0ff477084d300c605ec22c83bd00da01242a8854f0c4a05940c5870512ae08bc3fc90af1efe1ab43cb878f103601ac87b83eb113a1b3410888870fba202c11683a3245101b62988ee1007e018c1fe817b1f2e11cc05383e680d71ab4031847307b20f9c40285990a560bfa02bc8f7007e43240bd80111c7501067c78041007e3c9c71d4041802205ea01fcf89000a05ea01cc4270129008e025809c802b062c2f58be48017002c0448015023a000c000c00100350056891915101b1004e03c80d8800301e400080d88017004c8a8800a80270474001800100170684005817b01aa006c83680228017451408e90c902f6451408e800300da006c1fe8057006a027c1ef80ed0f2e1e3c3c9881b106206d4820882b06723e8c15f8223025212dc2d486ad069e0a2c7549221035e01bc0e8829d074a208c1a4816d23ae0f64375859905fd001686c80050082004c114800b048600fa005c00b18e2005472d400b8082436400280130452012c9618c71007e16a401c8e170016096c713403980824364002801318e200fc2e785a9009601ac005803880d74b0c6388e1480730eac114812f0472388c01c808c80274b0c0208c7111224364002804b002601ac1d580711c1208e40058e1880e301ac009804111224364002804b14721e541898a6d00163c52035c8911ef5004e4488f7b18e2224400980151c61004e02080710cce0eac9618017007e174c2e190d9000a16a422b8a390f2e24c44cc8639110a1894131804900d643640028a390f2a0c4c96180171122107422b804b02e604bc0e581d30322161c02a80a1002601d47b94071807e173c4488071002a3dc2038c041007e173c02588911ef20eac9618ed321b2001411c800b1e25001e172800680930124003406180c2001a007c00f00e1025e00780e4812b003c08b4093801e05c2047c10f000d022e007812a805b00b4003408786fa001a042c00f0441020e007821c80ef31940034075801e3bd2039c3e5000d01be26480068007000c00340678e1e001a032d2a1000d016600781f680ab03140034031801e00c2029c1a3000d01460d48006809f02f4003404d8906001a025c47d000d011603980068073)) (q (ReplayFast.packedGroup 4 0x1eac3cb8931006a004c2cb800907560064812800f1f5e3d0c213806902d23c1400583cb25a1003e00183ab001a00148648795062603842c6800e8033165c22c80090006050c521800f0b1a3eba00ac00d000a43243cb89310026416a007c0030096002422c808b0b2e000403c800f076a097416d400f8b2e116400d8a4300d23b2411e8ae8800b006c00680350026165c22c8005000200240018fcb1f8e2fa4382870d1f42290c0108f2c801b001400080791c8a004c00781650006000403c801b075600ec009859708b2005c02580091cbe32ac72d8629001a38d403a8427002a393c016800709d617ac2fe8be513ce021412e8a86802b000c2c68165077a000403c801b07fa11cc1778025234e14dc269823c8027198c03a400f801e001c00080030bd6019c03c801b075600ec2cb8459002e002472f8e5b0b1a003471a801316662f941da40138002000c6b580070be217e42fe804b00121164045859700f2004c12e836b250200f2009cbb721ae0062007c00300360eac00783fd084e002e001804b001211640458597000201e40058013002a0ed412e8bb2802b00545d98bc106c61cec5e1401586d64a04610873b1835004e000807900062cf45978b1b0e76024459f400f800201e4727400b8602308a004c00300360134298859100da) (q (ReplayFast.packedGroup 2 0x12c04580450b2e00fc01d868b040a1c147bf80571486008a002c01b00220034000800521921e5c43589990026116400b804b0012000c00d800b1b0e3fbc1d580e10b1a003c14492791e8a1c1402c82231eee09843b184270d2a18cc36c85c500b5002e00180150e1a1c1400d8005001a43243c987950626) (ReplayFast.packedGroup 1 0x8079000a001c0018e3a800f00140008f9880070014314817b003601046b58003000e17e433184590012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34336 : (runProg 6 (evenMask 217) (s34336,get4 s34336 0) p34336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h55 h72 h80 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z4512,Z930,Z930⟩,⟨Z1831,Z5598,Z1831,Z1831⟩,⟨(R u116 Z2682 116),Z6893,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3786,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1219,Z4656,Z1219,Z1219⟩,⟨(R u101 Z1997 101),Z5996,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2928 57),(R (R Z7066 u55 55) u119 119),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,⟨(R u91 Z1423 91),Z5059,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2255 108),(R (R Z6288 u55 55) u119 119),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3150 121),(R (R Z7270 u55 55) u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨(R u27 Z1560 27),Z5337,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,(R (R Z6683 u55 55) u119 119),Z2430,Z2430⟩,⟨Z3347,(R Z7643 u88 88),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z4544,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5715,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2698 116),Z6927,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3840,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1328,Z4692,Z1328,Z1328⟩,⟨(R u72 Z2057 72),Z6082,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2948 57),Z7140,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4168,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),(R Z5101 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2272 108),(R Z6449 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u110 Z3204 110),Z7344,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z764,(R Z4358 u22 22),Z764,Z764⟩,⟨Z1606,(R Z5424 u22 22),Z1606,Z1606⟩,⟨(R u121 Z2525 121),Z6748,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3386,(R (R Z7695 u55 55) u119 119),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1035 116),Z4584,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1893 101),Z5751,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2781,(R (R Z6990 u55 55) u119 119),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z334 72),Z3877,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1367 27),Z4730,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6136,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2980 121),Z7178,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4220,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1522 u22 22),Z5156,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u101 Z2322 101),Z6513,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3270,(R Z7376 u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z787 16),Z4412,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5466 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2568 116),Z6803,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3470,(R (R Z7746 u55 55) u119 119),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z4618,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1937 101),Z5851,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,(R Z7035 u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z415 1),Z4082,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1391 91),Z4968,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,(R Z6232 u128 128),Z2170,Z2170⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7236 u55 55) u88 88) u119 119),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z669,Z4260,Z669,Z669⟩,⟨Z1541,Z5258,Z1541,Z1541⟩,⟨Z2389,Z6589,Z2389,Z2389⟩,⟨Z3288,Z7531,Z3288,Z3288⟩⟩,⟨⟨Z883,Z4458,Z883,Z883⟩,⟨Z1772,Z5518,Z1772,Z1772⟩,⟨Z2592,(R Z6847 u128 128),Z2592,Z2592⟩,⟨Z3519,(R (R (R Z7796 u55 55) u119 119) u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z4520,Z934,Z934⟩,⟨(R u108 Z1846 108),Z5605,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2686 116),Z6903,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u72 Z174 72),Z3810,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4664,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2019,(R (R Z6022 u55 55) u119 119),Z2019,Z2019⟩,⟨(R u121 Z2933 121),(R (R Z7093 u55 55) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z508,Z4136,Z508,Z508⟩,⟨(R u91 Z1427 91),Z5074,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2260 108),Z6362,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3167,(R Z7291 u128 128),Z3167,Z3167⟩⟩,⟨⟨(R u110 Z715 110),(R Z4320 u22 22),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u27 Z1570 27),Z5350,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2443,(R Z6706 u128 128),Z2443,Z2443⟩,⟨Z3355,(R (R (R Z7650 u55 55) u88 88) u119 119),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,Z4552,Z1001,Z1001⟩,⟨(R u108 Z1862 108),Z5725,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6948,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z284 72),Z3859,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1344,Z4704,Z1344,Z1344⟩,⟨(R u57 Z2074 57),(R (R Z6095 u55 55) u119 119),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2952 57),Z7147,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,Z4180,Z565,Z565⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2276,(R Z6461 u88 88),Z2276,Z2276⟩,⟨(R Z3233 u55 55),Z7357,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z770,(R Z4366 u22 22),Z770,Z770⟩,⟨(R u16 Z1622 16),(R Z5443 u22 22),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2541,(R (R Z6762 u55 55) u119 119),Z2541,Z2541⟩,⟨Z3413,(R (R Z7703 u55 55) u119 119),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4592,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),Z5771,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2790,Z7001,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z383 72),Z3883,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1378 91),Z4910,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),(R (R Z6162 u55 55) u119 119),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7186 u55 55) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z628,Z4232,Z628,Z628⟩,⟨(R Z1526 u22 22),(R Z5193 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u110 Z2371 110),Z6536,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3274,(R (R (R Z7397 u55 55) u119 119) u128 128),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z796 16),Z4426,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1712,(R Z5474 u22 22),Z1712,Z1712⟩,⟨Z2574,(R Z6820 u88 88),Z2574,Z2574⟩,⟨Z3488,(R Z7762 u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1160 21),Z4626,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1941 101),Z5871,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2875,Z7042,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5003,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2197 108),(R Z6247 u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3111 57),(R (R Z7246 u55 55) u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4272,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1545,Z5270,Z1545,Z1545⟩,⟨Z2398,(R (R Z6594 u55 55) u119 119),Z2398,Z2398⟩,⟨Z3321,(R Z7538 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z906 u22 22),Z4468,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R (R Z2619 u52 52) u55 55),(R (R Z6854 u55 55) u119 119),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩,⟨Z3538,(R (R Z7815 u55 55) u119 119),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),Z4528,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1850 116),Z5656,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2690 116),Z6909,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u72 Z184 72),Z3816,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4672,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6028 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R (R (R Z7116 u55 55) u88 88) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,Z5084,Z1447,Z1447⟩,⟨(R u108 Z2264 108),Z6370,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3181 u46 46),Z7312,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z724,(R Z4332 u22 22),Z724,Z724⟩,⟨(R u91 Z1585 91),Z5370,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6723,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3373,(R Z7664 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1013 u52 52),Z4562,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1879 37),Z5736,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),Z6954,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨Z1352,Z4712,Z1352,Z1352⟩,⟨(R u121 Z2100 121),Z6105,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),Z7164,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4190,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1506,Z5139,Z1506,Z1506⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R (R Z6485 u55 55) u88 88) u119 119),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7362,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4380,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5453 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2558,Z6769,Z2558,Z2558⟩,⟨Z3441,(R (R Z7730 u55 55) u119 119),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z4600,Z1139,Z1139⟩,⟨(R u101 Z1902 101),Z5782,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2795,(R Z7008 u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4054,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1382 91),Z4927,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6190,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7207,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4244,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1531,(R Z5213 u22 22),Z1531,Z1531⟩,⟨(R u110 Z2377 110),(R (R Z6561 u55 55) u119 119),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3278,Z7512,Z3278,Z3278⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4436,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1735 u38 38),(R Z5485 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2580 116),Z6829,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3495,Z7773,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z4638,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨(R u37 Z1962 37),Z5943,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2914 57),Z7050,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,⟨(R u27 Z1399 27),Z5014,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2205 108),Z6258,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3132 121),(R (R Z7255 u55 55) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,Z4286,Z679,Z679⟩,⟨Z1549,(R Z5316 u22 22),Z1549,Z1549⟩,⟨Z2415,Z6618,Z2415,Z2415⟩,⟨Z3331,Z7558,Z3331,Z3331⟩⟩,⟨⟨Z911,Z4486,Z911,Z911⟩,⟨Z1813,Z5537,Z1813,Z1813⟩,⟨(R u116 Z2674 116),(R Z6862 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3547,(R (R (R Z7848 u55 55) u119 119) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z4536,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u116 Z1854 116),Z5708,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2694 116),Z6918,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3833,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4682,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u72 Z2053 72),Z6066,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2944 121),Z7128,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4158,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,(R Z5091 u22 22),Z1470,Z1470⟩,⟨(R u108 Z2268 108),(R (R Z6393 u55 55) u119 119),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u110 Z3194 110),(R Z7338 u88 88),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4346 u22 22),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1592 91),Z5400,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z6732,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3380,(R (R (R Z7685 u55 55) u88 88) u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1019 116),Z4574,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1889 101),Z5747,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6977 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3873,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1357,Z4722,Z1357,Z1357⟩,⟨Z2126,Z6125,Z2126,Z2126⟩,⟨(R u121 Z2976 121),(R Z7171 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4200,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1513,Z5146,Z1513,Z1513⟩,⟨(R u101 Z2313 101),Z6494,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3266,(R Z7369 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u16 Z780 16),Z4396,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5460 u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2563 u52 52),(R (R Z6777 u55 55) u119 119),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3447,(R (R Z7739 u55 55) u119 119),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4608,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5847,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2801,(R Z7015 u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4070,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1387 91),Z4946,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z6216,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3052,(R Z7229 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4252,Z647,Z647⟩,⟨Z1537,(R Z5219 u22 22),Z1537,Z1537⟩,⟨(R u110 Z2381 110),(R Z6568 u128 128),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3282,Z7523,Z3282,Z3282⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4448,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1760,(R Z5507 u22 22),Z1760,Z1760⟩,⟨Z2584,Z6839,Z2584,Z2584⟩,⟨Z3512,(R (R Z7789 u55 55) u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨(R (R Z1200 u85 85) u119 119),Z4648,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1985 101),Z5990,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2921 57),Z7057,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,⟨(R u27 Z1403 27),Z5040,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2251 108),Z6273,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3142 121),Z7262,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z688,Z4300,Z688,Z688⟩,⟨Z1553,(R Z5325 u22 22),Z1553,Z1553⟩,⟨Z2424,(R Z6626 u128 128),Z2424,Z2424⟩,⟨Z3340,(R Z7565 u128 128),Z3340,Z3340⟩⟩,⟨⟨Z922,Z4500,Z922,Z922⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨(R u116 Z2678 116),(R Z6882 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z931,Z4514,Z931,Z931⟩,⟨(R (R Z1843 u44 44) u52 52),Z5599,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2683 116),Z6896,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3789,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4658,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1999 101),Z5998,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),(R Z7067 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,⟨(R u91 Z1424 91),Z5062,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2256 108),(R Z6353 u88 88),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3155,(R Z7271 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u110 Z706 110),(R Z4314 u22 22),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1564 27),Z5338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,(R (R Z6684 u55 55) u119 119),Z2432,Z2432⟩,⟨Z3351,(R Z7644 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4546,Z989,Z989⟩,⟨(R u108 Z1859 108),Z5716,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2699 116),Z6929,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3841,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1329,Z4696,Z1329,Z1329⟩,⟨Z2058,Z6092,Z2058,Z2058⟩,⟨(R u57 Z2949 57),Z7142,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4174,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,Z5104,Z1496,Z1496⟩,⟨(R u108 Z2273 108),(R Z6454 u88 88),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3206 u128 128),(R (R Z7351 u55 55) u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z765,(R Z4360 u22 22),Z765,Z765⟩,⟨(R u16 Z1609 16),(R Z5431 u22 22),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u121 Z2529 121),Z6753,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3388,Z7697,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z4586,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1894 101),Z5752,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2783,Z6996,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z335 72),Z3879,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1368 27),Z4732,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6150,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2981 121),Z7180,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4224,Z618,Z618⟩,⟨Z1523,Z5175,Z1523,Z1523⟩,⟨(R u110 Z2365 110),(R (R Z6525 u55 55) u119 119),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3271,(R (R Z7390 u55 55) u119 119),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z789 16),Z4416,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5471 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2570 116),(R (R Z6804 u55 55) u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3472,(R Z7747 u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z4620,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z5852,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2859,(R (R (R Z7036 u55 55) u119 119) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z417 1),Z4084,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1392 91),Z4980,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2193 u44 44),Z6237,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7238,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z670,Z4264,Z670,Z670⟩,⟨Z1542,Z5261,Z1542,Z1542⟩,⟨Z2390,Z6590,Z2390,Z2390⟩,⟨Z3290,Z7534,Z3290,Z3290⟩⟩,⟨⟨Z898,Z4460,Z898,Z898⟩,⟨Z1773,Z5519,Z1773,Z1773⟩,⟨Z2594,Z6848,Z2594,Z2594⟩,⟨Z3521,Z7809,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z4522,Z935,Z935⟩,⟨(R u116 Z1847 116),Z5606,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2687 116),Z6906,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z175,Z3811,Z175,Z175⟩,⟨Z1254,Z4666,Z1254,Z1254⟩,⟨Z2028,(R (R Z6023 u55 55) u119 119),Z2028,Z2028⟩,⟨(R u121 Z2934 121),(R Z7108 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2261 108),Z6364,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3169,(R (R (R Z7292 u55 55) u119 119) u128 128),Z3169,Z3169⟩⟩,⟨⟨(R u110 Z716 110),(R Z4324 u22 22),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u27 Z1571 27),Z5352,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u16 Z2444 16),(R (R (R Z6710 u55 55) u119 119) u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3357,(R Z7655 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,Z4554,Z1006,Z1006⟩,⟨(R u116 Z1863 116),Z5728,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6949,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3860,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1347,Z4706,Z1347,Z1347⟩,⟨(R u57 Z2076 57),(R (R Z6096 u55 55) u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2953 57),Z7149,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4184,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1501,Z5117,Z1501,Z1501⟩,⟨(R u37 Z2290 37),(R Z6462 u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3234,Z7359,Z3234,Z3234⟩⟩,⟨⟨(R Z771 u80 80),(R Z4368 u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1626 16),(R Z5445 u22 22),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2547,(R Z6763 u128 128),Z2547,Z2547⟩,⟨Z3415,(R Z7704 u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4594,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1898 101),Z5772,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,Z7004,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z386 72),Z3888,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1379 91),Z4911,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2148 110),(R (R Z6163 u55 55) u119 119),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7187 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z630,Z4238,Z630,Z630⟩,⟨Z1527,Z5197,Z1527,Z1527⟩,⟨(R u110 Z2374 110),Z6538,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3275,(R Z7502 u88 88),Z3275,Z3275⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4428,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1726,(R Z5478 u22 22),Z1726,Z1726⟩,⟨Z2577,(R Z6824 u88 88),Z2577,Z2577⟩,⟨Z3489,(R (R Z7766 u55 55) u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1162 21),Z4628,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1958,Z5872,Z1958,Z1958⟩,⟨Z2879,Z7043,Z2879,Z2879⟩⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,⟨(R u27 Z1396 27),Z5005,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2198 108),Z6249,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3112 57),Z7248,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4276,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1546,Z5276,Z1546,Z1546⟩,⟨Z2401,(R (R Z6595 u55 55) u119 119),Z2401,Z2401⟩,⟨Z3322,Z7541,Z3322,Z3322⟩⟩,⟨⟨(R Z908 u22 22),Z4472,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨(R u116 Z2623 116),(R Z6855 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3539,(R Z7816 u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4530,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1851,Z5660,Z1851,Z1851⟩,⟨(R u116 Z2691 116),Z6912,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u72 Z185 72),Z3817,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4674,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6048,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),Z7118,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4150,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1450,(R Z5088 u22 22),Z1450,Z1450⟩,⟨(R u108 Z2265 108),Z6371,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3183 u46 46),Z7317,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4336 u22 22),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1586 91),Z5371,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u110 Z2463 110),(R (R Z6729 u55 55) u119 119),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3375,(R (R (R Z7665 u55 55) u88 88) u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R Z1014 u52 52),Z4564,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1880 37),Z5737,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6956,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3864,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1354,Z4716,Z1354,Z1354⟩,⟨(R u121 Z2106 121),Z6106,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R (R Z7165 u55 55) u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4192,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1507,Z5141,Z1507,Z1507⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R (R Z6486 u55 55) u88 88) u119 119),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3260 u128 128),Z7365,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4384,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5454 u22 22),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2560,Z6770,Z2560,Z2560⟩,⟨Z3443,(R (R (R Z7732 u55 55) u119 119) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z4602,Z1140,Z1140⟩,⟨(R u101 Z1903 101),Z5785,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2796,Z7011,Z2796,Z2796⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4060,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1383 91),Z4928,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6194,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7212,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4246,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1533,(R Z5215 u22 22),Z1533,Z1533⟩,⟨(R u110 Z2378 110),(R (R Z6562 u55 55) u119 119),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3279,Z7513,Z3279,Z3279⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4442,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1736,(R Z5492 u22 22),Z1736,Z1736⟩,⟨(R u116 Z2581 116),Z6830,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3496,(R (R Z7774 u55 55) u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z4640,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨(R u37 Z1969 37),Z5965,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2916 57),(R (R Z7051 u55 55) u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z472,Z4106,Z472,Z472⟩,⟨(R u27 Z1400 27),Z5017,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2207,Z6261,Z2207,Z2207⟩,⟨(R u121 Z3136 121),(R Z7256 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4288,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,(R Z5318 u22 22),Z1550,Z1550⟩,⟨Z2417,(R (R Z6621 u55 55) u119 119),Z2417,Z2417⟩,⟨Z3335,(R (R Z7559 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z914,Z4488,Z914,Z914⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨(R u116 Z2675 116),Z6875,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3550,(R (R (R Z7852 u55 55) u119 119) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4538,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1855 108),Z5710,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2695 116),Z6922,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3835,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4684,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2054,Z6068,Z2054,Z2054⟩,⟨(R u121 Z2945 121),Z7134,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4162,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1476,(R Z5092 u22 22),Z1476,Z1476⟩,⟨(R u108 Z2269 108),(R (R Z6394 u55 55) u119 119),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u110 Z3201 110),(R Z7340 u88 88),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z739,(R Z4348 u22 22),Z739,Z739⟩,⟨(R u91 Z1596 91),Z5416,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2497 57),Z6737,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3382,(R (R Z7686 u88 88) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1025 116),Z4576,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1890 101),Z5748,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6980 u55 55) u88 88) u119 119),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z326 u5 5),Z3874,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1358,Z4724,Z1358,Z1358⟩,⟨Z2137,Z6126,Z2137,Z2137⟩,⟨(R u121 Z2977 121),(R (R (R Z7172 u55 55) u119 119) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z605,Z4204,Z605,Z605⟩,⟨Z1516,Z5147,Z1516,Z1516⟩,⟨(R u101 Z2316 101),Z6495,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3267,Z7372,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z781 16),Z4404,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1659,(R Z5461 u22 22),Z1659,Z1659⟩,⟨(R Z2564 u52 52),(R Z6778 u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3449,(R Z7740 u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4610,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1934 101),Z5848,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2802,(R (R Z7029 u55 55) u119 119),Z2802,Z2802⟩⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z4954 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2160 110),(R (R Z6225 u55 55) u119 119),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R Z3074 u52 52),(R Z7230 u88 88),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z665,(R Z4254 u22 22),Z665,Z665⟩,⟨Z1538,(R Z5220 u22 22),Z1538,Z1538⟩,⟨Z2382,Z6570,Z2382,Z2382⟩,⟨Z3283,Z7528,Z3283,Z3283⟩⟩,⟨⟨(R u65 Z859 65),Z4450,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,(R Z5508 u22 22),Z1761,Z1761⟩,⟨Z2585,Z6843,Z2585,Z2585⟩,⟨Z3514,(R Z7790 u128 128),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z161,Z3782,Z161,Z161⟩,⟨Z1206,Z4650,Z1206,Z1206⟩,⟨(R u101 Z1986 101),Z5992,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2925 57),Z7059,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,⟨(R u27 Z1404 27),Z5041,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2252 108),Z6284,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),(R (R Z7263 u55 55) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z702,Z4302,Z702,Z702⟩,⟨(R u27 Z1554 27),(R Z5326 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,(R Z6628 u128 128),Z2427,Z2427⟩,⟨Z3341,(R (R (R Z7566 u55 55) u119 119) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z924,Z4504,Z924,Z924⟩,⟨Z1819,Z5578,Z1819,Z1819⟩,⟨(R u116 Z2679 116),(R (R (R Z6883 u55 55) u119 119) u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z4516,Z932,Z932⟩,⟨(R (R Z1844 u44 44) u52 52),Z5601,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2684 116),(R (R Z6899 u55 55) u119 119),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3791,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4660,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2011,Z6000,Z2011,Z2011⟩,⟨(R u121 Z2931 121),(R Z7083 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,⟨(R u91 Z1425 91),Z5066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),Z6357,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3158,(R (R Z7285 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u110 Z707 110),(R Z4316 u22 22),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1565 27),Z5340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,(R (R Z6702 u55 55) u119 119),Z2434,Z2434⟩,⟨Z3352,(R Z7647 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,Z4548,Z995,Z995⟩,⟨(R u116 Z1860 116),Z5718,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2700,(R (R Z6930 u55 55) u119 119),Z2700,Z2700⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3854,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1330,Z4698,Z1330,Z1330⟩,⟨(R u57 Z2067 57),(R (R Z6093 u55 55) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R (R Z7143 u55 55) u119 119),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4176,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),Z5108,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2274 108),(R Z6456 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3211,Z7353,Z3211,Z3211⟩⟩,⟨⟨Z766,(R Z4362 u22 22),Z766,Z766⟩,⟨(R u16 Z1620 16),(R Z5432 u22 22),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2532 121),Z6754,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3390,Z7700,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1053 21),Z4588,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1895 101),Z5760,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,(R (R Z6999 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z352,Z3880,Z352,Z352⟩,⟨(R u27 Z1369 27),Z4904,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6158,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2982 121),Z7183,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4226,Z621,Z621⟩,⟨(R Z1524 u22 22),Z5177,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 Z2367 110),(R (R Z6526 u55 55) u119 119),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3272,(R (R Z7395 u55 55) u119 119),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z790 16),Z4420,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5472 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2571 116),(R Z6805 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3473,Z7760,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1150 21),Z4622,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5869,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2873,Z7037,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1393 91),Z4988,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2194 u44 44),Z6238,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3105,Z7239,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4268,Z671,Z671⟩,⟨Z1543,Z5264,Z1543,Z1543⟩,⟨Z2392,Z6591,Z2392,Z2392⟩,⟨Z3317,Z7536,Z3317,Z3317⟩⟩,⟨⟨(R Z904 u22 22),Z4464,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1786,Z5521,Z1786,Z1786⟩,⟨(R (R Z2616 u52 52) u55 55),Z6851,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,⟨Z3524,(R (R Z7810 u55 55) u119 119),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,Z4524,Z936,Z936⟩,⟨Z1848,Z5607,Z1848,Z1848⟩,⟨(R u116 Z2688 116),Z6907,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u72 Z180 72),Z3813,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4668,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6024 u55 55) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),(R Z7113 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z510,Z4144,Z510,Z510⟩,⟨(R u91 Z1429 91),Z5077,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2262 108),Z6366,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3173,(R Z7308 u88 88),Z3173,Z3173⟩⟩,⟨⟨(R u110 Z717 110),(R Z4326 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1580 91),Z5361,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2445 16),(R (R (R Z6712 u55 55) u119 119) u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3359,(R Z7657 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u52 52),Z4556,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5734,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6950,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3861,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1350,Z4708,Z1350,Z1350⟩,⟨(R u57 Z2080 57),(R Z6100 u128 128),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2954 57),(R (R Z7150 u55 55) u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4186,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1503,Z5127,Z1503,Z1503⟩,⟨(R u37 Z2291 37),(R Z6473 u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3237 u55 55),(R (R Z7360 u55 55) u119 119),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨(R Z772 u80 80),Z4372,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1628,(R Z5451 u22 22),Z1628,Z1628⟩,⟨Z2548,(R Z6767 u88 88),Z2548,Z2548⟩,⟨Z3417,(R (R Z7710 u55 55) u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4596,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1899 101),Z5773,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2793,Z7006,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z392 72),Z3891,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1380 91),Z4914,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2150 110),(R Z6185 u88 88),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7204,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z637,Z4240,Z637,Z637⟩,⟨Z1528,(R Z5208 u22 22),Z1528,Z1528⟩,⟨(R u110 Z2375 110),Z6550,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3276,(R Z7507 u88 88),Z3276,Z3276⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4430,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1728,(R Z5479 u22 22),Z1728,Z1728⟩,⟨(R u116 Z2578 116),(R Z6826 u88 88),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3491,(R Z7767 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z113,Z3750,Z113,Z113⟩,⟨(R Z1173 u55 55),Z4634,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 Z1959 37),Z5890,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u116 Z2897 116),Z7044,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,⟨(R u27 Z1397 27),Z5008,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2201 108),Z6250,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3118 57),Z7252,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z676,Z4280,Z676,Z676⟩,⟨Z1547,Z5294,Z1547,Z1547⟩,⟨Z2404,(R (R Z6596 u55 55) u119 119),Z2404,Z2404⟩,⟨Z3326,(R (R Z7544 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R Z909 u22 22),Z4476,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1799,Z5535,Z1799,Z1799⟩,⟨(R u116 Z2630 116),Z6858,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3545,(R (R (R Z7817 u55 55) u119 119) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3599,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z4532,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5662,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2692 116),(R (R Z6915 u55 55) u119 119),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z186 72),Z3823,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4676,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2044 72),(R Z6056 u88 88),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2942 121),Z7119,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4154,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1455 21),(R Z5089 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2266 108),Z6381,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u110 Z3192 110),(R (R Z7318 u55 55) u119 119),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4342 u22 22),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1590 91),Z5372,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2466 108),(R Z6730 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3376,(R Z7679 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1015 u52 52),Z4568,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1885 37),Z5739,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R (R Z6957 u55 55) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3866,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1355,Z4718,Z1355,Z1355⟩,⟨Z2112,Z6114,Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R Z7166 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4196 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z5144,Z1510,Z1510⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R (R Z6488 u55 55) u88 88) u119 119),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7367,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z776,Z4392,Z776,Z776⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5455 u22 22),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2561,Z6771,Z2561,Z2561⟩,⟨Z3445,Z7736,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,Z4604,Z1141,Z1141⟩,⟨(R u101 Z1904 101),Z5787,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,Z7013,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4062 u22 22),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1384 91),Z4930,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),Z6196,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7213 u55 55) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4248,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1534,(R Z5216 u22 22),Z1534,Z1534⟩,⟨(R u110 Z2379 110),(R (R Z6564 u55 55) u119 119),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3280,(R (R Z7520 u55 55) u119 119),Z3280,Z3280⟩⟩,⟨⟨Z830,Z4444,Z830,Z830⟩,⟨(R Z1737 u38 38),(R Z5493 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2582 116),Z6834,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3508,(R Z7775 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3775,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z4644,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨(R u37 Z1971 37),Z5966,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2917 57),Z7054,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z475,Z4108,Z475,Z475⟩,⟨(R u27 Z1401 27),Z5020,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨(R u121 Z3137 121),Z7257,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4292,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1551,(R Z5320 u22 22),Z1551,Z1551⟩,⟨Z2418,(R (R Z6622 u55 55) u119 119),Z2418,Z2418⟩,⟨Z3337,(R Z7560 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z918,Z4492,Z918,Z918⟩,⟨Z1815,Z5544,Z1815,Z1815⟩,⟨(R u116 Z2676 116),(R (R Z6876 u55 55) u119 119),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z977 91),Z4540,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1856 116),Z5713,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2696 116),Z6923,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3837,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1307,Z4688,Z1307,Z1307⟩,⟨(R u72 Z2055 72),Z6070,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2946,(R (R Z7135 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z546 91),Z4164,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,(R Z5099 u22 22),Z1483,Z1483⟩,⟨(R u108 Z2270 108),(R Z6398 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3202,(R (R (R Z7341 u55 55) u88 88) u119 119),Z3202,Z3202⟩⟩,⟨⟨Z750,(R Z4354 u22 22),Z750,Z750⟩,⟨(R u91 Z1597 91),(R Z5420 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R (R Z6746 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3384,(R (R (R (R Z7687 u55 55) u88 88) u119 119) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1030 116),Z4578,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1891 101),Z5749,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6982,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z331 72),Z3875,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1362 27),Z4726,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6130,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2978 121),(R Z7176 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4210,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1519,Z5150,Z1519,Z1519⟩,⟨(R u101 Z2317 101),Z6497,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3268,Z7374,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z783 16),Z4408,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5462 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2565 u52 52),Z6796,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3464,Z7743,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨(R (R Z1145 u85 85) u88 88),Z4612,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1935 101),Z5849,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2803,(R Z7030 u128 128),Z2803,Z2803⟩⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1389 91),(R Z4955 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2161 110),(R (R Z6226 u55 55) u119 119),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7233 u88 88),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z666,(R Z4255 u22 22),Z666,Z666⟩,⟨Z1539,(R Z5221 u22 22),Z1539,Z1539⟩,⟨Z2383,Z6572,Z2383,Z2383⟩,⟨Z3284,(R (R Z7529 u55 55) u119 119),Z3284,Z3284⟩⟩,⟨⟨(R u65 Z866 65),Z4454,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1763,Z5509,Z1763,Z1763⟩,⟨Z2586,Z6845,Z2586,Z2586⟩,⟨Z3515,(R (R Z7794 u55 55) u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3783,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1208,Z4652,Z1208,Z1208⟩,⟨(R u101 Z1988 101),Z5993,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2926 57),Z7063,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,⟨(R u91 Z1421 91),Z5051,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2253 108),(R (R Z6285 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),(R Z7264 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z703,Z4304,Z703,Z703⟩,⟨(R u27 Z1558 27),Z5327,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2428,(R (R Z6681 u55 55) u119 119),Z2428,Z2428⟩,⟨Z3343,(R Z7633 u88 88),Z3343,Z3343⟩⟩,⟨⟨Z927,Z4508,Z927,Z927⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u116 Z2680 116),(R Z6889 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z933,Z4518,Z933,Z933⟩,⟨Z1845,Z5604,Z1845,Z1845⟩,⟨(R u116 Z2685 116),(R Z6900 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u72 Z172 72),Z3792,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4662,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2016,(R (R Z6021 u55 55) u119 119),Z2016,Z2016⟩,⟨(R u121 Z2932 121),Z7085,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z507,(R Z4130 u22 22),Z507,Z507⟩,⟨(R u91 Z1426 91),(R Z5073 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),Z6358,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3160,(R (R Z7290 u55 55) u119 119),Z3160,Z3160⟩⟩,⟨⟨Z714,(R Z4318 u22 22),Z714,Z714⟩,⟨(R u27 Z1566 27),Z5341,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,(R (R Z6704 u55 55) u119 119),Z2435,Z2435⟩,⟨Z3353,(R Z7649 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1000,Z4550,Z1000,Z1000⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5721,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u37 Z2706 37),(R Z6931 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3858,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1331,Z4700,Z1331,Z1331⟩,⟨(R u57 Z2070 57),(R (R Z6094 u55 55) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2951 57),(R Z7144 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4178,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),Z5111,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2275 108),(R Z6457 u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3221,Z7354,Z3221,Z3221⟩⟩,⟨⟨Z768,(R Z4364 u22 22),Z768,Z768⟩,⟨Z1621,(R Z5441 u22 22),Z1621,Z1621⟩,⟨Z2537,Z6755,Z2537,Z2537⟩,⟨Z3412,Z7702,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4590,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1896 101),Z5767,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,(R Z7000 u128 128),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z380 72),Z3881,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1377 27),Z4905,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),(R (R Z6161 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2998,Z7185,Z2998,Z2998⟩⟩,⟨⟨Z624,Z4228,Z624,Z624⟩,⟨(R Z1525 u22 22),Z5191,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 Z2368 110),Z6534,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3273,(R Z7396 u128 128),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z793 16),Z4424,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5473 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,(R Z6819 u88 88),Z2573,Z2573⟩,⟨Z3475,(R (R Z7761 u55 55) u119 119),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1151 21),Z4624,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z5870,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2874,(R Z7041 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5002,Z1394,Z1394⟩,⟨(R Z2195 u44 44),(R Z6245 u88 88),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3106 57),Z7243,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4270,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1544,Z5267,Z1544,Z1544⟩,⟨Z2395,(R (R Z6593 u55 55) u119 119),Z2395,Z2395⟩,⟨Z3319,(R (R Z7537 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R Z905 u22 22),Z4466,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1787,Z5529,Z1787,Z1787⟩,⟨(R Z2618 u52 52),Z6853,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3525,(R Z7811 u128 128),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z4526,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1849 108),Z5616,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2689 116),Z6908,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z181,Z3814,Z181,Z181⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4670,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6026 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),(R Z7115 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z511,Z4146,Z511,Z511⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2263 108),Z6369,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3179 u46 46),Z7310,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4328 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1584 91),Z5363,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2455 16),Z6722,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3372,(R (R (R Z7658 u55 55) u88 88) u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1012 u52 52),Z4560,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1878 37),Z5735,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2732 101),Z6951,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z298,Z3862,Z298,Z298⟩,⟨Z1351,Z4710,Z1351,Z1351⟩,⟨(R u121 Z2093 121),Z6101,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),(R Z7151 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4188,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨(R Z2299 u46 46),(R Z6484 u88 88),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7361 u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4376,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5452 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2551,Z6768,Z2551,Z2551⟩,⟨Z3432,(R (R Z7725 u55 55) u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z4598,Z1138,Z1138⟩,⟨(R u101 Z1901 101),Z5778,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,(R (R Z7007 u55 55) u119 119),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4052,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1381 91),Z4926,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6189,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7205,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1529,(R Z5211 u22 22),Z1529,Z1529⟩,⟨(R u110 Z2376 110),Z6558,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3277,(R (R (R Z7510 u55 55) u88 88) u119 119),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4432,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1734 u38 38),(R Z5480 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2579 116),(R (R (R Z6827 u55 55) u88 88) u119 119),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3493,(R (R (R Z7768 u55 55) u119 119) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4636,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),Z5910,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R (R Z2909 u88 88) u119 119) u128 128),Z7048,(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,⟨(R u27 Z1398 27),Z5010,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2203 108),Z6254,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3124 57),Z7254,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z677,Z4284,Z677,Z677⟩,⟨Z1548,(R Z5315 u22 22),Z1548,Z1548⟩,⟨Z2414,(R Z6600 u128 128),Z2414,Z2414⟩,⟨Z3327,(R Z7545 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z910,Z4480,Z910,Z910⟩,⟨Z1812,Z5536,Z1812,Z1812⟩,⟨(R Z2646 u119 119),(R (R Z6861 u55 55) u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3546,(R (R Z7846 u55 55) u119 119),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4534,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1853 108),Z5671,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2693 116),(R Z6916 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4680,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2047 72),Z6058,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2943 121),(R (R Z7126 u55 55) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4156,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1457,(R Z5090 u22 22),Z1457,Z1457⟩,⟨(R u108 Z2267 108),Z6390,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3193,(R Z7333 u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z729 16),(R Z4344 u22 22),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1591 91),Z5381,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6731,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3378,(R (R (R Z7680 u55 55) u88 88) u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z4572,Z1018,Z1018⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5746,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2764,(R Z6958 u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3868,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1356,Z4720,Z1356,Z1356⟩,⟨Z2117,(R Z6121 u88 88),Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R (R Z7170 u55 55) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4198,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1512,Z5145,Z1512,Z1512⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6489 u88 88) u128 128),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3265,(R (R Z7368 u55 55) u119 119),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z778 16),Z4394,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5457 u22 22),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2562 u52 52),Z6776,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3446,Z7738,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4606,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1932 101),Z5788,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2800,(R (R Z7014 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4064 u22 22),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1385 91),(R Z4937 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),Z6202,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7228 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4250,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1535,(R Z5218 u22 22),Z1535,Z1535⟩,⟨(R u110 Z2380 110),(R Z6566 u128 128),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3281,Z7522,Z3281,Z3281⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4446,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1759,(R Z5506 u22 22),Z1759,Z1759⟩,⟨(R u116 Z2583 116),(R (R Z6837 u55 55) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3509,Z7788,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z4646,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u37 Z1973 37),Z5986,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2918 57),(R Z7056 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z478,Z4110,Z478,Z478⟩,⟨(R u27 Z1402 27),Z5039,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2250 108),Z6263,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3138 121),Z7260,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4296,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1552,(R Z5324 u22 22),Z1552,Z1552⟩,⟨Z2420,(R (R Z6624 u55 55) u119 119),Z2420,Z2420⟩,⟨Z3339,(R (R Z7564 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z920,Z4498,Z920,Z920⟩,⟨Z1817,Z5547,Z1817,Z1817⟩,⟨(R u116 Z2677 116),(R (R Z6881 u55 55) u119 119),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z4542,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1857,Z5714,Z1857,Z1857⟩,⟨(R u116 Z2697 116),Z6924,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,Z3839,Z247,Z247⟩,⟨Z1324,Z4690,Z1324,Z1324⟩,⟨(R u72 Z2056 72),Z6072,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2947 57),(R Z7136 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4166,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1494 u85 85),(R Z5100 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2271 108),(R Z6400 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u110 Z3203 110),Z7343,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z761,(R Z4356 u22 22),Z761,Z761⟩,⟨(R u91 Z1598 91),(R Z5421 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),(R Z6747 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1031 116),Z4580,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1892 101),Z5750,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6983,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z332 72),Z3876,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1364 27),Z4728,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6134,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),Z7177,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4212,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1521 u22 22),Z5155,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2320 101),Z6498,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3269,(R (R Z7375 u55 55) u119 119),Z3269,Z3269⟩⟩,⟨⟨(R u16 Z784 16),Z4410,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5463 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2567 u52 52),Z6797,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3469,Z7745,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,⟨(R Z1146 u85 85),Z4616,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5850,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2804,(R (R Z7034 u55 55) u119 119),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1390 91),(R Z4964 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2162 110),(R (R Z6228 u55 55) u119 119),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7235 u88 88),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z668,(R Z4256 u22 22),Z668,Z668⟩,⟨Z1540,Z5223,Z1540,Z1540⟩,⟨Z2388,Z6582,Z2388,Z2388⟩,⟨Z3286,(R Z7530 u128 128),Z3286,Z3286⟩⟩,⟨⟨(R Z878 u85 85),Z4456,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨Z2587,(R (R Z6846 u55 55) u119 119),Z2587,Z2587⟩,⟨Z3517,(R Z7795 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3784,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1210,Z4654,Z1210,Z1210⟩,⟨(R u101 Z1995 101),Z5994,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2927 57),Z7065,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,⟨(R u91 Z1422 91),Z5057,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2254 108),(R (R Z6286 u55 55) u119 119),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3149 121),Z7267,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u110 Z704 110),Z4308,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1559 27),Z5329,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,(R (R Z6682 u55 55) u119 119),Z2429,Z2429⟩,⟨Z3345,(R (R (R Z7641 u55 55) u88 88) u119 119),Z3345,Z3345⟩⟩,⟨⟨Z929,Z4510,Z929,Z929⟩,⟨Z1825,Z5584,Z1825,Z1825⟩,⟨(R u116 Z2681 116),Z6892,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34336 ok34336)
