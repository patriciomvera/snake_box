import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1044936279962468516) (lf 9150368779262130241576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839151175) (lf 9445426597056309575692) (lf 5839151175) (lf 5839151175)) (lf 7852564565)) (node (node (lf 900812293645844612) (lf 1409176) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2023609) (lf 9298122889031309770816) (lf 2023609) (lf 2023609)) (node (lf 69825364353055) (lf 8117459183229922230286) (lf 69825364353055) (lf 69825364353055)) (lf 9445872513900345000124)) (node (node (lf 10404224882845128286226) (lf 13423345728) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9298023808194401697948) (lf 1112519960179884058) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 8707755005684329529380) (lf 130307497681061) (lf 130307497681061)) (lf 3244303)) (node (node (lf 999903581552427150) (lf 116561655562324) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 745539) (lf 7305541231908302716936) (lf 745539) (lf 745539)) (node (lf 15906726117) (lf 9445669823322025230406) (lf 15906726117) (lf 15906726117)) (lf 3162443))) (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 1008916278968844328) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794139) (lf 129751768203276) (lf 1794139) (lf 1794139)) (lf 2023655)) (node (node (lf 918828891447050372) (lf 105563585773596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120705081) (lf 806234502379896840) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 8781695092272004923406) (lf 1843297) (lf 1843297)) (lf 9445881518900173848766)) (node (node (lf 1946378253) (lf 123159530176596) (lf 1946378253) (lf 1946378253)) (node (lf 12819325087) (lf 16577511494) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 122058407919676) (lf 131407277777095) (lf 131407277777095)) (lf 3211553)) (node (node (lf 11208532131) (lf 8412471988117571960860) (lf 11208532131) (lf 11208532131)) (node (lf 15906611405) (lf 8191093033839028895752) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 8560280156475442823248) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3490139))) (node (node (node (lf 303109) (lf 15033524320) (lf 303109) (lf 303109)) (node (lf 130854635823246) (lf 864790096044884020) (lf 130854635823246) (lf 130854635823246)) (node (lf 16846151899) (lf 8781641047976964751372) (lf 16846151899) (lf 16846151899)) (lf 8255135803)) (node (node (lf 221203) (lf 117659019165736) (lf 221203) (lf 221203)) (node (lf 855787295844221082) (lf 806234502648332300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838173) (lf 7674737332057157451802) (lf 8657838173) (lf 8657838173)) (lf 141304359002305)) (node (node (lf 6241361933) (lf 138555109113976) (lf 6241361933) (lf 6241361933)) (node (lf 140750441906360) (lf 15838666860) (lf 140750441906360) (lf 140750441906360)) (node (lf 1621361843598295080) (lf 120959567364166) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3195179)) (node (node (lf 8412490009117514285188) (lf 7896071240443822080028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 184724396580942) (lf 7674737322161552801800) (lf 184724396580942) (lf 184724396580942)) (lf 17248936145) (lf 3457381))) (node (node (node (lf 13355786375) (lf 1008892084880957468) (lf 13355786375) (lf 13355786375)) (node (lf 1466515) (lf 9298023799943902789678) (lf 1466515) (lf 1466515)) (node (lf 123709890978005) (lf 8117306060842591354894) (lf 123709890978005) (lf 123709890978005)) (lf 68727329366109)) (node (node (lf 10671562903) (lf 17047060606) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187757) (lf 891811142040076302) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 8781650062872800903194) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 2080563215) (lf 1008893188150919198) (lf 2080563215) (lf 2080563215)) (node (lf 1035937878814244998) (lf 1044949474772582480) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8255283307) (lf 140752253354076) (lf 8255283307) (lf 8255283307)) (lf 3473719)) (node (node (lf 8486285992611741450374) (lf 6862945487022662680606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 8781713103371979554824) (lf 14698569875) (lf 14698569875)) (lf 2023603) (lf 3342703)))) (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 3959808035) (lf 7084360464600666636328) (lf 3959808035) (lf 3959808035)) (node (lf 122609976533143) (lf 8117306059743079727116) (lf 122609976533143) (lf 122609976533143)) (lf 16712114389)) (node (node (lf 1155211) (lf 12886147136) (lf 1155211) (lf 1155211)) (node (lf 1564839) (lf 9371981922920320254016) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424395685918) (lf 8781541969884674048014) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 125357211287616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362592315) (lf 936847139790258212) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 8191291207615796346916) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3178773)) (node (node (lf 6510092319) (lf 1008922874964869204) (lf 6510092319) (lf 6510092319)) (node (lf 1679555) (lf 7674485120582419595272) (lf 1679555) (lf 1679555)) (node (lf 16980484325) (lf 8781641079862801956934) (lf 16980484325) (lf 16980484325)) (lf 3293515))) (node (node (node (lf 1204363) (lf 1597612) (lf 1204363) (lf 1204363)) (node (lf 516143) (lf 8486511172588747358248) (lf 516143) (lf 516143)) (node (lf 6241869851) (lf 8117459182130410602508) (lf 6241869851) (lf 6241869851)) (lf 113643749955258445950943288)) (node (node (lf 1215997190170861574) (lf 136349911810076) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622745) (lf 16577003528) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 8117306067439661121562) (lf 6510338141) (lf 6510338141)) (lf 70927023841377)) (node (node (lf 4093878299) (lf 125358687682646) (lf 4093878299) (lf 4093878299)) (node (lf 17114325151) (lf 16577593424) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 140750105870396) (lf 131407143297191) (lf 131407143297191)) (lf 3326241)) (node (node (lf 55528894308389) (lf 864785696924631068) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 7305757404690416893960) (lf 6376005711) (lf 6376005711)) (node (lf 17114718443) (lf 8707863116264642429008) (lf 17114718443) (lf 17114718443)) (lf 3277149))) (node (node (node (lf 90169349832837) (lf 15436636262) (lf 90169349832837) (lf 90169349832837)) (node (lf 167130062766120) (lf 1135012670757371968) (lf 167130062766120) (lf 167130062766120)) (node (lf 9224371956933029675162) (lf 9445732841830971326476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 14161207443) (lf 136350717116456) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 16577036300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 8707755000186771390490) (lf 8657838161) (lf 8657838161)) (lf 17249067201)) (node (node (lf 121506572230797) (lf 94568470216732) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 17181335680) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 130855172161606) (lf 15638257833) (lf 15638257833)) (lf 3211569)) (node (node (lf 3154452519) (lf 9298023790048298139676) (lf 3154452519) (lf 3154452519)) (node (lf 22549364817) (lf 8781541966586139164680) (lf 22549364817) (lf 22549364817)) (lf 17248886993) (lf 3309929))) (node (node (node (lf 13355901063) (lf 107215270019136) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 1117002670428586030) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890863261) (lf 8117414147233648443406) (lf 123709890863261) (lf 123709890863261)) (lf 139105067180253)) (node (node (lf 14429642899) (lf 123156980039726) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 1112503466699915278) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430972003) (lf 8117414159328276348964) (lf 59930430972003) (lf 59930430972003)) (lf 3227913)) (node (node (lf 52228882915351) (lf 1026913084218572840) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912455614601) (lf 1071977669606621276) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007723) (lf 140752387571806) (lf 1007723) (lf 1007723)) (lf 3178813)) (node (node (lf 3825541157) (lf 783720904437121064) (lf 3825541157) (lf 3825541157)) (node (lf 696403) (lf 7305550241306580729868) (lf 696403) (lf 696403)) (lf 1859795) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 163834346553390) (lf 8264979106917989695528) (lf 163834346553390) (lf 163834346553390)) (node (lf 1108007568553853078) (lf 7305757406889440149516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443547829)) (node (node (lf 147336437276676) (lf 15033630816) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023591) (lf 1135023667752697940) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 8707800029585975410702) (lf 122610245099679) (lf 122610245099679)) (lf 141304358985951)) (node (node (lf 120407194820755) (lf 14228717652) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 1153019921904435236) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611172) (lf 8781641061171104284708) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326229)) (node (node (lf 1297089473536049180) (lf 1144030863786229844) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1794243) (lf 7305604282303086018568) (lf 1794243) (lf 1794243)) (node (lf 16980484269) (lf 9445732873716808532038) (lf 16980484269) (lf 16980484269)) (lf 3211601))) (node (node (node (lf 1597603) (lf 13087703092) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 9371972902526925963304) (lf 7449468943) (lf 7449468943)) (node (lf 6107586587) (lf 8781541968785162420236) (lf 6107586587) (lf 6107586587)) (lf 1121531563521933496)) (node (node (lf 9961593105864873598982) (lf 105563719991326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711688377) (lf 999897532694511624) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 108861986488346) (lf 70925010329681) (lf 70925010329681)) (lf 70927023611969)) (node (node (lf 51131384569883) (lf 126458870415456) (lf 51131384569883) (lf 51131384569883)) (node (lf 8657575997) (lf 16577691740) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266164902) (lf 8560181066288524214332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709)) (node (node (lf 10773348927598900822020) (lf 8264925057125391384604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731143) (lf 108860778528776) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 8781713142954398154832) (lf 17114718383) (lf 17114718383)) (lf 3211615))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (node (lf 20401618984) (lf 9150395804158429397038) (lf 20401618984) (lf 20401618984)) (node (lf 68725987057749) (lf 84671925010446) (lf 68725987057749) (lf 68725987057749)) (lf 16846250171)) (node (node (lf 1243022086335774724) (lf 12081004596) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 68723570860085) (lf 1044933529236733964) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474257) (lf 8191291202118238208026) (lf 141302345474257) (lf 141302345474257)) (lf 17249050817)) (node (node (lf 120956816408716) (lf 954848893110747164) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687948871) (lf 990900781685899334) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 127557308317776) (lf 136904835899593) (lf 136904835899593)) (lf 3326257)) (node (node (lf 11745435815) (lf 8265096193911231774748) (lf 11745435815) (lf 11745435815)) (node (lf 123159329734856) (lf 8707800026287440527368) (lf 123159329734856) (lf 123159329734856)) (lf 140753462165712) (lf 3309933))) (node (node (node (lf 1188972292462395396) (lf 1008913531800387648) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1098979476296319140) (lf 9298194936729743179822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344028) (lf 114358739402766) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653533)) (node (node (lf 10268885128) (lf 102266661453876) (lf 10268885128) (lf 10268885128)) (node (lf 106115557073053) (lf 1153019920428040206) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 122056797306916) (lf 64328745918501) (lf 64328745918501)) (lf 3178765)) (node (node (lf 122606218076303) (lf 123156846280800) (lf 122606218076303) (lf 122606218076303)) (node (lf 114362699792520) (lf 1062977067421630568) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040943843) (lf 130857722298476) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 7046766601) (lf 1026915284315570216) (lf 7046766601) (lf 7046766601)) (node (lf 958549) (lf 8559928838321111941132) (lf 958549) (lf 958549)) (lf 2007157) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3309953) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 9150449844055423057960) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967253) (lf 114358605185036) (lf 8120967253) (lf 8120967253)) (lf 974951)) (node (node (lf 95118293049477) (lf 86871887822876) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543157) (lf 1117019164847833190) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 8560280120191559106574) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 140203773386943)) (node (node (lf 8043618171440365453450) (lf 15436677222) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575599) (lf 1071960077420576828) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 9445804912619148918820) (lf 61029808136231) (lf 61029808136231)) (lf 3277083)) (node (node (lf 1335331) (lf 774711505353768988) (lf 1335331) (lf 1335331)) (node (lf 1053962173263921290) (lf 8781343808202534502408) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1957999) (lf 8781713137456840015942) (lf 1957999) (lf 1957999)) (lf 3342673))) (node (node (node (lf 73733) (lf 1638539) (lf 73733) (lf 73733)) (node (lf 131404458745999) (lf 9372080988917983051816) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853203) (lf 8707800028486463782924) (lf 14832853203) (lf 14832853203)) (lf 8389615675)) (node (node (lf 95668115988618) (lf 98967321215016) (lf 95668115988618) (lf 95668115988618)) (node (lf 1531963) (lf 1071955126732570632) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 127553684439066) (lf 8657838173) (lf 8657838173)) (lf 14167680482238421270592)) (node (node (lf 4093878285) (lf 126459138850916) (lf 4093878285) (lf 4093878285)) (node (lf 106115624304824) (lf 15570231400) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498665) (lf 8560280145480326545468) (lf 57731273498665) (lf 57731273498665)) (lf 3408169)) (node (node (lf 95119098552453) (lf 9297969746852769595420) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731087) (lf 127552476479496) (lf 7449731087) (lf 7449731087)) (node (lf 17248936173) (lf 8781650099156684619868) (lf 17248936173) (lf 17248936173)) (lf 3342687))) (node (node (node (lf 4764917767) (lf 117660831645782) (lf 4764917767) (lf 4764917767)) (node (lf 417811) (lf 9297996778346138517550) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 6936714440123032567822) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727732019293)) (node (node (lf 10182981059645553131524) (lf 15302230116) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11658630518499585720348) (lf 806234502782550030) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564942032) (lf 9445669799132769419290) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482770506747171569856)) (node (node (lf 1302559) (lf 94568604434462) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 1112518863621029958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835670185) (lf 122060555403356) (lf 136904835670185) (lf 136904835670185)) (lf 3522869)) (node (node (lf 15503515811) (lf 9371954881531346681884) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 8560289124092278980616) (lf 14698586323) (lf 14698586323)) (lf 2007267) (lf 3244399))) (node (node (node (lf 145138219294724) (lf 1026943873429831776) (lf 145138219294724) (lf 145138219294724)) (node (lf 1515699) (lf 9150449853951027707962) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 129751902421006) (lf 1826911) (lf 1826911)) (lf 139104664395965)) (node (node (lf 12349284488) (lf 126455917625396) (lf 12349284488) (lf 12349284488)) (node (lf 139100905971885) (lf 936847139119169562) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604255219359170596) (lf 140748495257636) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3293453)) (node (node (lf 855771350710796430) (lf 864786796167823406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127557309112456) (lf 1112519965682810988) (lf 127557309112456) (lf 127557309112456)) (node (lf 1639378441399517284) (lf 8191291226307494019142) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3227975)) (node (node (lf 101716168319113) (lf 7084333443002902364200) (lf 101716168319113) (lf 101716168319113)) (node (lf 134155184283858) (lf 7674539165976971395084) (lf 134155184283858) (lf 134155184283858)) (lf 8121131061) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 9297942731852075089960) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376054855) (lf 90169349013516) (lf 6376054855) (lf 6376054855)) (lf 7852564533)) (node (node (lf 7379454317793297612932) (lf 11678187566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564851) (lf 9150593972437638709312) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 8191246159524894654478) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513899808129212)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401632412) (lf 846775147242684452) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 8781541981979301953572) (lf 134706081112293) (lf 134706081112293)) (lf 3260687)) (node (node (lf 8191210140077751713934) (lf 117661167190102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876611) (lf 7674476113383164837896) (lf 876611) (lf 876611)) (node (lf 16980484331) (lf 8191345269503022563398) (lf 16980484331) (lf 16980484331)) (lf 3195211))) (node (node (node (lf 1204359) (lf 11275427880) (lf 1204359) (lf 1204359)) (node (lf 129754989961356) (lf 1026930677478359080) (lf 129754989961356) (lf 129754989961356)) (node (lf 6376104027) (lf 130851279847436) (lf 6376104027) (lf 6376104027)) (lf 2023639)) (node (node (lf 918828892453707914) (lf 13423050780) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639529) (lf 9127223304) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 90170288537626) (lf 6510338141) (lf 6510338141)) (lf 9408965512754617893054)) (node (node (lf 4093878299) (lf 136353669906516) (lf 4093878299) (lf 4093878299)) (node (lf 17114325179) (lf 13959299123) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 127555966140476) (lf 131407277777063) (lf 131407277777063)) (lf 3244321)) (node (node (lf 15235063971) (lf 8486258964412544385052) (lf 15235063971) (lf 15235063971)) (node (lf 14832738445) (lf 8781388844198808289288) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538449985582) (lf 8707854109065387671632) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178845))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 1135006073687605300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070875) (lf 9445723834631716569100) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 679955) (lf 123156577386536) (lf 679955) (lf 679955)) (node (lf 1126004373065261234) (lf 9395658764) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838161) (lf 8117459189826991996954) (lf 8657838161) (lf 8657838161)) (lf 17249067257)) (node (node (lf 6241624093) (lf 139654620758136) (lf 6241624093) (lf 6241624093)) (node (lf 1597507) (lf 16577822828) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 122059079008326) (lf 15638257893) (lf 15638257893)) (lf 3309867)) (node (node (lf 8412526037914533249156) (lf 8265006121918684200988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 22549241934) (lf 8117459179931387346952) (lf 22549241934) (lf 22549241934)) (lf 17248919785) (lf 3408231))) (node (node (node (lf 10134610055) (lf 783713205909569566) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 1008916279371497518) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 9445471634152094990350) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093)) (node (node (lf 10268893319) (lf 105564793733166) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187741) (lf 891790799531458574) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 9445804907121590779930) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 6375596055) (lf 1134993977717522462) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 1062963873282097232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893035) (lf 127558247841886) (lf 893035) (lf 893035)) (lf 3359035)) (node (node (lf 1384489) (lf 783720903766032414) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 9445804897225986129928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056419) (lf 3482023)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 7181131823) (lf 9297969753449839362088) (lf 7181131823) (lf 7181131823)) (node (lf 1108007568553951430) (lf 8707601870102859120652) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712114357)) (node (node (lf 1171595) (lf 1638552) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 9372062987713613070400) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 9445624756539425865742) (lf 140202833862875) (lf 140202833862875)) (lf 70927023726687)) (node (node (lf 87421711769747) (lf 136352327729216) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592287) (lf 990882085961695268) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041039229092) (lf 9445669804630327558180) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195157)) (node (node (lf 6510092317) (lf 1026937273474383956) (lf 6510092317) (lf 6510092317)) (node (lf 1794253) (lf 8559928836122088685576) (lf 1794253) (lf 1794253)) (node (lf 15906676941) (lf 9445723866517553774662) (lf 15906676941) (lf 15906676941)) (lf 3342667))) (node (node (node (lf 1335435) (lf 11678081070) (lf 1335435) (lf 1335435)) (node (lf 385039) (lf 9150593959243499175976) (lf 385039) (lf 385039)) (node (lf 6376087635) (lf 8191246158425383026700) (lf 6376087635) (lf 6376087635)) (lf 1153058410315284712)) (node (node (lf 1216014782356905990) (lf 138548935098396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711622837) (lf 891811141637423112) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 103364428267546) (lf 6510338129) (lf 6510338129)) (lf 70927023841345)) (node (node (lf 6241361947) (lf 136353804124246) (lf 6241361947) (lf 6241361947)) (node (lf 1581121) (lf 14764703795) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 7674737350748855124028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178789)) (node (node (lf 55528088969221) (lf 109962706780188) (lf 55528088969221) (lf 55528088969221)) (node (lf 7449747535) (lf 8117414143935113560072) (lf 7449747535) (lf 7449747535)) (node (lf 16040943791) (lf 8781650092559614853200) (lf 16040943791) (lf 16040943791)) (lf 3293533))) (node (node (node (lf 1105927) (lf 16644137080) (lf 1105927) (lf 1105927)) (node (lf 20401471528) (lf 123158725492832) (lf 20401471528) (lf 20401471528)) (node (lf 1810525) (lf 8707908114877520871436) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 891811141905858572) (lf 1548349) (lf 1548349)) (node (lf 123710025212113) (lf 8781541976481743814682) (lf 123710025212113) (lf 123710025212113)) (lf 17249050873)) (node (node (lf 121508719730843) (lf 783712107270357020) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 17181892736) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 140750776959046) (lf 16712016101) (lf 16712016101)) (lf 3244337)) (node (node (lf 6912548903) (lf 954873082634993692) (lf 6912548903) (lf 6912548903)) (node (lf 14027432137) (lf 9445624753240890982408) (lf 14027432137) (lf 14027432137)) (lf 140753462198504) (lf 3178861))) (node (node (node (lf 13356032135) (lf 13423181963) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460773) (lf 8265096203806836424750) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218653) (lf 8560136005003482988558) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180221)) (node (node (lf 10671546503) (lf 126455514972206) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138605) (lf 1044933529370951694) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520101) (lf 108862657576996) (lf 59930162520101) (lf 59930162520101)) (lf 3260681)) (node (node (lf 52228882915343) (lf 95669055586350) (lf 52228882915343) (lf 52228882915343)) (node (lf 128106595147913) (lf 1062971569863491678) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 129757942218856) (lf 16040960235) (lf 16040960235)) (lf 3195197)) (node (node (lf 2751766537) (lf 837764099965665320) (lf 2751766537) (lf 2751766537)) (node (lf 6241820755) (lf 7674485122781442850828) (lf 6241820755) (lf 6241820755)) (lf 1859763) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 163834346553378) (lf 9297996775047603634216) (lf 163834346553378) (lf 163834346553378)) (node (lf 6510272597) (lf 8117414146134136815628) (lf 6510272597) (lf 6510272597)) (lf 16443416757)) (node (node (lf 17985282052) (lf 16644243576) (lf 17985282052) (lf 17985282052)) (node (lf 2023575) (lf 1135030264822464608) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 8781587005880947834894) (lf 140202699612319) (lf 140202699612319)) (lf 141304358887647)) (node (node (lf 6862900449933387776138) (lf 14362935382) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 12617932860) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 9445723847825856102436) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 1297089473536049180) (lf 1008923974476496982) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1925339) (lf 7674539163777948139528) (lf 1925339) (lf 1925339)) (node (lf 15906480301) (lf 8707908146763358076998) (lf 15906480301) (lf 15906480301)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 13087752250) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154436111) (lf 9371981909726180720680) (lf 3154436111) (lf 3154436111)) (node (lf 8255135771) (lf 9445624755439914237964) (lf 8255135771) (lf 8255135771)) (lf 1153058410315186360)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524441) (lf 1044933528968298504) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 114359544709146) (lf 6510338129) (lf 6510338129)) (lf 70926889590849)) (node (node (lf 237581) (lf 136354475212896) (lf 237581) (lf 237581)) (node (lf 532537) (lf 14899634270) (lf 532537) (lf 532537)) (node (lf 9076870067985174806694) (lf 8707755018878469062716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861)) (node (node (lf 95119098552483) (lf 6862999529118679597084) (lf 95119098552483) (lf 95119098552483)) (node (lf 5302181903) (lf 114358336749576) (lf 5302181903) (lf 5302181903)) (node (lf 131407411994799) (lf 9445795929609149972560) (lf 131407411994799) (lf 131407411994799)) (lf 3244383))) (node (node (node (lf 1543626759) (lf 17047249022) (lf 1543626759) (lf 1543626759)) (node (lf 434227) (lf 9297969756748374245422) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 7305604285601620901902) (lf 53332555767837) (lf 53332555767837)) (lf 16846119099)) (node (node (lf 1243039678521819140) (lf 12886310976) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 68723570860061) (lf 1062947927746248716) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 8560226083593100328986) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249018081)) (node (node (lf 120958896808090) (lf 963856092365504540) (lf 120958896808090) (lf 120958896808090)) (node (lf 12027736550504854511682) (lf 1112510067527876678) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016073) (lf 129756331606096) (lf 16712016073) (lf 16712016073)) (lf 3375413)) (node (node (lf 11342766215) (lf 8412724189696705167388) (lf 11342766215) (lf 11342766215)) (node (lf 6107619411) (lf 8191345235418162102280) (lf 6107619411) (lf 6107619411)) (lf 140753327947984) (lf 3342701))) (node (node (node (lf 145136138895364) (lf 1135014321366990912) (lf 145136138895364) (lf 145136138895364)) (node (lf 1098981675319574692) (lf 9298276001523035996206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9298167940976811278492) (lf 120955809267726) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224522429)) (node (node (lf 12349284502) (lf 105565196386356) (lf 12349284502) (lf 12349284502)) (node (lf 139101174472877) (lf 1153057303823384590) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418583777378) (lf 127554355527716) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3195149)) (node (node (lf 122608365592731) (lf 136350985814136) (lf 122608365592731) (lf 122608365592731)) (node (lf 1044949476249747592) (lf 1071984266676387944) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 140753327095916) (lf 16846282987) (lf 16846282987)) (lf 3547567)) (node (node (lf 89464347826474012186542088) (lf 1144008874627416104) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 134155184283858) (lf 9445372553860781031436) (lf 134155184283858) (lf 134155184283858)) (lf 8389599349) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 1245323) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 9298023796645367906344) (lf 130304812884109) (lf 130304812884109)) (node (lf 189122443133012) (lf 120955675049996) (lf 189122443133012) (lf 189122443133012)) (lf 974935)) (node (node (lf 112711552966797) (lf 92369446043676) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 806221308240166920) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 8707854072781503954958) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099734106334)) (node (node (lf 8043618172539877081226) (lf 16644636792) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 13288128563) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 108864268189756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293467)) (node (node (lf 303139) (lf 6862945485923151052828) (lf 303139) (lf 303139)) (node (lf 14832771277) (lf 6936714436824497684488) (lf 14832771277) (lf 14832771277)) (node (lf 69826438324327) (lf 9445795924111591833670) (lf 69826438324327) (lf 69826438324327)) (lf 3195219))) (node (node (node (lf 2483101701) (lf 1638595) (lf 2483101701) (lf 2483101701)) (node (lf 104465350049934) (lf 109962841129006) (lf 104465350049934) (lf 104465350049934)) (node (lf 16846135515) (lf 8781587004781436207116) (lf 16846135515) (lf 16846135515)) (lf 8523833435)) (node (node (lf 783713206178758790) (lf 102265856147496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094124059) (lf 1153019920025387016) (lf 4094124059) (lf 4094124059)) (node (lf 794717) (lf 129752707727386) (lf 794717) (lf 794717)) (lf 14167680482238152835136)) (node (node (lf 6241361933) (lf 136354743648356) (lf 6241361933) (lf 6241361933)) (node (lf 1153027620231151800) (lf 16577790056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500754985) (lf 8781641074365243818044) (lf 66527500754985) (lf 66527500754985)) (lf 3457321)) (node (node (lf 99517413499013) (lf 7084387479601361141788) (lf 99517413499013) (lf 99517413499013)) (node (lf 100949364644900102929432590) (lf 129751499767816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960209) (lf 9445732885811436437596) (lf 16040960209) (lf 16040960209)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 123158389784672) (lf 9597689991) (lf 9597689991)) (node (lf 1482931) (lf 8265006131814288850990) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 90169483231246) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889492573)) (node (node (lf 1243039680132513796) (lf 15436447846) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 11658900736126696767516) (lf 846775145766289422) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140752589668560) (lf 8560280126788628873242) (lf 140752589668560) (lf 140752589668560)) (lf 3162371)) (node (node (lf 2080595991) (lf 783713206781984798) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044231) (lf 1071965574978715718) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 127558113624156) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 11745419399) (lf 8486529180390187106332) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 9445732839631948070920) (lf 14295916691) (lf 14295916691)) (lf 2007251) (lf 3260783))) (node (node (node (lf 110512261243017) (lf 10470227996) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564857) (lf 9371810782835944980538) (lf 1564857) (lf 1564857)) (node (lf 69825364451415) (lf 130851414065166) (lf 69825364451415) (lf 69825364451415)) (lf 139104127525053)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (node (lf 139100905971869) (lf 1044933530176258074) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418583777316) (lf 7674737337554715590692) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3326221)) (node (node (lf 999886538786652302) (lf 954865385785163834) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 647235) (lf 1153051258992459884) (lf 647235) (lf 647235)) (node (lf 200118431989860) (lf 8560226107782356140102) (lf 200118431989860) (lf 200118431989860)) (lf 3260743)) (node (node (lf 128105521160357) (lf 8264925063722461151272) (lf 128105521160357) (lf 128105521160357)) (node (lf 16376365269) (lf 8191048000041778364428) (lf 16376365269) (lf 16376365269)) (lf 8389566565) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 1044936279962468488) (lf 9371729708147047514152) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5839052823) (lf 7305649320498383061004) (lf 5839052823) (lf 5839052823)) (lf 16980582645)) (node (node (lf 900812294652502150) (lf 12080840756) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466535) (lf 9298167925027583557696) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 8560181040999756775438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9335178535360133824700)) (node (node (lf 10404369013426501156891) (lf 117660629778496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298010295745849426076) (lf 12013830180) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132901) (lf 9445624768634053771300) (lf 130307766132901) (lf 130307766132901)) (lf 3293455)) (node (node (lf 4362330141) (lf 136352864862328) (lf 4362330141) (lf 4362330141)) (node (lf 876635) (lf 78074452492296) (lf 876635) (lf 876635)) (node (lf 15906726061) (lf 8560280150977884684358) (lf 15906726061) (lf 15906726061)) (lf 3244363))) (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1035937876733116456) (lf 1433647) (lf 1433647)) (node (lf 6241869907) (lf 140746884644876) (lf 6241869907) (lf 6241869907)) (lf 8121131113)) (node (node (lf 7527046286980775231620) (lf 116558702215196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 12013600776) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 7305649328194964455450) (lf 53332690051153) (lf 53332690051153)) (lf 2105473)) (node (node (lf 6241361947) (lf 138552693194836) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 13960110160) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 129754989428796) (lf 128108608413863) (lf 128108608413863)) (lf 3277089)) (node (node (lf 1017911383462019235) (lf 9150341751067296202780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15906480269) (lf 9445471630853560107016) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538181550126) (lf 8781641085360360095824) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3195229))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (node (lf 4362461225) (lf 864793394579767354) (lf 4362461225) (lf 4362461225)) (node (lf 14698569883) (lf 8560289126291302236172) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 12013633548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794705) (lf 8191246166121964421146) (lf 794705) (lf 794705)) (lf 141304358969537)) (node (node (lf 51131384569869) (lf 139654889193596) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 15973376110) (lf 581699) (lf 581699)) (node (lf 128108608659657) (lf 127556637229126) (lf 128108608659657) (lf 128108608659657)) (lf 3326251)) (node (node (lf 8412526040113556504708) (lf 8486367050803601473564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 184724396580942) (lf 8191246156226359771144) (lf 184724396580942) (lf 184724396580942)) (lf 15906709713) (lf 3424615))) (node (node (node (lf 11208351879) (lf 109961767116830) (lf 11208351879) (lf 11208351879)) (node (lf 4094074917) (lf 1026930677881012270) (lf 4094074917) (lf 4094074917)) (node (lf 123709890977949) (lf 103363622961166) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419772)) (node (node (lf 14429659287) (lf 13423198254) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 1112497969141694478) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 103365099356196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178761)) (node (node (lf 4228112399) (lf 783718704340123688) (lf 4228112399) (lf 4228112399)) (node (lf 1035945575395639430) (lf 1153057308252569680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909419) (lf 129757271130206) (lf 909419) (lf 909419)) (lf 3391803)) (node (node (lf 2751782921) (lf 8265006123018195828766) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 5682236762817187397644) (lf 1744981) (lf 1744981)) (lf 2056403) (lf 3359091)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 163831125229602) (lf 7084387486198430908456) (lf 163831125229602) (lf 163831125229602)) (node (lf 1108007568553951382) (lf 9445471633052583362572) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549845)) (node (node (lf 1269899) (lf 14228324436) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 9372081002112122585152) (lf 2023615) (lf 2023615)) (node (lf 123710025195679) (lf 8117504219226196017166) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711704186634747966)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523358271) (lf 1062947929356861476) (lf 8523358271) (lf 8523358271)) (node (lf 1062977070778040484) (lf 8191345250811324891172) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227925)) (node (node (lf 158333969612828) (lf 1117009266021957716) (lf 158333969612828) (lf 158333969612828)) (node (lf 1925325) (lf 6051225685288554807304) (lf 1925325) (lf 1925325)) (node (lf 15906676909) (lf 8707863110767084290118) (lf 15906676909) (lf 15906676909)) (lf 3440975))) (node (node (node (lf 1335443) (lf 11677491246) (lf 1335443) (lf 1335443)) (node (lf 909359) (lf 9298167911833444024360) (lf 909359) (lf 909359)) (node (lf 8255168603) (lf 8560181039900245147660) (lf 8255168603) (lf 8255168603)) (lf 9445854497302812360888)) (node (node (lf 1216014783430647814) (lf 139648446742556) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12953526441) (lf 936847137911209992) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 7305757414586021543962) (lf 8657838175) (lf 8657838175)) (lf 70927023808609)) (node (node (lf 33537051025421) (lf 138552827412566) (lf 33537051025421) (lf 33537051025421)) (node (lf 532543) (lf 14765416540) (lf 532543) (lf 532543)) (node (lf 9076870068535266394278) (lf 8117459208518689669180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195173)) (node (node (lf 10773132748219717271556) (lf 954857689472204828) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436465167) (lf 8560136001704948105224) (lf 5436465167) (lf 5436465167)) (node (lf 17114718439) (lf 9445732879214366670928) (lf 17114718439) (lf 17114718439)) (lf 3342685))) (node (node (node (lf 1006706695) (lf 16644595832) (lf 1006706695) (lf 1006706695)) (node (lf 20401618990) (lf 6862999539014284247086) (lf 20401618990) (lf 20401618990)) (node (lf 68725718605909) (lf 9445804899425009385484) (lf 68725718605909) (lf 68725718605909)) (lf 17114816731)) (node (node (lf 945853788618670227) (lf 139649252048936) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738222026805) (lf 990890333708189708) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490653) (lf 9445624763136495632410) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751809)) (node (node (lf 121508719730829) (lf 864776900563173404) (lf 121508719730829) (lf 121508719730829)) (node (lf 1859779) (lf 936857586157355078) (lf 1859779) (lf 1859779)) (node (lf 15638241481) (lf 120960238452816) (lf 15638241481) (lf 15638241481)) (lf 3260721)) (node (node (lf 6912598055) (lf 1008916278163537948) (lf 6912598055) (lf 6912598055)) (node (lf 15101206733) (lf 8117504215927661133832) (lf 15101206733) (lf 15101206733)) (lf 130857723298000) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 109962840858670) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846777897163571364) (lf 9150593962542034059310) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298167940976811344076) (lf 8781496933888400261134) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139105067049149)) (node (node (lf 14429708439) (lf 136351119769646) (lf 14429708439) (lf 14429708439)) (node (lf 106115557138589) (lf 1062947927880466446) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745951333) (lf 114360215797796) (lf 64328745951333) (lf 64328745951333)) (lf 3293449)) (node (node (lf 87421577519247) (lf 13423181976) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107132035209) (lf 1071978769118249054) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726115) (lf 130857453863016) (lf 15906726115) (lf 15906726115)) (lf 3277117)) (node (node (lf 7046766629) (lf 109962706878504) (lf 7046766629) (lf 7046766629)) (node (lf 7852499029) (lf 8117206980551277395980) (lf 7852499029) (lf 7852499029)) (lf 1728691) (lf 3506547)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211649) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103915460010125) (lf 900825489865179176) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885333) (lf 8781496932788888633356) (lf 8120885333) (lf 8120885333)) (lf 991351)) (node (node (lf 17985404941) (lf 16912679036) (lf 17985404941) (lf 17985404941)) (node (lf 9076653869361316282518) (lf 1035953272043389028) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 9445669792535699652622) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 8043492070650799079562) (lf 15034024032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 891816092325429308) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 8781650068370359042084) (lf 61029942616135) (lf 61029942616135)) (lf 3195163)) (node (node (lf 158336117375006) (lf 1117010365533585494) (lf 158336117375006) (lf 158336117375006)) (node (lf 1794187) (lf 8191047997842755108872) (lf 1794187) (lf 1794187)) (node (lf 139104127393965) (lf 8781695123058330501190) (lf 139104127393965) (lf 139104127393965)) (lf 3260753))) (node (node (node (lf 1089541) (lf 12886040640) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 9298275998224501112872) (lf 7449468943) (lf 7449468943)) (node (lf 104576584825608357357961242) (lf 8117504218126684389388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8523849851)) (node (node (lf 86871016292486) (lf 11544100904) (lf 86871016292486) (lf 86871016292486)) (node (lf 16711622825) (lf 1112516660436992008) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 120956614574106) (lf 8657838175) (lf 8657838175)) (lf 70926889394241)) (node (node (lf 499741) (lf 138553498501216) (lf 499741) (lf 499741)) (node (lf 1056833) (lf 15570108467) (lf 1056833) (lf 1056833)) (node (lf 1908841) (lf 8781541995173441486908) (lf 1908841) (lf 1908841)) (lf 3326245)) (node (node (lf 99517413499043) (lf 7084360458003596869660) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 120955406614536) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 9445804936808404729936) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277151))) (node (node (node (lf 2617368583) (lf 13423018123) (lf 2617368583) (lf 2617368583)) (node (lf 483379) (lf 7084387489496965791790) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 7674539167076483022862) (lf 68725987057693) (lf 68725987057693)) (lf 9372081034554964132026)) (node (node (lf 1243039680132513810) (lf 1638572) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 68723839311925) (lf 1071955127001006092) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095056) (lf 8707800036183045177370) (lf 123709958095056) (lf 123709958095056)) (lf 17249018049)) (node (node (lf 990895282651873420) (lf 1008892088639291420) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027664488512300269574) (lf 1044943977214443590) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016041) (lf 130855843250256) (lf 16712016041) (lf 16712016041)) (lf 3391797)) (node (node (lf 15503532199) (lf 9150593952646429409308) (lf 15503532199) (lf 15503532199)) (node (lf 102157552558725185994768402) (lf 8560280116893024223240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 111830139851395718072385586) (lf 3162479))) (node (node (node (lf 1188972292462395396) (lf 116561655914580) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 466983) (lf 9150449850652492824628) (lf 466983) (lf 466983)) (node (lf 9298154428528259072156) (lf 122055320911886) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527069)) (node (node (lf 101165338640520) (lf 13423247412) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472861) (lf 12013748250) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280612) (lf 129753378816036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244301)) (node (node (lf 122606218043535) (lf 138550009069692) (lf 122606218043535) (lf 122606218043535)) (node (lf 127556839325832) (lf 1153049059969204328) (lf 127556839325832) (lf 127556839325832)) (node (lf 1126030764565946594) (lf 140753461313646) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162439)) (node (node (lf 92919941079177) (lf 6641611585233067819048) (lf 92919941079177) (lf 92919941079177)) (node (lf 14765695186) (lf 84671790792716) (lf 14765695186) (lf 14765695186)) (lf 8121131109) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 1597592) (lf 1335429) (lf 1335429)) (node (lf 103365704188044) (lf 9371810772940340330536) (lf 103365704188044) (lf 103365704188044)) (node (lf 189124053827670) (lf 122055186694156) (lf 189124053827670) (lf 189124053827670)) (lf 2040055)) (node (node (lf 774704907278172292) (lf 95667980976156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639541) (lf 806222407751811080) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446814) (lf 9445723835731228196878) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881521099734106302)) (node (node (lf 1286173) (lf 16913072252) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 13289021510) (lf 17114341567) (lf 17114341567)) (node (lf 108203214755541699262988326) (lf 114361826410556) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326235)) (node (node (lf 319523) (lf 900812294920142876) (lf 319523) (lf 319523)) (node (lf 15906513101) (lf 90169080578056) (lf 15906513101) (lf 15906513101)) (node (lf 69826438291535) (lf 9445804931310846591046) (lf 69826438291535) (lf 69826438291535)) (lf 3227993))) (node (node (node (lf 106501) (lf 14228676692) (lf 106501) (lf 106501)) (node (lf 130854635823270) (lf 1035923583350390830) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853147) (lf 9445669791436188024844) (lf 14832853147) (lf 14832853147)) (lf 8523833403)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 806222408020246540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313297) (lf 130852219371546) (lf 70925010313297) (lf 70925010313297)) (lf 14167680481138641207360)) (node (node (lf 6241624093) (lf 136354877866086) (lf 6241624093) (lf 6241624093)) (node (lf 140750441922748) (lf 15838576691) (lf 140750441922748) (lf 140750441922748)) (node (lf 66527500738601) (lf 8781695117560772362300) (lf 66527500738601) (lf 66527500738601)) (lf 3522857)) (node (node (lf 6641602578041397330052) (lf 9297996768450533867548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 130851011411976) (lf 1712209) (lf 1712209)) (node (lf 17248936169) (lf 8707908158857985982556) (lf 17248936169) (lf 17248936169)) (lf 3375461))) (node (node (node (lf 10134560903) (lf 136352529318008) (lf 10134560903) (lf 10134560903)) (node (lf 1532083) (lf 8486367060699206123566) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 7305649321597894688782) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889492541)) (node (node (lf 2080563219) (lf 16644407416) (lf 2080563219) (lf 2080563219)) (node (lf 11658900736126696718364) (lf 12013649934) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140752589652176) (lf 8781641055673546145818) (lf 140752589652176) (lf 140752589652176)) (lf 3195139)) (node (node (lf 2080595983) (lf 109961767223326) (lf 2080595983) (lf 2080595983)) (node (lf 1035945575462789314) (lf 999913478498795600) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 129757136912476) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 15503581351) (lf 9150611967044938924060) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 8781695088973470040072) (lf 14698602707) (lf 14698602707)) (lf 2007219) (lf 3285391))) (node (node (node (lf 756688309476966532) (lf 10604445726) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515687) (lf 1008916280579457088) (lf 1515687) (lf 1515687)) (node (lf 69825364451359) (lf 140747018862606) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513900345131228)) (node (node (lf 50031738724379) (lf 105565599039546) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100905906333) (lf 1062947928685772826) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132963) (lf 8117459195324550135844) (lf 130307766132963) (lf 130307766132963)) (lf 3162383)) (node (node (lf 999903581552459926) (lf 954868684320047168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 745551) (lf 1153052358504087662) (lf 745551) (lf 745551)) (node (lf 200119438647402) (lf 8707800060372300988486) (lf 200119438647402) (lf 200119438647402)) (lf 3293511)) (node (node (lf 128104447385737) (lf 8412499016312405999656) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 8559982881516640485388) (lf 1761367) (lf 1761367)) (lf 8389566549) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 1044936279962452104) (lf 6862999535715749363752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122609976631495) (lf 7674584201973245181964) (lf 122609976631495) (lf 122609976631495)) (lf 16712114405)) (node (node (lf 900812294652502148) (lf 12483493946) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466519) (lf 9298194946625347829824) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 8707754993589701623822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872510601273245884)) (node (node (lf 10404369013426366930962) (lf 123158187999296) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808193998979228) (lf 891811143516471332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079461) (lf 8117504231320823922724) (lf 134706081079461) (lf 134706081079461)) (lf 3326223)) (node (node (lf 6509813789) (lf 963886878691082324) (lf 6509813789) (lf 6509813789)) (node (lf 1486246157188972610) (lf 7305550239107557474312) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639725) (lf 8707854103567829532742) (lf 139104127639725) (lf 139104127639725)) (lf 3260747))) (node (node (node (lf 1597575) (lf 1409163) (lf 1597575) (lf 1597575)) (node (lf 385063) (lf 1117002670025932840) (lf 385063) (lf 385063)) (node (lf 8255152219) (lf 7674737324360576057356) (lf 8255152219) (lf 8255152219)) (lf 8658034793)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 9127780360) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 7674584209669826576410) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401)) (node (node (lf 1946378253) (lf 123159664394326) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 13959618640) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 130854501072956) (lf 131407143526599) (lf 131407143526599)) (lf 3293473)) (node (node (lf 1351717) (lf 783720903631814684) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 103363220307976) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 9445723872015111913552) (lf 16040943847) (lf 16040943847)) (lf 3244381))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (node (lf 167130062766120) (lf 1135009372222488634) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846119067) (lf 8781650055176219508748) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 9396215820) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1056865) (lf 8560181047596826542106) (lf 1056865) (lf 1056865)) (lf 17249067233)) (node (node (lf 103914386186381) (lf 711654513232298012) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 15972884590) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 129755660517446) (lf 15638257865) (lf 15638257865)) (lf 3178801)) (node (node (lf 8412526040113757855876) (lf 9150449837458353291292) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 184724396580942) (lf 8707754990291166740488) (lf 184724396580942) (lf 184724396580942)) (lf 17248919761) (lf 3457383))) (node (node (node (lf 13355835527) (lf 1008913530189774888) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 1035937877135769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218709) (lf 7305757407988951777294) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658288700)) (node (node (lf 10671546515) (lf 116559910174766) (lf 10671546515) (lf 10671546515)) (node (lf 103916399599773) (lf 936847138313863182) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 7305757420083579682852) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 6375596047) (lf 954855490180513832) (lf 6375596047) (lf 6375596047)) (node (lf 128107132035271) (lf 1044956071842349148) (lf 128107132035271) (lf 128107132035271)) (node (lf 876643) (lf 130856782774366) (lf 876643) (lf 876643)) (lf 3522875)) (node (node (lf 7046766631) (lf 8265096195010743402526) (lf 7046766631) (lf 7046766631)) (node (lf 6241820755) (lf 78074720927756) (lf 6241820755) (lf 6241820755)) (lf 2056371) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 163834346455074) (lf 900822191330246696) (lf 163834346455074) (lf 163834346455074)) (node (lf 1108003719927611542) (lf 103363488743436) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549813)) (node (node (lf 1155085) (lf 14362542166) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 1008922878186094676) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 8191291195521168441358) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 1071955128611618852) (lf 4228341807) (lf 4228341807)) (node (lf 1099005867797004452) (lf 8707854084876131860516) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3277077)) (node (node (lf 158336117096476) (lf 1135023664531472468) (lf 158336117096476) (lf 158336117096476)) (node (lf 1679499) (lf 84671522357256) (lf 1679499) (lf 1679499)) (node (lf 16980484301) (lf 8781650087062056714310) (lf 16980484301) (lf 16980484301)) (lf 3178833))) (node (node (node (lf 1597587) (lf 13087653934) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 9371954888128416448552) (lf 7449468967) (lf 7449468967)) (node (lf 6376087579) (lf 8707754992490189996044) (lf 6376087579) (lf 6376087579)) (lf 1153058410315284664)) (node (node (lf 1216014783430770703) (lf 95668115193886) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953526425) (lf 990890333439754248) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 8781496940485470027802) (lf 794719) (lf 794719)) (lf 70927023808577)) (node (node (lf 51129237069837) (lf 125359358771296) (lf 51129237069837) (lf 51129237069837)) (node (lf 532541) (lf 14764925020) (lf 532541) (lf 532541)) (node (lf 9076843046387410583718) (lf 8191246184813662093372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227941)) (node (node (lf 10773348921001831055364) (lf 7822203199355556839452) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6375989319) (lf 8781496930589865377800) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 8707908152260916215888) (lf 16040911023) (lf 16040911023)) (lf 3162463))) (node (node (node (lf 1543577607) (lf 16912572540) (lf 1543577607) (lf 1543577607)) (node (lf 167130062766120) (lf 7084360467899201519662) (lf 167130062766120) (lf 167130062766120)) (node (lf 68725718605853) (lf 6936669404126758780942) (lf 68725718605853) (lf 68725718605853)) (lf 17114816699)) (node (node (lf 5704687645) (lf 11678351406) (lf 5704687645) (lf 5704687645)) (node (lf 68723839311931) (lf 999897532962947084) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490641) (lf 8117504225823265783834) (lf 141302345490641) (lf 141302345490641)) (lf 17249050849)) (node (node (lf 103364630364300) (lf 109961633005596) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 1112503470458011718) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 122059750096976) (lf 15638241449) (lf 15638241449)) (lf 3309873)) (node (node (lf 11342766243) (lf 1135017067730141212) (lf 11342766243) (lf 11342766243)) (node (lf 15101206729) (lf 8191291192222633558024) (lf 15101206729) (lf 15101206729)) (lf 140753462198480) (lf 3260781))) (node (node (node (lf 1122313) (lf 1008913530995081268) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925874) (lf 9150620984139798331438) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8265136760400524181660) (lf 108861181181966) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719069)) (node (node (lf 14429642887) (lf 139649654702126) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472885) (lf 1071955127135223822) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971941) (lf 120957285662756) (lf 59930430971941) (lf 59930430971941)) (lf 3326217)) (node (node (lf 105014032031887) (lf 116559776514132) (lf 105014032031887) (lf 105014032031887)) (node (lf 127557309112518) (lf 1153057309192093790) (lf 127557309112518) (lf 127557309112518)) (node (lf 16846266603) (lf 140753058660456) (lf 16846266603) (lf 16846266603)) (lf 3309885)) (node (node (lf 57727112224777) (lf 1008900885806055464) (lf 57727112224777) (lf 57727112224777)) (node (lf 761941) (lf 8190993956846249820172) (lf 761941) (lf 761941)) (lf 9224480056518695862450) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 3277185) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 8265006128515753967656) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967255) (lf 108861046964236) (lf 8120967255) (lf 8120967255)) (lf 1040503)) (node (node (lf 147336437276676) (lf 17046896766) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515577) (lf 1117018065336205412) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 8191345238716696985614) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140204578824415)) (node (node (lf 8043618172539944263818) (lf 15302459492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 1044938479656304700) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 9445732855025110859812) (lf 61029808365639) (lf 61029808365639)) (lf 3244315)) (node (node (lf 158336117375004) (lf 1117015863091724384) (lf 158336117375004) (lf 158336117375004)) (node (lf 1925259) (lf 8559982879317617229832) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 9445777909713082318918) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293521))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 9372062974519473537064) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 8191291194421656813580) (lf 14967087323) (lf 14967087323)) (lf 8389615707)) (node (node (lf 95667109314694) (lf 95668786282536) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622809) (lf 1062947927477813256) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 122056126218266) (lf 6510321745) (lf 6510321745)) (lf 70926620958785)) (node (node (lf 761885) (lf 139653010145376) (lf 761885) (lf 761885)) (node (lf 141300197728441) (lf 15570722920) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500755045) (lf 9445624781828193304636) (lf 66527500755045) (lf 66527500755045)) (lf 3375401)) (node (node (lf 99517413531813) (lf 7896017197248293535772) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989263) (lf 122054918258696) (lf 6375989263) (lf 6375989263)) (node (lf 16040960233) (lf 8560289170271767347292) (lf 16040960233) (lf 16040960233)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 116561320018004) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 9150422825756193669166) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 8191048001141289992206) (lf 68725718556701) (lf 68725718556701)) (lf 2072701)) (node (node (lf 1243039680132431876) (lf 15033794656) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 68723839311901) (lf 1153019920293822476) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668572) (lf 8781587012478017601562) (lf 140752589668572) (lf 140752589668572)) (lf 17248821441)) (node (node (lf 120958896808076) (lf 1116978479696379932) (lf 120958896808076) (lf 120958896808076)) (node (lf 12027736546106338197510) (lf 1062958375723958342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638012073) (lf 140751448047696) (lf 15638012073) (lf 15638012073)) (lf 3473717)) (node (node (lf 11745419427) (lf 9298167905236374257692) (lf 11745419427) (lf 11745419427)) (node (lf 14430150867) (lf 9445723832432693313544) (lf 14430150867) (lf 14430150867)) (lf 2056437) (lf 3211631))) (node (node (node (lf 1188972292462395396) (lf 117661167542358) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123072213014) (lf 9371810779537410097204) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976408625308) (lf 127552879132686) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664527037)) (node (node (lf 101165338640520) (lf 117659824472116) (lf 101165338640520) (lf 101165338640520)) (node (lf 103915996946589) (lf 891811142845382682) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134568226422340206628) (lf 130852890460196) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3260685)) (node (node (lf 122608365592719) (lf 139649520697470) (lf 122608365592719) (lf 122608365592719)) (node (lf 1044949476249747592) (lf 1071986465699643500) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 8117504250012521594950) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 128104447402149) (lf 6862972514117985091624) (lf 128104447402149) (lf 128104447402149)) (node (lf 16376307922) (lf 7305604284502109274124) (lf 16376307922) (lf 16376307922)) (lf 8121131093) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 10470121500) (lf 1597573) (lf 1597573)) (node (lf 129754989961380) (lf 954873083440300072) (lf 129754989961380) (lf 129754989961380)) (node (lf 189124053827668) (lf 127552744914956) (lf 189124053827668) (lf 189124053827668)) (lf 2089207)) (node (node (lf 918820095354028164) (lf 102265050841116) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362543145) (lf 806229004821676040) (lf 4362543145) (lf 4362543145)) (node (lf 1144036915530088606) (lf 8781650056275731136526) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445881521099733975230)) (node (node (lf 237595) (lf 17047289982) (lf 237595) (lf 237595)) (node (lf 12819325103) (lf 13288529990) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 120958896275516) (lf 128108608643271) (lf 128108608643271)) (lf 3178785)) (node (node (lf 811043) (lf 8264898035527627112476) (lf 811043) (lf 811043)) (node (lf 14027432077) (lf 8117306057544056471560) (lf 14027432077) (lf 14027432077)) (node (lf 13503584176538450182222) (lf 8191345275000580702288) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (node (lf 130853629116558) (lf 837768498280611892) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967070931) (lf 8707854071681992327180) (lf 14967070931) (lf 14967070931)) (lf 8255266875)) (node (node (lf 188435) (lf 13423149096) (lf 188435) (lf 188435)) (node (lf 138001528627387) (lf 806229005090111500) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321745) (lf 140747824168986) (lf 6510321745) (lf 6510321745)) (lf 17249067261)) (node (node (lf 4093878285) (lf 139653412798566) (lf 4093878285) (lf 4093878285)) (node (lf 140750441922744) (lf 15839158380) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621353597059760168) (lf 114362497499206) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162411)) (node (node (lf 8412526040113757855906) (lf 7822284264148849655836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 184724396580942) (lf 140746616209416) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040927441) (lf 9445777921807710224476) (lf 16040927441) (lf 16040927441)) (lf 3391845))) (node (node (node (lf 11208302727) (lf 878307490923020316) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 9150449847353957941294) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441811996) (lf 7674584203072756809742) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889361469)) (node (node (lf 10268893331) (lf 16912842876) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187765) (lf 9530433550) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 8560289133987883630618) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 6375596059) (lf 954849992622374942) (lf 6375596059) (lf 6375596059)) (node (lf 963880284776317062) (lf 1112511167710609488) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742819) (lf 130856648556636) (lf 7315742819) (lf 7315742819)) (lf 3424567)) (node (node (lf 15503515783) (lf 9150620974244193681436) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 9445777875628221857800) (lf 14430134419) (lf 14430134419)) (lf 2056439) (lf 3309935))) (node (node (node (lf 900803497552822404) (lf 11275534376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515671) (lf 8265096213702441074752) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 7674737325460087685134) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345131196)) (node (node (lf 50031738740763) (lf 138550948364346) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298023808194401697964) (lf 1071955127940530202) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425509) (lf 8191246171619522560036) (lf 128108474425509) (lf 128108474425509)) (lf 3211535)) (node (node (lf 999903581552459918) (lf 1008911879848591424) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876623) (lf 76974940848136) (lf 876623) (lf 876623)) (node (lf 200119438647396) (lf 8781587036667273412678) (lf 200119438647396) (lf 200119438647396)) (lf 3342663)) (node (node (lf 828755251310133384) (lf 8486285992607378423848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376054867) (lf 8781343810401557757964) (lf 6376054867) (lf 6376054867)) (lf 8389566517) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x362a781c37f1dc615f47838f029dc7361c25f8ee29e0f0cbc1be87cd0f9e20043ee87490f5209440f885bd1b0a3c1625f8eec9dc73b8c6c34f0387560dfc1be8d991b1215f46cac4bf027a1a463e78e0108b913fe19783ab028a3bec045837f074610dc27f8d9d1b3615f43e688010e921e4412682250176009c73c8f0289ff10dc1d1832f01160dfc77a86910d2636642be87cd0f9e20043ee87490eda0934128822503c607ac0f880bb1a06365400b8025004e0e6427f8263026a0b7227fc1c309fe15d2781c49b09420f22780c37f044a3bfe15d82109dfb10dc24d4efb81160cbc7688ef990021d2477bc24d044a02e25e4cbc517922f2c779c4370d263bca77ac4371de7133424d4ef1897a0f22777c60d0cfd3b7e0448ede9ddb04f422e4ec781163b7a0a2c37f028a34062be87cd10021e44774476f806e3b120a2cd3306623b1c352833d0992241a096c08b1a6630bc76888010e920934128822503c602ec0118017004a016c5e3803703d6024c68086f90f6e1dbc775811d028a04b46c3868719913bae16e8263044606f2774c4c307913b460458ed11dbf016c05a4ec79a661a942508ee31b0e3b7c19e87d11d8e1edc6178ee78df23b9609c80949dc734cc0a1837d08ba3b863d487dd0f2a0f2276fc4a106fe15f469986a5067a3b1c61781391dbb025476dc6fb1db31dc43cc83c89d8f0cc41bf8ed71daa010c0238ec69daf11ac4864ed587460eb4643808b013d3b4e1bf857d1b193b4637987cd06fe15f45e38c2f1d9f00dc0494ec7866a132476388010f9a15f45e38d0103d63b361e48ecb84a23b2674787969d8f1e441e44ec586fe3aaa761c6230c3e127a760c38b1d7f188c30f84969d7b0a142f5852c9d77098c0e14eb9806e01d272cc1211cb23a1a38cc7dd0e313ade3788eb58ffe1c4c759c2bb02093ac6349849a9d5f08ec2da4ead83da3842729c7cb0fa21ffc3db87130df2394a755ce9d01253aa633181451d4f15f46e980949d4b15f4751ce7f0f553a861c4838f1d3f098412f80329d3b374c2be4e9b8f6e1f442be4e998b5e385274bc03703e2383a74ac6570af93a4e2d886d89d23130c6b04e8f8f6e1d3a746c7990f5a0f041be845a9d173a2c74684ab096e36ea746ce8b1b4e128c6d64e8b895a130c25c8d9e9d1300a400d83a501493a1e01e813301213a16040807f056603ca741c4bf07913a0601e80971ba615ea73fc7b70fa139f61c984989cf7193430f86c709161a6a73cc5a9073139de074840c9c53187c1918e288d3f187c34f484f8dfa1ffc372484b909e212a73ac6f310021b9c039478b8f160e1a739c093078239c637d87710f3118be30e862e87f718741fd4e6f8fe21ba2319c61d0562154c3194e658c3a18ca71bc2af1cc9203671b880c9cdb20043e64deb8c3a37aa735c2b71bd539a618e86c9067d399e07080f29ccb0cfc14580f2857b095415e4e6384fe09ec0bc4e6181c205e472fc27b01e5203e407880c9cbb10bc0b581029cb70a2c19f4e598de2395e3ff87131cab03040814e538122000c0814e518c121f22727cdd70de10fee2ac83fa9c9b03b4725c3d7081d39263bc87f10e01391e3d787ff0f1d1d8e40787629c8b074411d827b0401390e192823a9c830a9c1024e258632390215ac61d056a3892720c1d1047538fe30e8e249c7b17943404e3b855a1d6618e833a8dc31b843ac4e3984b60bbc152860f04dd38de40787f2909f213c35988348e771f8c39d4e358b221a0a3fbc7f90fed09ce12d82729c67190c33f47558b1a070a0bfc7550fe905ee0bd828b02fd38c60c78e2f8de638b640087209c57183c34047c78fc61f1a3f2c61d0c160aac31646e38dc61f942ea4755900e1d52714c64f0d3d1d6e371875b04ed389e0ee85af0a613896302862c9c471844138c25b04e138862b1857c8483190c34e423f847e0a24120496f92e610644b741e1834207824c9c7dd0e1d1f261eb83f68d0f10f408a426d84b609b2341c6870bae1a0a288c62301ca0f5c20642c184ba0b02286c61d13250d0631081d909c614b207cc50d0bb21442078c0f904fe03c219ec34104f60cf236fc6df0f91387e0448219074a011c0504e1d855a081470dc28906753866158863286c30d241b049978c3a0fee15a863287eb0fd42ed83fa840f175c2f283f28407080c13e8206932b0ad43184987930e26344ca8413132d385e15b863293270adc3184987930e264c20a8988930f105c20c89869c2b022c05b4e138c0e18aa708c03f1c1f024c706c24b1c171bcc40087489c13022c05a80b7010201fc0768325056607526e8c0891ba1381e3ff873e9c0b07c41254e038dee38063ee87a88e871b7c3a14dff8ad60e62399c7b70e6537f621f85ee9bf720043a04df980ae37de11880ac9beb02b46eacdd50e8137ce22183989b9f00fc6e780929be307ac6f7c05100e937b62b2822d041d37ae302862e9bd3201c3f347758ffe1dd26f3c8010dcd37962b1857a8ea709dc3a9880f0eb5378e39f87ff0de1378602b80ac9bbf07f40404ddd815a0dfc1074ddb8de237663ff86fc9baf1ffc3894dd590021bfa6e9c7d10f6e1be26e8c39f0141373e0d786f50e5f1fc43974dcd89de15ea0eac62103aa0a526e5c3230c9e0b126e4c2af01e5371e0ee85329b8b03942064dc380d20d926e0c4df0a3506e60d981b90065) (ReplayFast.packedGroup 6 0xcf436b84c5114d120663783ab071e0cbc240820915c73bcc19e822311a5120661880950df21edc3a7824d044a02e4104c171029d05160a28d7f076a35e20a2c3ab0752363a096c22d0499013e0278d33025a34b41bf837d0afa1f3c3ee87a909763bea096c145009e34ac0968c671a661204608837f04121ffc37ec7cb0af908261db8d2f086e132c1cf8089077234d437e871315c611cc237860d170e056411580a9009a08245d44b87886e3bcc719849a95c704740a48cad02ba3ad23c6c0751bce1f323b5c6990935013e09a804e8e7f192416142dd869a17ba104c043013d013e72b832f025a05141bf82091d3615f43e587cd0f9e1ffc40087dd0db61c843a4876d0f52094416d82dd053608ac762839f065e02241be82bb18a6013c021809f029232041ddc4bb08b908261978089025a05141bf837d049a1cfc3a4874710021ffc3e687410ed61e9437e857d05b6321c6be8cc905720ee41db820f1b323b4c00584430152056408b81491b0e11742608ea6809f0c3c12a81c915c62e1c104822d009e320c06ec4af032d013e1bd847907761e343fc875f04ee013c0c680dd00720052762c22b18fd395e09a812d065e395c4008749049a0dfc74d857d0fa21edc37c809504562fa274dc22b190d395e1bf87cd0de615f404a8c2e9a6f1c4c75a4a1390021daa505ca13059a282a5c0c2af06711cfe15d8b8105b61cfc3ff876897ef129c22e4b8186fe3bfa40ace070f951dbe01c8072890300f4762412d811605141bf8bf7025a1dbc6978d331a560e7c2be87cd10021c8440a8481023a2e02240c3b51a6a170469b8335096a1ae424081928edf04d43b74b81813e028c023821e8edf05140968bf701160dfc1be832f0ede05645c0839f1cae3a6c40087cd0ed61e94769857d05b60ed466482b91b323b4422e8d87029210f404f801b0231395e0a28bf70ede05645c0832f06fe0df472b8ed30afa0ed46cc8ed11e092e06197837f1af235f42be87cd10021c8425781928edf0cbc0a2812d17ee022c1bf837d0ede0e7c05a80b9002e089404f824d0e9220043e687410f4a3b4c2be8f01199205246c384a908b91dbe045837f1df235f2096c37f025a34cc608876f1d8a15f45d480050f96016c3ff8e150e7e0894107412d826a2fdc0a2837f065e04b40ac8b811c0a3b4c2be83b5185e366404a86f310021c840c98ed1896a3a9e2e08d9a9c0b0cbc7834b8186fe35f47538c26825b022c1bf8ed110021d241268251044a02ec00b802500b604b40f187cf0fa21f743db876d0df202545c081eb1dd63012096c57d02592fde045814517ee381408e8f1b1a560e7c04f8017023e02d40b88cac9e43048c6604f1b826a381678d8d3301160dfc2be87cb0ffe1cfc7028cad02e2110c05a80b90046089408d82b9042138161bf8f1b1a6615f43e688010e921f2c3ff873f0e262fdc0a28d2b01160df47028d37066a093411280b902b23952702c37d0b9217046988d351c0a0564081800f1bd938160458edf01722ea41128e049e370dfc78d815902ee05c41978f211e3a3322790c32f05820aec47e88ff1e3f1b4419e4e5786fa395c3e54f1b97ee0cbc045814506fe3c7c78d857d16ae35f4664839f088602d405c8023004e046c1cc831f0ca20b0a77ccef90af93c7e04580b9044a09343a488010ed63c2278dc08b1df33be43e64bf797ee04d40998c1097ef0dfc5fb8d331d4e30425fbc37f065e2fdc0ac8f1b185e3c762be8f079e0e1f3278dc32f012a1bcc783c8011d371c840c64bf7865e022c1bf8ed11e3620043a4824d044a02ec0118e9b17ee30bc221811b0afa0ae43e782db0fba1db274dc08b1da220043a4824d044a02ec02d837f012a3c1c37c8e9b178d3c6e045837f1da220043a4832f049a089405d805b1e362e047538bc69e370dfc7838c2f1e3315f43e787dd0eda3c2615d82da9e0f1dbc0964b918ee21bea0a2c37f075a05145c88c8718ce15f409a832f0f9a200439084ff82b213fa5c8c14502b20ea45c88d2f1a6605c47838cac9ca70df40908e529e0f0dfc2be87cb0ffe1c4c08f8eb586fa3952680c05b1c292e465c883a91da60cbc3e688010e4205140ac8f08972305140ac837f02e22e447838eb5024633246808ccc9d6b0cbc1bf8eb5199233342be84c90f9e064c787c7dd0e493ad61bf837d1e1e3ad42be4f0f865e0df46cd84c91e0b064c7878720972305140ac8171065e2e440918f049723022c1bf8cc9172215f402d87cd016e20041128f178e920932782c32f01160dfc782857d178e016c05b8f15844a3c041268f138e7e3c463ff87469e0b0cbc7824eb59d6a1f2a786c8010f493c1e0a2817102b23c1c1bf837d1e1a15f4664832f0246364c3a48f0f90021c5472a4d9384a207c42de8d929e1b05643e688010e423c2e1978f09826a0632783c3ab06fe3664665857d065e048c782c7cd10021c8427fc4c5032505161d683ab07520dfc0a284ff1912321c6418c8b18ce3bcc2be8c810f9e1f743d4837d1e0913fe1d5814507520dfc27f8d2f1a6e34cc69a857d1de61f3c69687dd0f520df425f8efb826e11726cac063081d2f0e311840e89ff0eac0a283a906fe0df477d8edf09fe2f1c5e4857d1b2a2f0a27fc3a909fe3b4c3e688011e071e44771c4c5079113fe0a2837f06fa13fc771857d0f9e1f743d48f031e0a)) (q (ReplayFast.packedGroup 6 0x5640b885bd07fa0e9c1bf837d06f632cc6a8832f02723b9472986f90df61bc42bd87b70ee21ffc3a7877f0e260944081853900120d626bcc37d065e04e477286f90de21edc3ff874f0e2609341128d2b02b205c47598cd69a6f1f743754d3387de116a696c0e11d0934161e7890099ff04840af8ccd895e063a665c03901a533260138398998b116c661cf0d0f2133063e688010f2132261fe841a99033bcc0ba8d9c809f013c68d4c53849a1d2440086f31dc91c2e37386e990021c2a03cc32f00f102e63f886e90e51013e6a3804f0172198c6a04c2f85160ce2614c32f178307c403cc03900f2037612886e90fe21d2a05ccd47009e02e406e8bc0978f1bdc7878196978319746a585c11a920ed46a140dd81720e6c0278657099610dc239811d01ba30a40a48bc7190e33240ae8bc09857188c7264c2981ba013c32b80b909960e6c21b8473023a2f1c61780950df21edc3a7832f1d360932613c4970c4603b42074bc78cba352c2e08d49077231ba386c7f10e192d4e01e8c168e1f030408340dd8172132c21b804f0cae0e6c23680dd0e1e05642398149023a2d4c6648bc1865e2f225a9c0b9099610dc0278657073611b406e83d10e1e05642398149023a19741978b5317820db42e48bca97830dd46808225049a1d345c3c7dd0e4a06325acc1d104792d4e03783750b922f246664b4f83e21ca601c80788e1f022c76184990e1e02d206ec04f0cae02e4265839b086e11b4239811d01ba30bc19780950df21edc3a7824d044a08245ac808b086e132c24c80bb0e1f0f5c6ca40dd809e195c05c84cb073610dc2398209009e197404580b909960e6c32b843708e60474236837f0932126c1978ec701ba30cc5e580950df21edc3e8874f0af6093412884e7044a078c0f580bb184e341206ec4371d863bcc34a80dc8587097416140dd87ae022c207828f00c608f405d40b9809e195c06e870f1afa30a432e8d810e520e8c32b832f01722d3c0a4843d08e604d436b88a0969f05641978f2117923302572c713028b1ffc38f40b99af20edc63f8145074602246448d79076e31fc19780891e4233040af80b91a6e3302394cd81074610dc266846d0e52133421b8b4f18fe0ee46bf8ef30d262e1a394cd81099a0e8c21b8473065e0524660811d08da0f943948ae502b22f22572c1491982030408e8edf178200e4069870d0fe21d2c09647299b0213341d1843708e605246bf8ef302b205d4665470f809e0ea438787291b06198c6c64729809e0eb43878c811a5a0eac394815902e22b946c38d991b36332419784bf027a3c546568d010e4e2f1c3db874f1b252b963318cc30246131467f4729809e1c3c69687291b0e0cbc25f813d18563a0a394c3ab0cc636246c58693065e1ca46618443093604d46294729865e0eac6c486930246314c24d849d087e2d4c20784c504fe0a2c072833912fd1c3e06e83a30752013c32b870f1b1a2b940ac8d33198a052421e847309421ca409a8cac9a5f016c021808099ff32b4394ced90e512b961d483ad190605141d1808915ca3314644c149087a0454011802f1a5d2b961d483ad15ca320a629c4a1079230ae0cb8c118f322f163b8872895cb048c76f8bc5065e02241bf837d018200e457287f10e1a034413182d104ca041c67f8713008e1ffc3e587470af6093412884e7044a078c61581c295cb1c5c629470f81ba0e8c1d583ad009e195c21b870f190e2b94644865d18211c3e1d580dd009e195c1be870f02b205c40ba8ccb0cba33242648123195a1c8440087151d65332e1d18ccb1b3a34cc6664de79aee0e626cec437099a1a4c23684971b1f188c7254d778ae615c42f74d37844a09347888d369997332c699c32f02462f2675a8ae38e261ffc38f818c8e1f10dc06e8089009e195c387865d15c6052408a801b1da92b8e027865701ba1c3c32e833101122b8c664470f886e1c3c779833d065e04d41d180891792052408a885f004634be1cc85ab01752f260448ccd15c73c5405c470f87560ea476f8bc9086e0e8c0448d9d099a0cbc239846d023a05241f28ccb018200e4069870d0e1e1fc43ee874b0dd6093411280bb009601ca06ec04f01ba2b8c6144d2d8cba197c6c34c299afa198c6bb4ae3809e0374614837d075a0cbc09c8ee50df21bc437987b70ffe20043a787130e4209341128c8115c634ac0ac8171195a12fc7598cc29a57022c05c4c81990e198c6404c29985e198c6144cad865e064a629c37d01820aec0834c2b804a02ea613c017004a088c0e04481844a084206ec48115c6309c6bc8ee502720cbc37988010e420372571c3ad0752320c615832f01163b9409c86f90de61edc400874f0e4209341128ae2890312046138ee502720cbc37c86f30f6e20043a78721049a0894762808b15c702e427fc1590319120624083ad075604d46298c87185e36641978ee50de6200439084ff15c613240ac819298a70eb41d584370902013c32b865d09fe2b946448c11991613345d4cef30d2611b45c3ce4d092d13fe09a83ab009e195c0458b87065e3b9437c86f30f6e20043a78721049a089427f80b8970f10dc6198c31099a3bcc1048472890312041d68d3e8903120469f83a91a8512061c7837d026a12046138c7f012a0cbc37c87b70e9e093411280b902b205c472c8cc0890304d4240832f1142) (ReplayFast.packedGroup 6 0x34720a2c7e70ba901e602783af074e353c1048145009e0ecc1d383511b46324409e832f00f205640b88cd506f6361a3a0c37d1b310dee02783a706a20ecc6488145041201e40b88cd5065e368c09e865f1b660aec1d383b11b620ecc648837b1a022f443b6874080f30e9c1d98c91065e368c76f8bd100f20cf43418db30cbe243203cc3a7076236c403c876d83e216f46d7474186fe0df4128874910021c543a0846990d2041a1bdc37f044a09343a48dfb04210d461048145009e0ecc1d3837f065e0d440ac837b191a198c09e8f1c86f70d441d3817106f6048c09e8cce86f70d440b88159074e0dfc1bd84691c0a15f23a7c2bb172511a6197837d0cba198c6d38ccf08d2041438987ff0e8e25241268251044a07c46808bcc86f70ec41d3837f1b4a198c2be87cb0ffe1c4c6cd4351865e0ec41d983a706fe0df409a8351191a324c331857d0f9e1f743b687a905b6117425084c1192a1a4c24d844310bd0d46197808906fe0d44221874f074e0ec4044835108860dec197837f1b4a198c3a7c57d0f9a1f3c40087dd0e921db412682db044a0ae405d802302350d4676f832f07620e9c1bf837d0fa21d3c1d383b10fa23b7c32e86631b4e0d445e649498b7a36821bdcedf074e198c5e6865d06f6369a3e8c32f06fe369466b86631e311d3e2be87cd0f9e20043ee87490eda1ea416d846908ba13043a782bb19b11d3e19782bb172609440f885bd19a511a615d8cce88cb00940e0437b874e0d462de8c291b4108260a2804f075e0e9c1bf82091b3e30dc7548da88413051402783b3074e0dfc1048beb191a3aa46484209809e0e9c1978d93009e0e9c0a2837f041205640b883510cc615f43e587d10ffe1edc38986f917510d4661a837b199d082602783a7028a1194197822304120d4419e8683149219743318da686a3055c36b89a884130e9c1d882091a56088c11c8465065e0d440aa84431d62362a232c139027a30d21a8c9a906720abc4a4420986fe36947548c3a828b082423284db009e082423484a1065e0d4409a83b3074e32443a78bd11dbe05640b8814519a90d46027820908d21194197843707660e9c1bf8351192a19742be87cd0f9e20043ee87210eda04d44e08159094206424e0c1350112360c16d485f857631521a8c135009e08242348465067a0cbc21b83a30112173c5af815902e2123c540885f13820e641a885a713892a061d1808909420e9c2358d770cba21cc540839906a2169c5434d77828a33625afc33d1dbe0cbc4e3c0f1111121a6007821288cb013c1048469026a0e9c1d784cd065e0ecc6478b5f076236ac250886902b21b5c6bb843908ca118420589bf13821b4c20a89c69aef133425083a301120514668814910be25341cc80f1187316ac68041459d6a1c4c0a2819090d30cbc1d783a70766323c76f8bcf0e9f01440cb87250fba1bac3b7446989420ecc1d38d77099a0cf42348beb1922325409c832f1142197476b446989420e9c1978469187204e43a78ee488d30e9c2508d77099a0cbc21b837f08d205640b88d8d0cba15f43e687d110021edc39086f91dca32b40918bf888d30cf469581350116173c1118869135216ac23483989aef0ecc1d783a7186e323c09c832f1af21d3e37c86f30f6e20043a78721049a064c574c22502b234aa104c04f07660e9c1bf8209067a36546bf8c91192a0cbc32e857d0f9e1f743b68135075e0e9c1d98c8f086e0ec46498ae715d20e8c04482db05720aec6bb8c549b070ae415d8c550292045a6bbc1491392217c08c846f0732032c3068d769aff35fc6c14d9985b604146eb87689b070e9c6a94d7f9b2a0dfc1978d990afa1f3440087210e9235fc6c14d9b87620e9c75a8cd69b330e9c32e8d569b2b0ecc1d3837f1b3236545f58c91190232526ccc3af074e0dfc6d68da90cba3a746bc4d95874e10dc1978d8b1b2730e477286f90f6e1d3c12682251a5605640b8837b19a9362e19783a706fe362c0ac81711b1a19742be87cf0fa21f743db876d0df23b945fc81231e11363661e837b19b1362e19783b1074e0dfc695849b044a362c32e857d0f9a200478b4d8b8b6236d2640c65d0afa1f443db8ee68413013c1d883b3075e0e9c1048da9192236c4779832f02b205c466a812306f630e41d18c810cae361e75a87130ffe1da4784437b82460df475b8ee48413013c1d883b3075e0e9c1bf82090afa1f2c3e787ff0fba1c4c3b6837b01120e8c6c38ae915ce323c64984371de60cbc0ac81351d6a0b6c62a82b902920464239802f019619bc6f34d8786fe15f43e688010e921c8409a832f09fe0cbc6c1c0891ded35fe0ac8f0a86f70dfc104857d0fa21edc37c804f07660e9c6bc837b1dca2faa6bcc3af074e3b9461b437b809e0dfc104857d0fa21edc37c837b0f961ffc38983a706fa3bcc0ac81711dca2fe40918eb297533b945fc81231d690dee1d883a71dca30ea104c04f07620ecc1d783a70cae08241d18ba90412195c0278d7906f535f6273857a9af30e8c64083b1074e35521accf110e25082632b804f07620ecc1d783a706b208245d4cae9191e324c21b8ba88413013c1ac865707620e9c104837b875e0e9c6a74209886e11cc6408c3b065e3b9437c87b70e9e093411282091a550d661d983a718e20ebc1d38d4f074e30641c583b1074e35e43498ef3092e))) (q (q (ReplayFast.packedGroup 6 0xedc7ad4f6181e221ea7afc15d1d6a02aa7aec0c101a53d6e0b380aa9eb3015c1d9815d024202ac6ed80909eaf02f408d4f558ad637ce0468df28e7f0c8439f4f5383de37ba7a8cdcb0dcd3d3e73780729e9b129c22c4f4b8456066c6ee4f498086027a7a3c3a50432011c0524f4593261bda799c60b1e653bde0228ef69e870edc0b580ae9e830ec428a83529e7f08ac6e286ff1e7b30a471d4f3b88060d5272bc5650336395a79cc5651d9e2e443c54f379a0a17bc2b783989e6b15943c04f23876e3c8a799c2ab0c5d3cc610188be9e5f00b40e04f2d83d63cae7678c351d711bce01b86f30dfd3c467888ece9e5307c439486ed1d1e08b41254f27888a17ba27ac7c30f7e13d25d4c6750cd234145d485ee9e4b1bc471d40799e4a01e2043c051006e05040434f25986a3b3a791c16b0155244e20189129e4316843eb87d91bf61de46f68f1d80160d5a3f6c6f90de21d0c6ec87ec9e3700fc0cd80971bc637b278cc7e90dfe30a404a4f1583d601da137c61304dd09de3e382769e2302e437a4f0b87ae1032784c0430141379e1dc8de69e0f10bc782c78b0e3a040a759c4231d653c065c880909dff12143bdc7b50ef53bee3ba86e49df3002c0544ef783fa01f2775c3db01993b9e3a1820e9db31a4c24b4ed781823b56095810281d7039c07580329da737640554ed18e321c0c0554ec58dfe02aa058c0b11baa083a761c65b0afd3af60cd820e9d6f14841ae4eb38946116a758c06100653aa632d857c9d4f1b943ba83549beb08ac6fa88189d371e743d34e6b9cd6083a73bc7a308b5017e02f807c9cd71d143c54e5d828a1f0a72bc235041d394e0338225017539360d080329c9715f41c2845c9c5b375c2148e2d020538ee0a080949c67375c21481071c5b00443af4e2788521c3a70cc51506ad1df63ef877c9c2f01340394e13806e0242704c4030fe138162178e589bd301340554de7809a37da6f0c0670175372e6148e869b83024c00080ac979308ac05748198ac6205e11582108c9f193c19182c2900f08c46e2480582d63974400c00901551ffe2ae82310b451fe629083608fe3015c1aa47ef80ce02d23f6c0ad0016083a3f5cdd90fd308ac6e247e3809a1f7611580ac8f8b016c70447bb8bbe1f123c4c11f17911dce1d383c28c5318646e0451d8c32147228dc6190a35185630a86288d1f185c347468d8c2e1a321a9c34506a50d5e1a2835684cf094c1334355868a0d5239fc25d0e7d1d9e3b987668e7b1dcc39e47718ff21e223aec7f90eb91d163b887448e6b1dc439a471d8ee21c72388c7710e211c1e3b8870687ab20041ea478190021e0200ac80100291cb6400872c8f0b1eec3c247c18fc61f020a2c80702891f5640388048f7f201c3df4765900e1d923dbc7b710311ebe3ee88168f3b1fc43ce47798fe21de23afc7ff0ebd1b6e3ff86da8f431ffc3ea479f8ffe1eba2eac7ef0ba91e6e3f685d48f131fa42ea47878fd6175221ac79f08691e163d0843487ab1e6c1ea43878f0e0e1a3c1c785070d1e063c183868ec31e241c3475f8f020e1a13bc76104ed1d763af82768dbb1d7413b40158dba005236dc6db0029371e046808b02f537161d98de09b87187473546338daa18ca6dac3df1ced090630f82409b6718847134db18d9238ea343c08d0d0d36be30e8e169b5b18747094dab8c3a38624cac61d1329045e0468116822702340894119811a046208dc08d02350d961a4836486bb0d241ae40bb811602ea6d4c3491b851a6e30f869a8593097416442c784ba0b1a351c61f0d451a7630f869c822b023408a43e386960f8a051c0890145029604480a4813b022404e46318c3a18c2316c61d0c5918ae30e862a8d43187c35040cd84c20332137c25b04dd14be310852e9b4718846e345338c4214ca295c6210a5514b6310852c8a631884298436386920d8a1afc34906bd13961a684e4834b097c0d240b5811602d2050c0890141027e044809e9b43188c6e2440b8c46102a206c6230819104631184109b3b178475e4d9b8fb61ed63ee87b49b33189c2a04d958de61b9a682c43b1a09364e201838706aa1e0c40087768fbf1edc3ef4d8d8d16168a379c8010de6024a02fc05d00be0a526c5c55d0b45361e32b842108d91bbe3b886ee8df71bec3b887990785360e3c88d7f98520242043ce75012102160428017010d35e6331845c9aef12ec0cb41fb80a201ca0e3c2770baa37a43ae41bf83f60a5200ec1c7003a06fa05bc08b00ca08dc05b4d3782da0a52682c4390bdd3366007810699ab0844669c7430e351c564008714999f065c392c7291a6e1c9264ac2ad0671324e22e8c91832e1e9671687a4987701140fe81c69383022c2218171138130d63738c2990021bca5e8c3350cb624325e6c335120d2ea61a5839896bf01443b74a879a0a241a03cc03700f12a0619a8d28946b09746e549c5886e11ba4e0c115004602d24d4c64d0d3d2526331857c90d3024c705825090bf28d451686ad14711f9e13d823c8fa3382c126475186361d440c0420986fe0df433182088f9b198c48647c58bc615cc29785b48f53243c48386ad12151db6260845c858b0974162475184fe0ce2207c6230696103a124c1ed04911c4e38980d30ffe1c22348c32f04990dee3fc87c486a31dc43a842098d2215f203cc1f11bdd013e02783a700f2) (ReplayFast.packedGroup 6 0x432628385010bdd431e3cb878f0fbe1e7c243848302b20ff405d8365044a144c2d250c58a261a242d243c7894a0f1a861c3ab0752359a860c1cb0a3b137c28e50bf87560f123f8c3b30fe11d86409868e8e33070400e81a304d617ba1c3c56305760e1c3b087190e86041c007903ea17b0e9410d80a2a1770cbc12850b980b634b47634fd19c12015c7e8877e9dab10a476a4d79827a12a42118d78a16f04e404b50b59bae381c0828ae9041942ce2b190b1878a42be660857aa0bb016c6968ede8fe31dd46ec80570fe202ac1fe905ca15b4084314435780a20d5a855c4cb07a1427619a909ca15303b42064e8580fe0d7c0728e84a14f1174780cf010f59429626290a3a12e0f227fbc437099a3fda850c39f1e913d8e0348f629ce300f40488e710ee5407e0a4901ea13f05c408d473981c2126227dc73909f542762638196a1370d241cc5099826a349284bcff90e514256033835ea12703945e150918f7e1fd2808c04d075a40440394f75802e3dd2847c02d038542362ab8202a1170ff4844c3b30fe1421e1d683c094930ca43504a4798b631e42778c76948b0e8c0a680a4948710344c34a41809a3b4c03a4a3f947e292452182cd148d28fe51f8a4505a2290251fc2cf05aa28fa06fc0e301be00ca842c3ad0159420e56c804d154142063c783c2a0ff13bc60f48059bae37641db8804a0fb1c643ca472f8e5e1c5a817c057205d41ee2938364a0f3188430f85b4a0ef013405446e18c6a2a5433387d51021175637085d4a0eb0eb40574a2389de288a6d4c5271b5141ce25583c787520f1a838c3ad07853ee62fc8fb890171b84405506f8ec6200a836c06906c1372e6e58748a0d701348175069849a013c7f5ce8f1fd5419e2778b04a0cb09347ef8dc4a0c70fbc82d50618aba0eac3af505f82b20ff42445001a0020f1282ec1590931416e0a090599c76380c22d50578f220f0a82ac06106bd414e21183a90f0141461f2904f894211c223bc05706ad11c6238838b08ed4136192823ca0970e7c04f4ef9845609343a487471bf6376477c8fc29f47047c7d1504982420252820cc291bb241040485047812e2e443f04e9d9d3a025a76bc4291dad41161f78eb2a0871be4382809320830004055503f8ac6084a81ec3c11e7a1e427d2c05106a91c2608f80c101a61c246ec8dd71f4940ee0e5853903e526562ac8994a07316bc81bc1dd0a591a3622181168c8f00cc74f81d705291916322864707310c4e189868ca06b14dc3145033802e00940e25031845a084254cc36b00c21fe254bc0671c292a5631a868c944f39e434e4a25952a289c512853714452a5654b853d0a762a5254bca990a722a5a817c3ad0786400c056502d8c861a7a5fbc42317ed40ae21b8398a0530eac1e14dcf89de373a813cff30ee5360e09d8d831ff9409619486a2a04712f41df46fd8ebe1bf273ece7d092e0ca434e5021833a073410747578e761d5a80fc43d08dd1ce63df8738a03b133476c501b97223a3280cc037202f04ec04850158072404e1d384c503f640467fc83c0a01f0ae4806c43d0231402e32b84729da73b4c37244599c021162804c5e90ae9401e0ac8ef2a00b3aec06b50038e0e1e62800c75f0f1d3b160608ec49fff05740554ffd897e0f027fdc56309de15ec7fa87358e6a1f4a7fcc6ef0f313fde338846c9feb066c0d74ff38ef21e4a7f8ccc308bd3fbe2bd8fed99821dca7f5c79707853fa63b98fe79ce2024a7f2c4290f013c1e0608f069e9f00e47a74fe39b961e420c2c18504993f8612580af1fbf37643a34fdd845637647038fbf1fb7002c7e14fd9855203ca7bfc44303012066026881904561d0c38280a88f1708947bf4649845a1e2a162c64905893a9e01d8ea69fab100c242478b8ac61e2c38e87451fa93cd61d88f3482eb05d405a4fd78e2a37ec7eacfc102053f4e02b83b301551e0e3bc87829fa31c1c7ad4fcf8ac61e027e6cedf064a34027e5c1771dbd3f2611f89ae9f8f08c40574fc584563f0e2b1820e8e7f046439f81148f8b01843e24fad80863eb27e0c00f041d3efe1dc8df69f7b0e8c7d64fbb8cb6130422f4fb9853a18527dbc28f04793e167c286869f673ecc0694fb588e611bc30686450bdd3ece00480729f2319447c84fb181823dea7d7c43d03020c8408c4fad8292027a7d5c1711dbd0d76035852d06b93da60b384a91ed13ea67368f989f4f03047684fa5809a3d7a7d1c039009a01cc37386e50e2a37647af4d2d9a5a01fa7d0c04d1ed53b161a2805702ba00547624f9f80e2098c0f181bc9f3b076427181a48f8b0d7c3e283609f3703b42084f998aba15ea73bc4291ef612a46eb8e769f2f10bc7cac3b50ebd1ece090842f02be12143d887b30e2a1de4081800906a93e4e38887ac9f230c7c1614f8f805a02f40e1826301a13e3611b823905293e2e0ba817705293e261ef8bc29f0f089470a4ea783f601441d784031d4d3e160b78f838732046432882c29f0310dc2364f7f82b202ea7a8c0371ea207ea3b3c2bd0ece17527bec27b02f93dee0af8f79885e040a70cc3b11c3134de0b78d369eef10a40ae810315ca063a73ac04d1ce93b46214815d1da2040a7bac02503853dce2b182131bc602527b8c3ef01a53dbe6ea80ae9edb0d246ff4f6b82ce12bc7b4cf5b1ecf063c7b2cf0f0e053d8e03582949eb7)) (q (ReplayFast.packedGroup 6 0xb6a85ac5c91ae60cd46c3c45d1b0d42660f890baa1031bd47378b4ea0a310fc24b4fe389820cd40cb47e39dd235ca3a5c067006511763a48c2901ba3b3c61042db8996126a06ec2db18f201343f1845d19760b6c63c804d073e037467a80470e9635c46f382310e0a1c043818e8f1cde3c3c7f180a5023a05240a38d5d1a4a00e41978071032e07c42608f659ad617246b9474b85b631e42e085bf1ae635ac19a81f10456093c05cc0b90e9503767b28d710b8235cc19a803b03d60b6c63c804d01ba01c27d3ce8f04a13d9601d81eb05b631e40268de721ba1c0250fcde70462287a3f1cd53075a1f7416d8c790fc6354a7a7c3ad009a3d3c3ee47e3875a3d3a22ec2db18f211746a983ad0fc63d3e6ec90808fc70b6c63c845d1aa60eb43f1445d85b631e422e8d25007201347a78de71ae217042df8d731ad60cc40f880750dda3a3c6c34f4f809a389e7a787008e1304a40ae832f0e1137a66b585bd1ae535de1158a358fba287e7ef824a8f13011c87a445d88ba35cc16d8c7902ba0cd408f87098f1206347b28de888bb287c6ae814d05b631e422e867302ba37a43818f0f02ba00e408f870920a2063a50fc2db18f2049450f8d7309820cd411580a8943f049416d8c79009a3e9c22ec3b9075a35c42e08d5285b70b6c2509099146a32ec50f839f0746026c6ae845d1aee349251ad099023a0b6c2508149028e3574692832f032e1c9c7878e8f0f2a361c51a4d77865e426408e8a350f322f146bb445d823a05346ae8429146a00e406087910f323c343748715178a11740688e27032e195c13182b906560bfa50fd099216a34940a68a1f21a3011c10a80a0a16b426408e82db094201bc165832f216a35740cb87210e2a3ec46b284cd138f0cf44e350b5865e426408e90d1146a1e4485a878ea1a3361c3a48747216b1c5421482bb21a2003c85a509985b6128487b83a30146435c0238215209634946a9832f07921e645e29099032d43de16d84a11aba287c023904b146a1e443cc86e90e2a2f14885889f008e02941c584a102b243dc8878d250072065c19583351ae61b3c183830304c60ae40688e27017a045465d510f865e35da885cd5d143e011c8258a350f322f1410a8d25220b0cbc09e8d76a1eb08540524a359d06354a44fc137031d0b6e86b82db073e354c44f83a31aba12fc46b489f874635741cf8d530716085404d8d2521ea32ec15d8131113e229c51a82c1094a0c8424d8d64a1eb27046b284a50286229a4dbc331136d40c62b290309b0f094412681f1045a35ac2df8d7085b7435c02380a1042a349404f811d065e361c87a84bb1aba052465d803905760b6c373874900e644147c3c04b1f0d43d60378907067a17242e08d6b1ae207c411688c311d20ab40e882049b0f435c02380a1042a3494197910b00de354c6c38d5d097e3a0c48390f5067a41a41b985bd045a35c2885c3d11aa6361c6ae90d7008e028410a8d25013e04746a9832f097e065c78787952215361e86b804701420854692809f023a052465d832f00720aec16d87210e92065c0c69105096613240ac822d1aca35cc7798d7085b7030437487151426034c08382db07ca361a86bd0d719ea07ac037888b220e22fa886cff90791442e1e48d52a1bf014486f4a1f9aba435c67a81eb00de0fd41f78981143e441e15980f5051e07fa86fd0df0ee5435e883806f211a33d48858c21007607ac0498e110dea089473780750096013486b510b83d61ca437386ed0e2a3a3c88588bd065e06240c58d25113605340a38d5d1dae32ea885c32b04a14426747822b0495441e037908d220e33d2154c2a904d9441e01d81eb11860f3c6a983c90f2639bc03a804d00a231e46a38a97044a07ac88350f58f322f143cb8e8f11722eec54b87ef044a056488290f5013944167f1824b03d633d287ac11d031d3f8e10a86911a492d0e26290f491f33f8c1e248b9952e1fbc1928159044a019c59f8b43220a0dac1b48d6b1aa6173405b85af06ca0ff407682952212442c67a804500fa0aa426283c90f261e643ce8bc5083a106c0c780cf117214ec47c510b83da441a884c1e303f233d4883c19b04961d247478dfb0f2e083c1bf83c2a20b2a5c3f78159044a2cfc3e28035008601146108cf50266025c37c86f71d1e3c3c125824d031e07b419a84c51ad635cc2e48d52a20715940cd85a121da083a863c0670f2e431c3ef83850b3d43c687880aca203018404050ff87fa0d9287ec0571c3138ce15d85651c6543ee06086e901a1330e661845ca1f3153407c50f7823a047c09b8cbb1aba1a1c1d1801b0149249e2018926a1eb3f8c1e441618f3a1e4a055c05302c202aa769ced300e543ce026876e88cb005c23250f18e0a1f7c2d150ef804a0d041b04f5380763d4a876c7450fc143ae289851521d3351c873c36921cb01841b050e3879e24ca7f3cfe7078543861d6804d0786437e7fc8074a1bb39bc0384eb987863fe475c50db9e9e1e4a86cc03f0125435e70a8c78a1ab340463c50d38086374277dc6e51bef37646fb4def80a237bc77d8e189c1b383404a49b78cbe0b6a1c1c403136d0e061c080110706434415d871b0e86084a868c2bb0262041a7d6c3a31f5902a60ae81930e421c7c38a8dd9015e02a41be800902050a9e153826ca19f04f465650cd80ce1fe2865c12f0205) (ReplayFast.packedGroup 6 0x292726c34900d6393279dc3af1e7542462fa853d20bb0a8c30a418381da060a82ac31f0475265630489949fab17e413346cd8d9a0ac46f54f6f81c203da727c6390579382e19386a08d1f1aac31a868e9bd30c7c1644cd99c0e375c108820d070a33626cdc3b91ede395a6a9c3b921e134b6193902c967b10a48658e4f01292a0e31e868e8ebb184c3e446318c1618c202ac05300aa1d7245cc0c101b118c61558630908333042be475986920d2c84946c5908a2104019460185621b143ac45f7804602d206ec0dd177601642fb8d73066a22e463c805b1d8e180469683cf06da35ac26386270c67241c31989328c03180461080dd177622e463c8d01044a17dc6b98335006a04cc47cc24d1c16025a300c05901ba2eec45c8c790bee010c30085cb06da417245cc5f71ae60cd402c80dd1776029c11588b91842010c1cf809f1ba20d64471824d047e16bc3a38dd90fd243a245cc22b0bee35cc19a8dcb049917de02c85c11ae203745dd85f7044a08c486a45f780b217046b880dd177617246b590eb0bee359426788b911d224c46d98369122922e602c85f71aca133c2e08d7101ba2eec2e48d6b21d623e463c808b117234046a38db30762212454183cb0976357421b83990ab616843ec87791e820ff420b84970d8624f2541c05901ba2eec2e488b90b8235c46b590eb167923e602c85f71aca133c2e08d7115060f441cd84bb1ab917de25780590b8235c406e8bbb0b9235ac87585f718f222e46808db312620f3c59e45f78bee01642e08d7101ba2eec2e48d6b21d62a0c0b380af0e0a1c0c3ef87b50b420e1424283fd11f241546a348f98bee059c47c80ae991309447058094968318242864b3d91ca36cc48c4a838772016406e8bbb06d20db46a38d6b1bf2015c49dce491c3124461fa83ef124117de06e8bbb076e0ebc2fb49098b4a366c24148f98e021de470447eb85660a52300c0dd177601640218601079e4172300c0590b8203745dd90a121a60d646b98335073e010c02d85bf1ad60f442638627150610161fd8daf00f90d66178833c80b3354c300805918420d6463c83c30f221e3c6148dd90456370202cc35918f2354c300840500b203745dd8089074623e421e81490fd605640b386871aca00bc06380cb1de639e42e9849f15322f0a3f5cd530c0210141ac8c7917921c146ec8e8f0f1e08ac12687eb21ee0f1247cc0dd1776354c300840500860d6463c80591976057447c8d25148a085467a822b1fc222f40f683351bd123e66a9860106b231e465d815d065e08ac45ec0af1fbe09323f5c43707460cd41978d731a4a19cc266814d08e50d666a98601080a03745dd87eb1842010c1d18d011dbe027c1128159023a05340a48d2519760cbc15d80c1049a0d6408047eb81ba2eec45c8d471aa61fac6b288bd02e232ec0908e70917b354c300840501ba2eec3f58d6500b6016477980bb1ae608942648335078a3b2412647eb8c0212cc47c460181ba2eec1d683a70bef31e445c8d468a2f12dc81e4405880a357227dc7eb0f1d10166a980dd17763ff425f87910f1e30a438a8dd90f3e101465d8e3b184213ec5e48c7911723eac6a38d6508463f5227dc0591aa612fc7fe879118521c542028cbb02b203745dd8edf18f2059c6b284430f261e743c78dd907de1fa46a38a990ba61a4c644849e880b03745dd8125012a308476b815902ba3b7c63c40599aa603745dd8d710b9a173c1d5805900c222e41b58c79046210146ae8ffd0f2e1f7c1b085130aca168227bc24b053e0932202c0dd17760dac06e8bbb117231e41188061075613141e287970f1e1f7c6ec80af02b2059c6b28ef5218a0d821aac14d0f1107a60a480a480b3354c6b885cd1a8e173c02c8c79038f0eac02b8231015a37643c7877280b3351c6c38c2101ba2eec29a83ab16822cf40e38cf503fa34bc2a685530a8e43d426283c90f1e1e4c3ba879d03d2146428b8059083a24cc49d84050dae13dc48587bd065a0ccc3ad40598d4a17dc20a835500b213ec36b86010546442a300c6150fe61fec3ad873b065a07cc45e44fb918624bc15184fb03e5071e352853507562d0459e89110a9a155c2a9854721ea13141e4878f0f261dd43ce81e90a2e071c4618933125e0a8c2fb84f3212218520e3c6a50dae1b3c36381c683d324f420a8352838f146428b81e90802101420a88c91216250c49d8941053e0cb431a8601038d07a61aa841d00b217dc0f486150fe61fec3ad87c1065a13cc48441e983d2442e15088bc9223442c06e8bbb0086016c29a83ab16822cf4040854f0a921554262891b122e24641e48915122217dc26f85190f1e1b5c20a84f30eea24041aa87bd065a0ccc02c875aa2170f9487a50f78966359287ac0dd1776016c02184c507921e4c3cc879d178a106c2018d651f5632ec05a8159031e0474092809f0746357286ec07f0aae01f26c3c7e31b0d3fa60cd8dec8fc737ec614809308bb00146f640dd81ba308401b845d1aa61f8c7f48d468fc70374610845d1aa600dc86e809318521e4487a85bd0fc543d622e806f06f2437487a8c791d33019c74c8360a1eb11747a78d529d730eb402681f11d71437622e8d531ae2037461090b5806e024c6148d878f2240a222ec45d045a361c6b885c1066a35ca22ed0b51ad607c422e824aa1af19e42f742db886e)))) (q (q (q (ReplayFast.packedGroup 6 0x44e661491389ce304cc7384deb84b6097c0de462f83de3fd2304cdeb0c5e182423a452380ca148a928c2bb207e003c080524f8d4e05fa926c6890f521abc3588932a49719747255249a44e1f7c923c79720512c0625883be95ff2bfc5808294956b196c725436380c20d8a559cab515660a52922cf6308120d9209fc13f1a393b4e0268ed28fe310dc3f852438aba197475547ed8fda024a920cf270235447e04986f90de21d0c6ec911e9c131c043bc8e08a2030dac880523f82761db291ec12102be465a3b6c65b0ed9167e30b86190b3d48ee21e814b08e53e061cd84cb1f0148e613181bca46f12bc8dc52358826063a802c00f03324012919c2251f8545ee339917a9bbf016c6ef5231857633628b4c44322d144b6896867309b548be0f88deea45b0d340d18032a45712d419a8194a45309a414a4471829e11c2913c3ab24391e1606180c10f09377e0228ddea44b019c1b09223952e077482652218cae388290fc12b01a548762ae85a09d473a8c2bf521ba0e63fcc79d521999820efa90bc6230c3e1272735c22d0aca066c73552158cb6388286ac00521aa1e42909cdb506c948460e88200a41f0c6419d515f863208f275dc1991d751e9633187a49af3048c8af8ae5236932462548d79027a3242906c7151ef5482e6f68f1302592b8e0af8ae31f61482609a80d28a8b15141b252078aba0ec43af52058dae0cf2901ce8f02594806197918ea3ff3c3c3a646a1863a1a8274ac4291f9d1e6e1d18149087a3a5423a47858f0a1e6a8fec4231f9d47ee1fa80f1130147e632882c6a3ef0d7c8fac3650a420de28f9c52906c9457e15d915ea3e310dc266846ea3df09940d651ed834613928f5c5bd09b947a6197812ca3cf08b48c351e583c6070a8f1c2bb024626ea8f0c123032d477e2908364a3bb198c725c55d0af91a5e331813d1c95195634b86548a3714e427ac4df09ea146a8edc339055e22028ecc6890b69475e197812303193ede1458fb6a3ab0c6c1788338a3a70b540bf4cd599aa04028e8c0c70065473e19a84c90329473612d825f0385472e0018ed4a393053410f51c787864716764824a853b000c14e51c384b6097c2ee85eb0a12070a8e0c28f04fa03ca8dfc51522f946f60fc81f5052946ee11382290db946e6201918aa36f038414a51b582be469a8d9c6891b1546c62b18ebca35f40a48d6c51323571e5c3ef917c870f10a40988386a3530c7c11e517d8aca45f2729c1591ca500b601681bca34f048c65651a582ee08e46f051a39cfe37922fbc1710bee046a72ac11f1ca94676214919ca343089454b47a5832e1e9422f46fd8aba1bf28cfc00f01b14676092845aa3370384063868683d30e8c0f45199847205dc05d5197866a12d40c9519588523ff4830878e837f07dc0df51939ffa38b43c751918746052421e8474a31f04d40cb45238a460782389cfb1023e0304389518d82460aec8188cd322bd462e0af842f09093a966bc86631d4946267368748a30f0cbc09182bb049a33643a35185865e0aec52a5183842a45328c0c14922ff10f408b504d8fde413454b517d845a16828bdc14b08e145e618d8338a2ef05646f05175828e05f28b9c33504a142be8579072a27f0e8c89f51718116016c0228e9ea2df016c03383749e5f006c797516d84b6097c0e2516b89220d920bac06302e945a60b880bb0046046a8b3c6210c46019c1b24bdb894a12f45ed51658c420d928b1c36f01013cde1d08f36a2c3014470c515f885e057c082515d84b60974182515b84c2097408c4dbb896613246dd515982e202d2793c4471e4d455e1c591558726165a8a9c627083d45463a28798a29f0de41b0514d84d200728a5c5d70bc6143a8a4c3650c4603b414a514785fe0434183512b8f421e3a6c6c3b51b1938ce0988e329d8b0ecc7624f5f823e3d7a768c1251da13dde0928f768f670ebc3d94dc1875a37026cdc2351b352cf60978b3c9fa30ecc7e85023874e3ff273bc3ab20450a760928e7682ff0a740bf438180260e02704c3b31c1142de01b90b687ab0d1c1ea4fd5874a44aa541c29d1fa91a3e186868e88ef0ecc23b431186222a0a860c53921810d561d183549b6b188c6da51458fae168a8a1c565042545064a1890f0d66251289fc43d213544f619a824ca2770c6412151398f2241c289bc67b225944d62118484a267056408d51318f3e121a723ce47090d44be021809c86af0e9c1ab512d887a052c23a512b84360282894c0090e421ba40694df9895e100c1d784849277015c1d9893b1bf1449e763904d1a014496262818ea24741cc83e8fb09d0b010c03083691d0944863c78dd90f2237ec115911f9fb61f72409c4d912290c4e4098312a23b3f3c3c84803809a3d6a371c6e31006199a88dc39905bb0d2c16e51199f6e05f288bc149087a0e7c044904b1f0b006c00f8f849f63047c7d851158432165a889ce8d0dde1c447d94f5d823e3d72888c03b03d6437a887cf0d1cda116c1c2857aa217145448c40778dd601da87bc34508460ebc3af50f580a23cea878c0510de21dd479d501b896e38ec0a083ef203543ae01d90e0a03f0e8c80f50e983d6013401d80759e9601d286acdfb1f85432e1d68ffc9e971b946ec86e71bf63d2a6eec22b1bb93ee60998fa09c4f01347138fbe9f2b108c7ca417f9faa05fc7dc50c5874a) (ReplayFast.packedGroup 6 0x4c2619788bca60f04cc718ce311d0d4c162da86930ba54c0e34682b92061447e115911ea603000497fc13700123dc297ec00b0edd02a626280a8a5f7086c522511387de444a400c7151bb2200297cc22d1c760cd43e852f79d1e093297ac147138145668ac81710bee01948d48d2aa5e705c424d5121a2420f0a978c4bf1ffa1e447868e6d0d2d48fe71d86f90dee39fc7008ea9070a48fa977c22b1d52462489e52ed8fde0f442479094a5d712ec831440f899610dc0ba808b1a0216c42d58497081e40aa974c3ab1ff94b9e0a387889fef0e847fb52e580b602ea66cc2bb19b21da416c44e383b2138c29752e382ba3f4a77fc3b708063bfc84452e18daa152c31651d38d66474a3abc2670eae07ca96fc3ef1a3d038e07080e301694b76353890c9dd7493449b44e58ada139276cc0e702163baa615c4371db230ac77952db9c2a0c9405a474589160e6238ec3df01d20332234c71d0e8a11a296cc1131649409e8138356a5af14543ec52d580b60a1414192d3847a3852968c06706c101d60f5807488bb40a43c88fe71bf6117203ac04d00e94b360f890e0a58f097c12d8047043206f24cdc12913354b0e8018806a53f40a48018de68e97022c12f826106921d2a8c9c56b074240aa72bd0290f2237ec72b5185840201f28bbcded045a3c4e789824a82272d0c089515d844222d26e0c7910f1e30a46ec8dc09eff2af40ae8f7e9d430eb489083c4939308b44e44c3ba2ee39625a8c21705fd2c561168b6c960f08b45b44b0382423c6257bc52f0b692bd65aa81ed160d27261158aee8227044c5624833842e141461d4113a58627244198eb115ee2c0c089915d163a2b7457a8b2d074e015c7684b0395ee0e94142828325862724419823b04f20ce4581822b15b208647844b039c3e4b3c5814af7a58627244198eb100860a0c13c8ea116260ce48c98285050608ec12e8b5715c22c541d6822b224246147fe8af7253e2d428c9c25f04b60e9c8178aed15b60f0c3c887971cda3a3c6f290bb09ce4792750cb07161a4b1c56c4b13808617ac2ee825f04b608540e281bd03fa1422419c043011209e412e825b00b63a8474f8f49014220cc4188edf23aa20dc1668b0521a22c4a4e4d2c31392464a4f1c0431fa927261428283050e4b3456e823b045627249688113043605e44f152d1850609e419c8b13259f0cbc47152cd80860224141827900b63a7c7ea833916264b2e1978836a327069c9618eb100862cfc58e8563074e4b2c56e805b1d423d24050821f1dbe051c0a6815915ea464c59652cb833608ac4e4805701614b0e55292c3160a4b0c13c828503fe07ac13c8287259303dc43f52c3850609e496183390bce177412e8e1f16260cbc47e92bb0d0a4a7c15d8af4a58f0eb4962d1210ee54b0e023825b04be08540de81c5050a09e42a782048227051c08952c19baa46c295fc22b1105437e01c81f121bd4af611588e2a577097412d92b991e623f4168890ca56f3f7c34852b584764ace11588b6a05f08ac81752b1919214dc4634eb181123ac2957c15d024241c4820c79120821e3a956c159224906c60cd8041036144e689c878f21953ac60218eb09d8b010476252ab8e063c3c8adc11f22493c0e6148f02a27337646eb88009eff056412e8261157a2afc0b3811b08862b3a089c283050e097413081131efe456a599d1391d0d272612e826102b205740b38af513922cca954c15d031d4a9e1d08f6c910f0aec44352a5826e4112758c25f04c20d24758529f82924a7a86dc3a700a2436c7fe45f7888617da4e4c443023526ee4e482d113754a8e0a5929ea543131448350c584364312768c0c11da14a7e21e915aa2bb053433d821b22b9140e2818f36a53b07bc3944011824200428c9c125232541860069060a537189c35e4f978e3e063a008cdd71f2e00447bd4f959f2a1bc294cc6571d5540262f29008a52f003c7e144e189c214b294ac13718354a4e7978114a5230564166818c9c07380c22f52479f3239fc923528f82e234aa946c171017549b62218171093139de1d0926c956b39dc6608ab4a4e71dbc7fc9028a16f057c7d8842f24e538160af8e049eaf0ae40ac8f56986b42dc61a876e9bdf00ec6f7476d885204943b64def83de37ba7c2c3a301163ef421e81491f094a2e0a1866308bd4a263258574a50f0fd478ec3ef11191f662ae83b10b421f5c3ec8dfb0ef23c747e152859c3e037237dc6fb21b14a0e608818e8f731ee47d850b18ac613bc8585275828238ec93a86f6924f1354493528182b2381293fc7cb0af51ee68c5871d0f7149f603e827d1ccd49ee2f2867ea4f3010409a826501a103960728410836309940d8527799823e62080ccd3020149d67009044a4e71c543d88486a4e30aa40424b7996ee2de414a4e3d8bb638f2937c0e102f949b633d923aa4d7123c2064de39bc646c286bc673247519b633690d6a4d3052c8cd4dbb897e36ea933c5d90ae904160808105001e0e1410951538986454a76ac4b922a520060ae88011da9327e030836906bd2f6e1d383c097af327c54c8c828197032c1fb41db8c8e076c14a47f189961fc25e9cbdb17a612c45eb52658572450a931c65f17ed49861c98474a4bf0eac64f525d844a3af292dc3b71da5271626589c4a4b30dac1af52578cf60e842cb525586420602929c3210229)) (q (ReplayFast.packedGroup 6 0x4d7c46885bb16ce372c4f88cf315b22b0483392a293e34d7c46885bb16ce372c2ee85eb0a162cdc0f689f0a2bb43645824dcb95a62dc4576822b1d5a2c348ae81e31b96092a8aec04523852d9e2e085bb11a24d7c5b38ad316e22ab48ae8aeca54737943e587d31bb2381c5c88f5f9bba024a5b3cadd154a01349948ad11d9e1be43788e7f0ac6375c6ec857d26522dd4754865d16ce2c5c9518f5f15f54ca6562915d84563a5a7f3c3a91fcd234646885bb25b13fb63a48b3f9bf63af23aac11304be096c0f181ed161201143aa81bc91a3234496c4b2d9fda379246cd1a11d2d23469af828504f2234446c820523862cb246cc5eb26be0a14468874b0a5e177428482790b8218b4045805b1d3e2124423884d0a6e2cda468c5dd26be17ac2848b3f050a09e412d915d008a080411088b511b223448339328a2bb005c9b1915c93e3419c11089f0a6c709e4142935f040a17742f585090b8218b470a85af26c207c455253619192231c29b88c4a2bb4d7c59b4b2d95424572439c7d317223a1a2f0c1e32385103e1cf85c11d620a0c1438edf0bc23eb4207817c8bc3177485090d304f247542f0828701120a0c130804300b6340432385e70cfa2d24596865b066a21ca556c113155a16ec55b4aa1a5c20a141418279050e2acc0f68aa0a58f17ac2ee92c70a1d448602391cca13f0eb48904af984ba09842108429213e2be247fc3ad006e447a47dc8fb059a23fa95dc33125754d7e2df92d8a58308ac96087e8a6bb08ac573535b926624d43538936a6b30db407c48cd8d4e23329abc319067d4d5618e869ea52b04cc94a535182664d429a9c64d1bf94d465fa812b1835269602289a4a5df011c04e44538ac64bba228c45308a145567508c76934300f44d04f4586360c6497249dd8d4e1b824edc043148926960fa89cc872f01142328080871f0e3c1cb8596934749848aa849a9343050471d8f4501b514ee29d89a513b914ee29d89a10a6e268a29dc53b0a7a276a548c8ab115a1a9c45449d3854607240f944578a6a14bc512445593aa274c29e899e88a71154229845715251156547845515214d3e9a7813d024632d29a7cd1f024a32aa9a6c22b230d49861c5849aa3e734a469084b11a39273e03591f2939b06840e049cb871a4982228c9cb139e11444e649df8d4e28ba4d2c9df0a7226929a5c415107d4d2603280b483a7104c41f41cf83a6073a90fc03907de487a9a3c04720953e5e0ae88051f2d4d166eb871f199939d601b8e749dff059c25484231dfd4d0e2d8823ca68315cc1cc4f918bee3e44695533f86fa418a5fbc65b17ed4cf62d78de0a67705645e2915aa253059c7b5912919994a6694c8f80a67303a408a525b82ce496a80cc5c71a492f1e80c813b178d4cde6fd8fcf045a4cd60098fc2a667059c7e347eb80b602dc03f808125b6038c3f541cf839e00ca998c64b0d3537fe0458dfe9fe312fc7f88ffca65f1a54192849aa65b1fbc05a8063082118261588608a5bf00ec0384b9f97aa4b7c5cf4bd583da07ac5ea520d89de356a8dccfcf0f611dee257842f02be0ebc8dc877b0f620024906532b86920dd266fc48f1f3518be01d862e9993332470a435b82ce057466f40ef9b6a00cc1ad80ef082103de03780f6a65306a46795327851209ec0ff4a4182d62902234c4690fa51cd67fa87351bc944e623487aca2370eb489c4bdb9fa6400c5ed46698cd2160c33a911aa64b015c7b55277a4ee42fa889c13722254c8e30687c8847308e405d532187b60f6408c4fb39cde1c347d94d37846e34da837c6390cca41bc15e531f8a7a06a48e9531d84fa0a3c07b531b9eb6400c8394df1807637c2542ca8525c307ac96fc1f119e52a165d681ed1735148e3578a8483ef07dc291513f811a44fa389c0390e253cd61a28f348f8b1d2c3e247ff87721ffa272c50109c94b5e15892e0a1570e6c8554ddf86da377a87ec0171f793e2607690fc81d303a47c44b6382262d8a834c57720d13e0e0468f8292130ed448450c7876a431a87dc13521f53ece01c8fb28e33473438c4f8f80363e3a7dac3931f691e0e2b2878322c14aa63258398a0b316b424b50118976416273ace75203134ce25b8d329b5f00e425b9010924b1b943b74911a14204740218e851a3624449548c6500ae3dac69084cf099634a468f83f525be22346d785c51a4a1a0c32d89249b5f34a46918daf0c4e248a954c3cf217124467428d1b073e010c4888c652172340498d836d044a12ec26384af1a46347c6948d21081e171c69392d71a4924467428d1b073e0f441b68d231222131c69485c11276349a488d0a1023a3a1468d80571ed634844888d1f1f5a1fc4655871f255124462258910a637346c85c8d0106da348c6d989310a2a349c2e08d29067a2f3298cc55d076a1682903c345240d377600080051bb920063c888010f1d3c5601d8f148a0707c485244fd89fa140a272c1a30a4e139298bc1eb2149444e01c84b722254c564278b4e9f8f0ee47e34b87970e1c0a034c069018e0d7c0768686a1fb123c7854e499c9242223bed0fd0efa4c4e28a855d0762168283fd07f18054c4614d8756a61f4b6c11e530d87de306a542c6a70d5a2a12985c2ad241d3da660b805717cd3cee1d98a348eff04dc7b446ef80a243d43bf86ef0edd16ce2d981dd09c11dee79d877b1bf1) (ReplayFast.packedGroup 6 0xb4414f81ff21ce0cec49d8b1c80db103c96c806d05a20a7c0ff90e70676272429a82850506090c2bb850b07720c3404480430a9224448e18af48a931454475430d8aee14d42f585dd0a122c743df85150619142e2bb8535050a0a0c121850b0f7e139c2a492a315a9152602191c28a1715dc29a85eb0bba142c58781ed09de27f219dd2d905a207fc873829f00da0a14141840f04862b844e4840f15de14544ff8a3d03da2b643df84e70b1a2bb49898fa90fad07fe168829f0a6a01b41428283081e090c96c85e70bba09e419d854915da2a742e381f10d3a18b457889c9140a07fc50083cf0d5a27ea2a4c2d1053e01b41428283081e090c2a481f1139222da2a4c33b05a20a7c29a82850506103c12192d90bce177413c8ab9156e08c42e3869d0c5a2aec2a1c1ff079e23a447686ad11dd0cee168829f081e0cec56e8aa503e201341308ad513923a5a19dc2d1053e14d4207857700da0a1414182430bd6177419d850922410cee29a840f15422b7419d84ef161e420c130433b881e15dc29a85dd0bd6142c55089c913f90b4656e92d9081e0a142f585331b3a17142a1851300da0b4475887bf061a2ddc1158b0d0772440a186c40f168a08c41dc855d0b421f5c614915d15890b46552840f25b236742e485c500da0c3214fc06d25b2103c142828304f20a1c14f82d10b92171c5b98aeb15662dc411883b91bce013451a86ff0e0a2a846148e6d1d1e09347678ad12242011c2738deb0afe37d410a82cf162d0b4614f840f25b20b441e7833b050a0a0c12185dd04f20a1c2e28b7315d62acc3168b75139201342b288e911da1ab46a9433ba5b20a7c036840f15ba2a94186cb45009a08c4130830d049a07ac6f386ff0e0a30a473687df1d9e0cec19a8b1086770cec2ae87ff0a922b5c6be91208a931aac725433b96f62b4c19880471a4a08546f5430d809a0a0c2f3869d050a09e414387490e8e39b46ec8de720ee02b45bc8b7d02b20dfc1db8ea916da0b6c5b442d1881e0a0c14282431392239214fd2d921ce0a7c168840f13920a0c96c828504860db447242d1881e2dcc5758b5519e63fa43a18705100d0a7e96c806f00da103c02287bf1bd6163418691c3034e0a1414182430bce177413c825d04b617242a5833b0cfe152414f89f9149e295452e8a61053617fc168429f84ba096c2ce829f0bc2294c52c8a7314e20b342fc85548bc30a7c12e825b0bc229bc52b8a5103960b3c2ff87568bc3097412d86b323a634a41678a4c8b3b27d450091d3140515262a482450bc22c641188ada8a930a0c2f3869d04ba096c2a48a8b14ee2a3453d8a89143a0a8c2f982d185a215560e587568a93152448681c904ba096c2a78a7514f20a6c2ff82d10ead153e2f989d30d4e1cf43fe905c8a93097412d8a09141a286450d82d1249d0c3603687bf008a37ac2c684e7042a2b74207830d15aa2b4c2b28fdd24fd0c3695180dc83ff299c51d8a690b1a14dc532406d881e4b640f1806d04f20a14102830d21ce1522036c40f061a078c96c85e70bba0a0c13c854f0b9217140ff81fd00da2df455c8555067619fc95d8b188aab155456a8ecf0df23a3c4e4824a8aab011c10a916c83730e7c868406d881e4b6418685550aae17242e2806d06c2012c0f182850506090c0dc426184620ee451a41b98506179c34e89c9049623b447588ef0e9216747368a3515da2bc43538e2080db103c96c830d03fe07f4142828304860a1c130806d139220bc41581b9119d07fe142827903fe439c0f18549968a2b743178b1c861b15246ce4055875615743e587a10b3e1f4c1a88dd904621ffc7df80af049a13dc186906108fa015431d87608f870eac2ae859f1bb208c43ff8fbf015e093427b8635061a418423e80550ec11efe02291cc8f1b137c3aac7c30f7e13e2317c057076608c451a45e184ba096c505825d04b60b3c16a8a06881f17ac2ee828504f24d7c434840f0bc215dc2dd85b902262ab470f82050c5a2d845508b090eaa14bc5a68f530dce1cb4958862e8eab1784434840f26be09e41428205258e17842dd8577022621a42078e1f16124d7c5508b610b7209e42ee862d050a0814556875500ce38542d793608eab00ec03a8ae68bc3103c9af85dd050a09e42f08b63155a1704102862d16f62dc40f88627119117869af8b37081e2a94434840f26be09e4142820503e217ac2ee85e1104a022402391211d3e139c0258de500721e322f0c50b20ce2312207c8691d624d7c20780a710e617840898b61169a4d743aa80571e751786758804301122344027822b014e0a14141823b119e24442f0821e922320bc51a804b1d3d23465b18eb11626234457a83b3166e07b49628b0891a309e41428201014e0a0c95a4873881e029c9af828510d20a0c13c85bb0b8221cc100823b25663ac457a88d116e24b0467948d183da2c12439c5dd0bce0a0c13c8b13067619fc48892bb1691103e434935f02262c9456e82790bba170431690d3214216ec02180891dbe3404207805b23aa16c45bd8e9f106e214c357884c90d34b645b385c10b7623449af8dcb10e6078c55e88690456092c3a48747185237ec6ec8f5e90d32bc419a803d10d121ce9af88d10b7617045b38dcb04be096c4f880450386139c4398abd95ae2af47bf83351df12b066e28fdf227921ce4398de493e3))) (q (q (ReplayFast.packedGroup 6 0x10161a484051a9529861d988e894bf1c546fd9250880b10141a18e711aad101620283cf1075101652f838907a20db4202881d86960d244268417103a424c41f4a5f8062007c013802f0d8929561a48d4a868730941a18d5714b242848698359106e0cbc694814d14a92966078881c86870d0c52c801f1fa90d0e1a48d4b074e0d0c6b98a5907861e4452f814d028e358474a8cbe94bf0e2400f809e8c43188414682910c3e3aba52ec389003e0284178809e94b30cf49658d2894af0dbc41d4a559ac20fd41f7883c880b007c013840494a7022c2209340937b09fc72d49bb80c24962166c9bb059a0b544de4a51811a10f49534a4f8bb649ea526c429025634ca51ec3ef096e106a1f1c3f507c528ee2828c1e946b49d46b04a05826a281250dc43f2191286622090c8941b08ac63d446388c611ac39f4a0b84c208c40008e0e82c30e9c20d816107810aae15982aa94130ab4734405580aa392a503c6b30d5e28e235fc6bf04812816099813718250176046805d23a1280e22192f294030c6c18c8d2a93ff03b493549fd8ac61d4a4fdc46b058927e62d58a96858b1b3c71a410d821a0c8416249f58c0e4b5a4f8c43708e5274e9548a268eaf180c0d48756939304cc08f8bf492930f3c2a6836e9223398c8bc452f89c614bc1a6803290030eb440083c491df35749068cee91db0cc490548eb865e04e464448e98456447c2b180050002083c6ea87dc91a334040e891268557074415548c583324792439c3ad1ce521a63cb83c8905f0ea458047fd83da3fd2006cdd90aba1d7c0068fbe8fb30db41e845318a6236cc0ef8e14895b08ac708441d8c4e12b420e47bf8cf619cc2e54783807a07c46ca87288eef024c6ed8fbe830309fc13d81808ecb10dc2668c2b08d91d86211865b1e991d4e7f6824a8e974c9c64a473d8c8a3bba37ec28904f60812052c3a3014919fe24890a88cfb0c6c0c043638d1636342d283850a26120c1fe83628c93129421190008c77110c08a462f8cb63a8c5fb462d9f321f2c3e98dd917223efc0008092810701841b580828c171d9472745f983d6287a2f6c43f073114a696d817c80d701ac29483608bd733141df45e18a2a177611691028b3b145411687d88b3701140fe91008aab3c4c7f4454b8f2215266fd8fe888b3108c761865b094e11643e7454384621f2c3e98e7f00aa1e841a887970ffe093435890be8a471be43a18fe881bf037c079450b8ac6252222bc3792129103e2dc84dc87e7011c04f430b84a60c2c3a9826686770ac4316430d863a26a2155c325236d099e2ff82d504cd09c630582ab04e10ba606f8fd8858b0ba416242d1829a42f214fc403070a0dfc255829f0f6a120c2cd90731fe60d4a14fc79520e509e623383f284bf03047bb4235846a00fc3f6425d95f2108c5ae425b8d1642da0ffc6e70edd03d6211911c80f3019c8a7406d80f201b407a8a9680f34b6403c806d081e096c13c82850b8a4b5410285dd0b8e18b412e81ff0bd61774142850f08ae2cda12ec28505060b4212dc06d081e0a14141830d25b201e42e2837483ff07fc8e640f5850a0a0c207823c80f303d403c8ad3081e2ddc03685eb050a096c2998b5704ba2dc428a825f156e3404424822522e23ab4586425f806e48ba12ec07904b62d5c07a8ad325b201b42e48b7b066a3a1c37c8e8f049a08946808f51156d096e07a807915a6103c5bb806d25b21d2c01a825b0b922dec19a809324061be212dc0f500f22b4c03692d9081e36745b890e711b22ada03cc06d0506103c142823d1a0203d48268e151a56005c0ac829f04ba097c03c8aaf160e3b3c37c8e7f1d1e3794273825a80f310a4097806d0506103c142823d1a02158c03c850b157101e696c840f006e3b3c75586f9167a196c3a1800f1bda2d6c5be80790b922dca12fc06d25b20a0c2078285047a340454d8ad515962b341d8834508521bf43c1865b06750976207806d01ea4b641418285047a3404826829f1c2a005c2f585330bce097412f8ad515962afc11685f711d61a8c567851511de1a2c19dcad10b922b5a12fc285209a158c12e825f15722a7c5578aab0bee38ec1a28f951561097e142904d0ac60a0c11e8279050e097476786f90de239fc7478de509ce096c583822d15fe17dc5ad90f71629096e12f825b119e092c8f28220853f01b4141840f050a08f496c8d2b0bce17ac2ba808b0736332421e8287053d03d696c806d0116103c2f585e7050a0a0c143839f25aa08f42ba8e151a56332400b904b021e0cec14f806d25b20a0c2078285047a34ac70a80172096043c08e842102b241342f385ed0892124424680f515722a7c285c50b155503d696c839f00da0f44141840f050a08f470a8017209634ac13c811d02b2413414380f5040a148c0f892c88a472dcc5aa8afb0a170d141d8864881eb177413c85ed050e154c1f980f5130d0cee03692d90506103c142823d1c2a005c8258d2b04f20e7c05091d50bce17ac2ba808b1992043c08e842102b2413496a85dd156e2ddc57e8b57045a15941d88fd70eee1f5c8b085a316e217245bd8d8d16d610dc246867d07a2148c19a855314bd0c3611e8d0085a3005c969429f886e05f20ffc58d1bd501b61428283081e090c96c85e70bba09e414382d1053e14d44e4806d03fe2de42e3869d0c5a150c5be41ffa5b2) (ReplayFast.packedGroup 6 0xd140cd903f04aa1d9c2ac8ade94b3314452acedf02b2063a07ac4bf074e0f1407a8a5519e2328c7d58c5a81eb0d141d384bf01ea0f1252ac791074e0d1474a4a5384562cfc37f4a27828e44ba4e9c32f032d26a62a58ffc90f321e484f8d5c932b3f446ac487990ce33bc6ae83a718e6156668082250ab246c243bc3a7068a0f143b387908e2312fc1f78e8d0e220352433c86710f221da4a0c3fd0d8e127a226c24b000a003c226802701b124263318eec8c37186430d83528ecf37ec736819b0ac6379471091b11f9e40fc7f284eb09e2196411484250ecd21e625f83a707821e4473683a7068a0ef47108fcf089a0dc48fd487790ce21d686d8bba90e30954109486f900e08c495b486799de44445da485d874e0d147e7842b1bf639b41d38345216638842b18fcf215a13ac27886371cb9216e19791e090b308b47e145698ad21e0241ec3a725863ff2418c83110b220f42db8c1e907b044c41e85b7074a0ef459d836f104a31dc7e8911b1ac6202c65c483d8b6e20f467948599062215e2db8d5a909b1e645e2918e9063213441884bf1846300c2a583c8906320c41d38ffd0f2e3a3c42983a500ba0e9c7fe8799178a1e446fd84bf1fd248046934853808633dc7ea883690630e9c4188ffc90a3152c771484d90763b8a424c32f150120f66ad883d1771211e6fe8398908b3e74019483fa1b62e7241ed0231ff237c241dc7911bf6357c7f48cee906320ec3c98e6f0f2237ec418483b8f2639bc5af8b9c906f47a467248319be23fa45de48299faa054a412c0430fd52086112913c80bb086c784401f803e017240ec01f14a5205600f89d28e7b007c39e40eb803e03aa174c01f05d1037e00f80de839f007c0e7480d803e37fa077c01f01dd202e00f8f548e8b007c3a247fb803e464a27ec01f09f91fd600f8f368fab007c74f4645803e19123d7c01f20551e9e00f8a268c8f007c3234759803e3e0a3abc01f1be51d5600f8e788733007c1cc4033803e00ca3a6d1b1102a373239dc4ef16591b5611685651e410a9e153927089c7138c2da410984560422347c057074e35da084c2bb085e05ac7a186ff0e2a37ec34781088da312dc75045eb87de17aa365c7911e1a2932361c7910f1e37ec6ec8ded00163efa34fc65f097a330c843468f801e0832318cfcf20ad181e0608cd48be3007c7d68fcd00b6010c76f80b70112387c8c9817d04fe038c2db9184870f007c76f83a51bfe043c7a442c78ca60b1a1c0c381070d15668a883c28aab1e9c38680d48a5710dc80e450d89be1d54856437b8cba38821a6c33104a10d2e331857d041248621a4cef106623b2a1a1c22d03d6155216ec5130d160ff448442798f5e1d3213ac7f706f609e413a903481b71aac357894081ab036c00180d483bf1c547d84127824e1d8c72741d9803e07640ef803283b7007c19381da8553007c4d492a90d3d0a8e1a284231b250a860f68b9c85372f740f68ba284cf0b5401841d3811608fa0d4c5f305421854406868e80f709fc61740318bfe099c4058664805f051c862402785361d5a00fc02f14ba009c00f883a804f00c4017401f869200bc1e7836f003e009c1b890dd0eb206a2017c07b068600bc365881c835321349a5883c80f701ec0e98837035221120e9c02f0c0a074c42242798bea14dc30a41d380f620dc01786b105ba214a0d4c6b7109901ee01786d10ab100c6017834b04f100be428855900f6007c0138a5900fa02040378759006200bc36986d50c0e154c318850d0be20aa40e9886710f221bc43881cb0a7206a415142a980f6007c0138a5900fa02040178553168220f2151c2d5262100be017884c806301ec00f802714b202042ac8849069a0d242a3852b0b820dba017c2a300f62964018802f003e009c362807d0eb2105c41f42a380f6007c0138a590ab202041a486d7079e25241b785350a8e1b0c41b85590d4a21442f9905d0ff61cec151807b003e009c52c807d00de211c42488290faa4c7c81d88211062069c17b82a88fab0b5c35285f30c2a1fd43ea86c710a618d409b86668d8701ec41246078c0e007c013808100fa15442864391861241ba03dc3490696156452a807b079e1344267840b0ab21b4c4268877082a0fd443a438984fe0a3c102407b8ab229541c483d100f6215c361839090af216c4ca8859153a215a42dc85b10ba105c42c439187220d2c1a4840b14cf2f0c076849a80f70e2452a83d114ce01ea54fc06f06e92a76209885a94ab299c52a46c38d862076018801f004e00bc40e86c480f701ec9954a9b8072482253ac3931cf90a1e1438a74951b0c9c9a145ed869617b2545c61f26a52a261d2911494f70ebc91b4a79807a490a4fdc2fd13f529de1578e66938b0e6c4e241f7846e07da33fc3dd0cfd1e161de906884b309643c24a7584fe49121c6c38d1f6929ce09b8f7094e300e40684a69823e2b8a321c133181e04a45fa42dd8c3e190c03682dc8ab329a42ac4a5d90760d242a983cf06dd156652e8836838715640e14a5d94ba0cf41c8802f10520d645384a5d94ba0cf218cc319047529c6170811913922082537cd1d057632ca534c335068509e6306827884830ca41204a0d845a2832533c5571075299613e8e1a84cf0a641334a5794120ab49ab85b494ab0d2452b4405898213246a64343868629542028f51177d)) (q (ReplayFast.packedGroup 6 0xd5e3c885631cda379471086610f1e1dd43c88dfb0a1a0d5a1e9c25b213e0f4a21ac4c524010f4e6ad825b07a607f41d38c731dbe340402d8ef71cce08942628ee321661e5c2738e8f23061a4468f43d38b320e9c1a28b2f16562ed43b990270f221e3c2b18e6d1bf63f3c3ba90210afa3fbc7d285fb09be18a43e3863707a61e1a12dc25b086a0e9c27d8ffc886b10d46de83a500ae4c6c6db880b0b72336c6df815d09922f6a226c4410ae60e6221ac5b71ab9096e12d8c770b6e31e212dc43504b6069c1d385b710ea3b7c02d8ef71cce29dc1fa82b7026e0fbc38889231fe2474c481443590ae35720bfc1ab086a13ac226817f0c76071c6af463b98e631ec1d38345232a31449788c65042a051c11f8a0d026e269a275c1ab086a4a14226c44d17ce20f4611444d9882071c5f644358c7606ac21a844d1846307421184bf09d60f2231dc1ab086a306c226c44d250a05fe0d383ef02fd13ae79a879088f7486c23bc791001611da226c44d077a356c6af8d59096641cc3c887970f1e1f7c3ba847b176a016c77b80e5124d11ee1d383451f4a08b47e7847b1b15113670f8d5c886b18ec27581ab086a113228cc2252365113625f83a7068a308c2ae9195217e2fd43cb92f102e21f7c94a901516fe4b9411285a10a3242fc3cb8e8f0f2237ec3748e6d21664cdc710844d10b118ee0d58435183513c6002900489d706ac21a8c1b097e0e9c1a2811321b6308c6108c1f15922dfc51d804503fa0f242b287910f2e3f947478bf523d205c460792e5042e20cc0e089a51e5e09ac0d191a9248110d621a84eb09e20e9c97883a71ffa1e645e287911bf63c341a2863b232a19044288171028e4c0a428cb8f026e1e069568ede8c832e9c7d58caa8c772ef47d58a4d197913c62758bb51dc63eac76f8799267632d2275c43521b60e9c26290130782357c002879108ef37ec42c417f898a0e9c1e087911e1a4a2c3c9879d026e3eec388817f083d10d626283a7202a10d41d2825507822eec3cc8fab1dbe2f1465d8159024a063a21ac3a71c3e2eec6b88d5d1f563ff48688cbb0f1e38cc692425b9c3e35aa12ac3a51ab906ae06b8c1f04aa035c07f825b0356300c9608be68357095406b80ff04b610d426283a707821e3c3ba87910b32300c5638ac30356307221ac4c5074e0f043cc8bc50f2e3a3c601911116fe16f41138c2484b7096c62583a1086a2fc47e88c45101620c45fe44358742022c40687fb087a31148918bfc84b716dc6104227866a44f411292e502b205c44e4819281ff035c60188511845035e12a825b002b035c00a822701fd1006896901e844f15dc11383a312d909660ac915a844f13141d383c10f1e1dd43c891110b322edc5518aa70357100c42e835281ff00541d38cf1098a0f043c787750f3e43d453d8b9d1f5a328a06bc01501ae131407f8d631d4e2ac207fc0ff1d4e16dc55c40ff8b6e359206bccf30b6e33d200ac0d7002a03fc1d180890f5e156c23c859908960e9c1a290710f221e3c7368dfb0f0237643ba92e3211211dc200819b207e190421a87c7215a15ea07fc3a320e21e3c3c98dd91cde4b8c65181491e9243cc5ce401581ae02243fd8ab7002a2eec0cd8fad1d8a32ea07eca530fd1005606b8ab701121fec1d3803b00ae0d140fd819b1da61b9c00a815902ba02f465d81490c75035e55d8aab22220e8c04487af0ab611e422583a7068a13141e087910f2e1e6473686e91bf63a3c5e280fd15be3f3c8d890b30afa089c27584f10cae18dc3b28c7d066a19741288c65004e06ac0a689cb07ca096406b40fd874602243d7855b0ff625b46fd8e6d074e0d140cd8fcf236215f481f82250cae0ae43b29169177e2e3c19a80ff01fa064a555c0890ff62aaa55dcab701121fec8888ab9874625b45dd4ab781121fec67a4ab38e2a37ec0824ab187462ee47a48fad029a2ac252ecfb1171d096e12a825b14ba21442bb8aaba02a2a761d1896d173920c6418907094bb33dc8888bbd07460e9c2628fad1e920f0465e814d0f22030452e8d2692db3c248e48f4884b7095412d896d038e35c252ec6e924f125b612a825b038e297467b8bbd098a3f440218d6725f610dc693832f04ca04d48c787210e3e1ba45098dd924f20b649718fd3017a0ae48998cbc9063400c971425b84b620c44288d70909b0cbc42683c8906333d412dc25b12da444454e8aab1f5a276c4184ab19ac6348c6bc8cb8955f0994197822d19b12ab62598d78950337ec5404a9d8b862ee24b6c3bd12da086c19e8a9d1556276c550c4db15412aae4288c7a953b29744b6821b15392a8642492a093b7010c0448fcb00b6340411e8b5904fa075c06f807c92db0ef455089db01e20dc44b64aa194ba2a741d18f08953b2ef45df8ba7033623b2540cfe91941297603780f1077a0dc4445425b99e6170c12d48319dbe34047e6911884b720c452e858515022e747d6825a95030e8c04487ae94bb0e8c7848b9c906301444188cf890f30a4c1468179242d219e7a28c949083443478a48318ede3fe4774425b90620e9c67b8ca319f2096c6784831899212cc68b47678cb621047fe42559062095443c84bf10ce0e9c6018ac715861d9a43cc83104aa306a43bd1eb1495219e418825518411d9e978887684ab037443c88670da212fc1d392f1078a1e4407a8dfb074e) (q (ReplayFast.packedGroup 6 0x5460d8015069e05fc01883a71ffa1e645e287911e1a12fc29a83bd068a30841b783f5252a0fbc8928d331f760584547863b02b210844a08c24806315dc1a7817f074e3ff43cc8bc50f261e743c884bf0356069c00a8345252a4c3412a92010e223fc48a98031032d18ee61091fd183915e633084ed0af1095e12b88708ad310b42b44629877a17322c3c01b211d14be2b7863a87db15b48f641ab9ce200540d58c0287cf0fb41f3814483b30764297440b87ba102a279cc490ff6310a20fc01518450fae1f7841e84ab109c2b441ab89e606ac1f583a7096e0f043cb8e8f04aa39c400a856783da15668b985b9184913ce1f583a7096e13cc1e043eb87d606ac0f6868e87d709547388015098a0f243c7879f07d615642b5808b18360e843d7880d183a10f453d8bf48ab313141e484f38f2237ec73880151fd2308a1f5ce71054300545f34255854209521eacef30a5605641fe8e491fa50a8639d81aa84ab39c4106c0151841030e06183d483631bbc60e41ab9ce20d3c0d5416d833600fc1068ebd0c7e0e142b390a708b617f41f587710f0e20243e0866509e606c206bc16d1a5501760a48254802b017406b8fad00ba035c0a483a307e6005207fc149087a0e8c73b84730b0e3a2439f4015802a023c1de834f054203fa00ac05d0746035c0a483f300ba035c7d6805d077a0d3c150801487a71c1411592f684ab0e8c1f940f5822a006c7de40cb81961cfa02ec3d304aa017407a808f069e044c0bf8773213e2cc463990df176a3eac6ac84b30b3a2cb46af84e71a023b7c2758fcd02da34dc09a91bd2306347a227d09f18e5017602e83d3a50a03d202ec3d301ea017484f83a701f601bc1a292f1089e0854513444f98ca19042b186491a410f4e07a83d31c3e21d21e9c0f5011e0e9c1de8345069e0f4c81185350f220dcc02e92f10c5208540a3844e81eb035c81780f5106231cc41983a70ab235741c38fab107620fe8398d589067035c07a883113561cec6ae83a5176a3d4c6f78e6f1abe1e4c40585b91b760f22418c0f519dd1b6e5e2920081eb40bc06b83a7135603d44188ffd0db612fc02180dd005e20ca418c0f50a6a035c1d383bd069e0dcc10184bf1ffa1e5c3c98e8f1cde215c0a3813703da267207ac0d7074e20fc07a8cf51ffa1e5c7478c5b070e214a07ac0f5107d1b6e27784bf0ee61e4409b86da8ffb00e492d478189de1b6e1f7910e85b3158c6e641058dfe1c546fd810484b71b6c49240d7a02a095406b8355074e096c1e187971d1e1e445098dfb1cda0b643c08cab074e0f0c3cb8e8f0d22089468080d704b609541aa909f10b51e0612a825b074e0f0c3c88e6d1bf6284c3cb8e8f0f1e376406b82d90f322f1408f92e310621e041aa8c6485b32e3c1aa811f0c52011c19790bb03c6379415d84e7207e3aec16c40d7a02a0d3c04780d704b609541d383c30f221cb42bb8a9d008213bc3fe42a18a6a217212dc255054228841aa8e1f1a4a0cbc12a83551a4a01443b781350dd63c3c12d4a21869e0a84047850301ad2856165832f067a28524e9c14d1e91216e627884d898a2132150c85b0542387c65d485b85422e3c65d8043069e023c06b82550746022497d885b18a23d242f8811d1956274c25989db196d274e1e48799178a274a42dc05712764c6c65b87fb197920c62628ee31822216a150c25510624a14150443188623ec2150c34f011e035c5298ab9069e023c06b8535023e0ef451092fb029a010c1b9820305422672510c34f011e035c1d38a230be2288467b86d58a2a1b52510c3a703da17845108d2694472e9c5118b9c94a72e140218ab925f6316c6328a2383da28823e3c7c718f1288602090bb04ca43ec3a44431a0fa0f2212ac05d011e0d3c65a8b2f165603040bf811f202a2ed412a87730f221e5c3c78e6d0e2a3a3c6ec92e318e63b7c6808159044a040c348843308622cb4710913d0bf621de27486e284ab017480a8bb50086357412a8876934f2e742778bba80bb26ac02e89a721be1dcc3cc8bc519762e3c09b84bf213e296202ec9ab21be01741d28219134e3c245c749c389de1e447368de490ef20a47a4405d935601744d38cbb0e76328a02ec9ab10ee0e943b987971d1e269c65181ed2176017465548778a6a21da4d5c08f069e05fa4d3c3a70d971b2c1e1496d80860e947ea8153013d249e1b988be90d33a3c2598868820b057415d8123020918de31b90ba889f39b47e78e21089e26aa43bc3bd069e21761b98203117e07c415048338f2e3a3c1d281ed217620cc632485790ae33945ce832f03e228549028a2090af3d4c0f690bb174d21460f690ba907b03e451148339e92047427547c7a1d233d231dc44107310dc609a832f06e118de7648ee28c5340545d343718f322f1412dc4c5032d05fe1b881ab02fe096c60f83bd097e0fd42de84dd261a2482286c84913850f4e1b883a71ffa06ac0bf825b0f2639bc5af8b7e86e306ac0bf825b18350d5e3cc8bc50f2e3a3c89e8ae9239d096e1e9825b0da20f4c12d83a7068a3ff43c8837106ae158c7f2905318ee32e47d58d6286af0e9c7fe8599034e0d5c5dc437187a60e9c7fe879104b60d141b88fcf0f2239b425f8e210cb6113c27584fb8b7a31f2275c799178a29521b8c3d3074e3ff412d92f1097e16640d383bd06ae2e9c10a837110ed) (ReplayFast.packedGroup 6 0x360c820803f02ce33c2332cc1d21964c6c3c8800100121ba453946499f3a0d92320c135199909e625f8278815316dc054463f8976097a31dc849114102a605483a7805234fa054c02901520e9c62e824719490e9e01483a7190a13140f683c90f2e3a3c8b985b919150e9e0548029074e331c123c15d04564aac83a40a9815200a410e8247180a2ccc62e4247805208741238be90c3713142564247875a087401483a70df630b210ec043005d02a601480a919f631fc68e8d7b065e07b40cd822b048e1d243a3872d1bf637646ee91ee815300a410e80a918ba339c9a68ca4815300a430d8029043a0e9c6988cc7065e048c11580a8874f13141d3441f8456059c45e421d883e087230dcc67190a14360f68636883f15ac1d287570a1a052401484c5083e04d468d441f8b72107a286c36f09aa131448a441f867a136c286421d843a107a2b4c3a90df514660f68d98874f07b41d383c889e708ac7f044b9896e12b676d90d888eb41cc6c8441183da12b21d3d1090f2d0e0e1d483ad1905080602d92db04fe038c100805e84e70aec09889b724621da20e7c1cf0401093e10b914c841b19147154161874210f440640fd8de2025c01f8cec805303f470f8161069e15ac12783a10f5e16dc014416182c2005461b824f074208345fc843d101a3f445f5420d802a058461b815f1f62047c6eb871f0b7213ca07ec24f02c200541d080fd041a10f4405880d18be0e9c1d0843d101a2fac0a4880b191e317c1a78043005e3474132832f026a09cc4da807b08220e0a139c3a104e6184c33a8474874f00545c48ea7191d08361a78015041a0e9a24ec373141d0e9e2db83a6841b03f41d08161002a15ac106808900861ebc97d8d1d0be2315464784af1af104167878ccc81fb03f41d0880b0ad103f62b583a102c203f408280890f5e005424e8bcf21d2342224ec4b9002a32ca082c015180e43a45c140fd82c20054106804325f6347408281671fa61c0c3da851901fa0e146fc4105802a0584106804325f634742b583a101121ebc6688105093914660848ca689e7465c61e44b980ae12e20b0c51909e605842b4c0151fa2353a28cc24f09e6005463883a10ad61d5c5818cb289e7093c27983a1101a10f400a8403095e1ecc65944f3874215ac04587af002a353a1c8c3910425137e19a84c103250e1e1c3896c8993030490f870b0e51093e2db824e89733824791449d80ae00547ad92e319a111461d78403094644d213cc167219d093e00a8d4d002a354412782791e7e083213cc24f002a387c67681ed08a2347413c847b8b72355a228c0570766005423d804308a111ee00a829f069e0dcc101821b13d911460178ed119650f4e1e987dc87c304ec71d86f90dee3a3c787834d866a09343c58192849f093c00a8d50849f0f842dc8577069a093a218c13b20210d3600a834c87c315dc12785b9002a35340478015069e0dbc26e83f508620f846ab4431842e16440ab845087c31304525434d99da43640f68d5707c21be213cc3310cbe12e4313834d04f21af220fc36f11a9093e1278c79049e16ec0b042a1897604dc3138fe305420faa1f0ce8f22e5093e12780dc85431e74391424f849e16ec150435783d622fa150c2a1074a203400a834f1c3e0d5c1d3c373053e3cc21abcedf1e92043c0a9435387c20332150c3a5002a0d3c10d8f0906e6387c10189ed053f4b845d9424f8b760832113c3f5261a2292106c0151831071e406881d1435058600a8c7080632a2c24e4019a61e385200ac7730f2230a47438019038e005200cc019083d00560188019002a05846118c1d08f641ca0b0c031003200546108c23183a058414f8ee30f2e1f7c1168d8d0357170c6124161802a006461184b3074e307c0b083c882ff0e8489b4031802a2f9c0bf8ee30f322f143cb87df1d1e005400c8c23098a00c41d3834f202a48045bf8c0f044e309426681ab139244940ac8ef50a324b920d5c43702e249b40a5933882ff05fc29a8031086e00640d58015184228ec61184c5045a0f243cb87991d1e2f148f48c0f042e170c6128335239e093c0cb815903c6047494989c882ff05fc106912b0ee5083600c8015074e46fc61140198032005410680570861083600a801905420e9c1e1820d183a12cc561878f0eea186c3cc8bc50f2239b4018844b068a15a43188de51c4210ac2fd840324020d4c26f86e2841b00541ab8be682ff005460f4019803205fc84f820c82ff00541d383c30f2e1e647478bc517ce00c400a901516fe05fc0ac817122b62fd2218d31b18390a8600c820c84ab12cc900417f9de64b944108c24803300c400c8015035605fc51d856b041616e4424833d106a1fec02b85b7263631120bfc01900ae4c6c00a8c1d077a14d4018834f0ff600a61b78838803300c400a801902fe00a4018801504aa12cc21883a1101a10f42db8bfc84ab16dc622417f874210dc40680298b6e2fc200cc3a707860d3c00a81ab006200641d0834500520a84406843d224605fa105c21724ad05fe1d383c30f261e7400a85b91802100c20e40298f2e3a3c3c887150f1e0e842258bef01162034210843d0ebe2fec2dc811f09e61c3c105913c803315ac1d084370ff6202c4068029004200640158be5023e20e440f85b9029e2fcc33d82170992165c4a486c482c31e5c3ef91be8063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a42568bb5015212b42dc85b7177e2edc5dc83c70f2e3a3c0f6917286af0e0c0f5835718dd12b62dc85b7015212b45ea8dbb214512b601f83490b7216dc05484d9097e086c10192e113dd121e1c18c8325c20d5e0268d76869300a41a480a9176216dc1a480a904060dcc1ab4349815200fc25684b90b6e121c5d383a5101602247b68421176a16e426181ed06922efa261cb8b172e2f7c098869e897302a401f84ad01120e947b685b706f2425424887ee895b16dc24380a9174e02a41bc8bb50b722f4c2698bbf1496197c2c88a92890f02a42db820325c203f20c9c193142d120e05485b708f72a5c2d7807888af01e42d78de10922115a22dc067152e1fbc2d7916a882343a4639440f865240b201fc5b7007d064e51686ab145d00fe01f80a9053e080c07ec379117d00fe07e8c030b6e03f40548b9d01fa00fc0c98cf31d72316a0c9c03701161fec7f38cf081fb02a407e802903262ec2123c33109623b320c9c0fd048e16dc07e80a903262e142088bb8832700fc52880fd074202a4045880d0ff610842b48b9517b23ab41128c3a81fb064c07e85b7081e0ea401f8a51032600ec22d92e117ce29045fa445b8326103c97085b9184a20bc3cb8e8f2342092a207c40f032600fc054820325c2208c3fd90e917dd103e0c9803f01161fec60e43c18ff60e1e1bc8838832716dc9708f10807f00fc6778387007f02a422d803f1769040e1d48e47078100fe207803f009a3cb201fc40f08b600fc08184ad0b72130c64e4103881e040c0c9403f8326103c22d803f0b723a4201fc03f0b6e326201fca97044a00fa22dd01b081d0e4624a8364807f00fc0cd8ecf1ce60e4437c440f848e07ac054840f117e16dc1bc440f815216dc10143a787fa120a1c8c37f1dcd0a8625e884084f3050c931424781522dfa0c9c193005235020c9c4b901f904262dc8d4a81fb00a460b40a98152064c1508279021202a40b08a9901fa32cc6768d51024200fc0f682468403016c05b820102d909e6150810901fa35346768a9904f23542123c0970df23a3c12342a181fa3062084c3a701fb02a40c980fd01520a841c8808b1532016c084439199de0e1e7818e3b18050a8601480fd19d5042676381091c2903f605480fd032717c41c340fd8c3603f20b6c52901690426953867f0211040e8d08eac81fb040c54c80a9011603f43fd8c1f18363a0c3cb8e8f0acd03f607e8bf522463072084d07b20720d92081c0a901fa022c01481030ff635040148c1721b21bdc700813b196210a46994103805203f460b90d90de2375c6588fb11a8503f60548161005215dc07e81711a5608940848a9902da307c6ad8b351672436425f813b020505b60f68ead0ea6092c60d837f090d04260b085771a82305c58f8b1b097e04ec71d8ead02071be437b8e8f0e661d0c700913d02d903f6054816101fa2a640818c1f1ac619946ad410382c203ec2bb81ed020600fc86c86f90dee30a44758e8f0e8638043c8825122e641cc6ac84bf0276145c1be837f214e116c0cd85fd0721040e0b081ed183630741e387971d1e156207ec1610052305c6a186651a8102a6054819314a203f404487fb0206010c97d8d1d1a9e31c40848cb281fb040c0548a99054203f46a842a18152064c52881031966048460c40fd82060a8407e8cec8543040c63840fd8152064c07e87fb153207b4411822b1c8a20aa07ec10318e202a40c98a51020632cc60c8d4f100a03f20c9c10301522a642b582a101120e9484d8d5119da31c46a6842103da064c659815d024a16e46ab8e5515ca137a0c9c3a5043a202c68e8d4f027a0cbc0b384a903260d6e7d387268543040c0548a991aa2040c67681031832353413cc03f202e1be474781ed048f45cc23d41038152103c04480431532040c1238a5125f61fec6288c6518ea31dc62d84b302be07b485d91ff234d091e54c8c7718e616e41508c7c820702a4207808900862a640818a5125f61fec1238cb91a46358c1ad81230966201438f91a6848f02243fd804325f629441238cb710d219d2081c40f01522a640818d5b097e09e44008cb884f312fc54c83a5043a202c6b18d2302ce04f46568f0f0f2a432a081c0a9081e15ac1d28089213610840218103043a431408e8ee30f221c5413c8cb502ba395213cc3ad097e17aa081c0a9081e15ac1d280892136108413c934f075a3b8c3c887970f1e1c547478dd90cea057427981028ceb328c4288caa890f3b247fe4279881e0e9440586750f322f142438cef19e209e46724487881e02a41d2856b0112426c0218061090d19d6865883e890f0e9440584d5098a0f243cb878f1d1e37643cf848710a23482243c3ad084202242b5816720ea121c11286890b7216d4424833d13ca0444422440f8cea103c30d8c5a8ceb103c5f344f380123ffa207c0a9081e294454c84f30cea32e4679815d024200fc04b86f11bb208ac83a4675875a10449578ca289e702a454c8c1f0152103c52883ad18062fd40ae81ed09e5103e2078c730cea103c62d803f202e30a43c88ee90b7231f233ac40f17cd199601f83a91b05103e1d6840f18361bec677440f881e0eb428b440f897e199420790cb22361e4c3cc8bf50f3a2f1433a8159252a449233ac44309320ff4986841a8ccb19946ac84b3183633bc01f88728ccb199409d83ad2196) (ReplayFast.packedGroup 6 0x139403acd05104e4a9a035c06d0b7200c41d0803f09ca15ac064806b00ea04245d44075807e00c452880c900d613942b5823b151207bc68282c709b60de404c8075048f184c238410780ce041a11dc03f00d613942838d0503df4a9c084c84910690326018803f09ca15ac105867b0a0e032430e861f22ce04a406d804b16de2d9498d8af280d70a3403540c99a0a0e1c953406b8ad60a448b3823b20f100c601f84e506ae085c035804500c204a418185b922da115426e803102e60cfc18e831b03de268c1238348806300fc2dc84dd008a085c8b6806102521394018869903de03242f7840720a1032610b826b0cee0bfc19089a2806300fc2dc84dd006207e4022821722da2694030812909ca0a542048287021219dc33585ef087e0322084d15720b100c601f8045042e45b403084e5049e0074135807d01e6399c204803102110a960b985b926ae05cc2dc8217034e15ac00e8f2f0fca38e416f82ed1512455c08c8e6926a20a9215fce8b102507be2b5866b057e07ba181c06b06ae162c22a803f042e0184094856b00da0c0a1c8c4d90721081e1038c7502ba32da103c16702be31420c1c5e5040e290a064c40901920f8a084c4090e7101ae2dc84dd08aa00fc1ab821709ca15ac035845b0b2e01b433b866b030604242f74183880e10fc24c909b092e00840c1445b88aa01ac405803f06ae085c96c845b10f200fc2b5830288b7459c0e3430386060e2e21f8a188607209c84d406b88aa0d5c01f838b0b1616e40358173067e0c6c3b54173855a093a035c58b007e0d5c1d292d908aa3b041c582170b1e116c035876b02e60c840a8830288b709fc13d82692066453c2d785ad152e49848a3817880d73d8c03584990306125a035c40900d5115e3f28997003911562dc84d3007e0d5c10b85b9072111363d4924d1dd61adc4a14405923a245435a890087070e0c46e42058dfa0e2410281d503a216d21abc03f1c3e0d5a016c01b0059041e05a92db020d0e4674588d686af16e41ab438391a61acc46f4357867a28140ab863a841b16442c7820d00390ca603d8dc8864b0f2468e42cd859a26cc4dc82cf13690916122889a839b073427a40dba282036c96e890a860f232c46688c8860b217c4ef8a2a854b267c4eb89d513b211542a789b085430ca41544247880e10fc1b285ad093d07be2208654830716b41c8416f923a246c353891e82d705bc11c41298c464592084d1670c41041e0368a97016e16bc8a440a9a49a450204ccd1d1a4234a4258891480eb4ae447d82cf05aa23c2035c29506f201aa01fc075005234fc2db803f021202241d28f6d087615ac89f80990436053433d925701520b24054827b062e388c18340a9860a0c0c1528e22813301d4054803f02120a7c101856b227e02243fd83a51eda34740838b93179e02645c4816b058e1d3c4f0822b13ee390c1928183139d026603a8d1d0152041c01f81090ad644fc5c9829f040602243fd83a51eda0b1c3a78098820f01d4054803f021215ac89f8089074a3db408382c719da347414f820306f212b48748c54820f01d468e80a9007e042414f82030ad644fc04487fb074a3db41638107194e0aec04cc9eb0132266a083c03b007e02241d28f6d0ad6042489f807501520a7c2108d1d196629bc0cd8265018204a40d6872f020d02660338089013202dc05a816d01d603b46d481a4821316dc03a80a9176601d4054829f021201d42dc8d0b1a0e04dc3928fe2821301d40f7803f00ea04242dc821b01520a7c1018247007e02241d2845b1ed9091e26c89ef080a355a084c03f01120e947b68109058e01d4054829f040629bc45d41efa1d231c2084c03f01120e947b680751a3a02a4221829f1a9e353409e84a9065e333a03ac5b7070600a46758383007e0a84054802900ea080c1b98bb101121fec1ab821b01121fec0b0844d03de27b203ac383015200a45d88029070600fc04482a10ff6115c03a81ef090e00a468d8247021101d601d80751909115e0548029007e0a841c18203074a058440682c7090607bc24e84571a3512b615d8a0e893b0a840b08383005232c2241c03f074a20341508161058e02a40148383040634c466382bb03d6127222bc2bb09390e0e2db803f054215ac89f80890ff60e0c678912319450e0e054803f0542080c1c184830ad6086c0a68089227e1fec25681ed08ae448c5c744ad97b2448c5cb4483807e0a840548383011215ac89f87fb090602243fd81ed174e16e45db8247177d120e5d68bd9155a2e5a22bccb7023e2662226cd63224632e21c1c0a9040607ac07e42a1854200a41c18cea8823194c1614383870602a41508b9c870716dc24182a119e6316c01c92cc854302a401482a117620a842db80291a8235142568e82869319dc2f742a1854202a45da80a9007e0e0c15083a510160d245c7911b17090d26054803f06920e0c08982a1043616dc1d2856b01120e6421f844d22ce01e425f85130a4e17bc33b915709ce0f243cb86df177207b429f42a18b6e0a84208803f074a0d2410d85b907060a840548bd51ab615ac0448399087e1134089916700f2144c29385ef0cee455c273853f0dbe1e5c1e484051ac10a8601d85b908ae0a840f790e118fa3bc4256c7931cde4a72150cc771ade01341504457815200fc1c183a50ad6022422b83988707)) (q (ReplayFast.packedGroup 6 0x10c20c0c1811ccd08ee7f59098841b07b46e7420ba13e31d202ac79700aa1e3a102c69123fe48020fac231244d05f6021836b0f89015602a8e8f0fbe1f0a029c55d04620ee43168a0b1f7e1ffc4038fc709ee16840e590c100a60c5413b40b98172092a02fcedf1e123f347d6805f02f907661f2803d1eb9075673f8e20839b4cfc47441c9866a071e11687e31e2d0716217815f22621c7a0e0d3310d3619341cc403f8f2e1e3c3ef879f007d06de033868b075212c43c781b7218e1e7c11285131bc2417c1b241a3845a068a0dbc06709620ed434587970f1e431c3ef879f0a2636341b28385074d068e2b281a31fd106a629190d8834743b42d1417392de25c20b7c411058202341cc40218b6e00820b0cbc3130d04a625d83ea82134b8414d40c98d5e06a203ac2f31e3d01ae28083ec807f0ed41b1403180da19a2015c299061500a698280218b7200a4018806b004200ac33d833d00e900ae03a8029006201ac010803f005604a42c4816f019100ae03a8029006201ac010803f025203240228589005607d42c8810905de28240e241098b224c2c6d887bb1c560712015c589008a16442c7802a819300a4018812900d6008403a803f0ad60dcc41c8589039222fc1568e1d07121bf410286770cd607542c787a723da2a2a03ac03f1c3e0424014803100d6008403a87fb06de16444354075821201d4014803100d6008401f80c9008a05cc045805b036e352c8cc8161034605d459091bc834716442c7820d003a3cbc40582fb03b24d4429d417380620dbc014803100d6008401f80750212032402285910b1e00ac15a856b1202246c0b98d4a805715ac00e81c10c1e188401581a30a5e211a064c029006201ac0648020836f1f9471f82b50c0a093c00e86810b2a2072064c591019105ce41c86b70d5e24543a2891e821300a4018806b004216440148031025201ac010867b021104a6014803100d600842c883908213352c68d833111a503261b988d481330c9c6954075805200c40358589004101ae0898b4c804316e40848029006200fc2b580c900d602642cb8217036e352c1358031007e032403a804522c600840128f7505d20212064c06b0b1a209c094406b80ea0264035803f0b1603240b7c05b23320cf40b9833e819300c41b7803f006201ac04c8075008a162c2c98dab00520e941d0833d1a9605cc1cb833f1cd20c5c18d81c505da2a44346935080eb026401f856b02de01d42cb8217067901d60b7806b019201d20b7c03f00620ddc04c8dab0052162c0e385931a96082c0b741c78b160e940188377013236ac01f81a7005215dc2cc891b122e08ec2fa85b10b5a23940e68918819300c401f8029019106de532833b0c020ac42ec920f15ed01d6018837300e902662dc8109013105866168d85048e0f82094c03f00d600c4014856b07322c841c540c99642071a04cc03100d600a42b58901123a20e446a85931a960e6420286ab0916247a03ac03f006201ac0d380290aee1404283858b1c3e032454588390ea901ae2dc803f1c3e01ac01f80990252058403a805b02da017e02d80b525b6022c022827f0526038c07581b300bd04a601f8099042e00a401881b7067a04a2135cdb102dd06de6c08c33191608ac6e0847482530264014803f0062085c68d833106de240204cc06b074200a40188d4b025215ac2cb89f500620dbc04c41298ad600a4018806b074200fc2cb8d4b0a0e14046d680db0c3e3414425875480d700fc0358217006200a46a58d1b0662350432f833d121901ae01f8075008a00c4014806b164206da035c06b0ad601d40378031007e00a40948e290b5a09ac26c8e8b067a295c15241cd8a6e0732135c2bf0fca09aa094c029006200fc4d2838f008a0b3414081c50fca04a46a542cd805200c401f8d4b08ae036a15fca3f16a2346a0e2c56b038a389427142818ad63cbc23281d9063216d2035c58d00d506de1b787ea80d706dc035830d0b16209c3aa406b805200fc01885071c5201ac135c3831a9506de01480311b5a352c1b7816e8253237446f86a711c10426018836e80eb00c401f81a70ad615dc2cc807507420dcc140826b0b2e04242d685b1122e247415f85fb036e04a215fc373122e20e447a860305521bf40944109805200c41b98d4b02de1f946d5803f00620dcc08442819c3e00fa135c03f0a0e1404018807506e60e840d380290ad615dc13588390192187c6828398819308ec3f2833b019109ae2838501074220345908d04848f35ec25e8d84847705bc6c08c331796365c75c8c8a841702dc2d88e152066390423241c9976207c46a24129922e249c47281c90a362462084c1a70aee032648e88f5123e240431a86ab04cd026641c816f061a1d5203ac03106e60afa035c7e5067601ac17f8d1a80d71f9419d8a3e806316dc96c85b9006201d43fd803f00d620d44248217104d01d603680750b7201ae0358061025200fc04c803080eb16e4064839500ea04220f7c75d08d904260f78030819301d40358061025200fc0188a51074213942b58ba9213610ec21c8d05219216e454482c709b6091c064814f0c860b32064d1f3064a1e446148c0f0c86025203ac06b00c204a401f803109ca15ac10b820b0a0e01d2035c031078201b42dc803f006201ac2b5809905024d5c83c40998ad60cf41058507042e) (ReplayFast.packedGroup 6 0x41ac63985b318f50c4e0d5909f18b50a1e13a9317087e33ba13ac32100ce459c08984350a421fe48d2828704ea07dc0df829505920c4c68f8573898a0f2424ac7970f323a3c5e2831c841304f4104431383563a0c3c88e6d0ac6142c75485bd1a510b262a6918284eb10d42db81eb007606ac190806723be101c3fc91a50a4216644fe8735044a378494689ff092a16d42b985570aa60b242628a2b14223b345148a2f0c7a1abc13a83128b6f444c67744358a6a00540d583c3034e10d41d5858b898a0f2423bc7910f2e39b46fd87df0b2510d68898d5e87870b3498b85b319dd0c5e00a8c6f1a920c5c6f387050fbe1bfc6fd8e6d075a00540d581a70b250c8621a80150b160c8461883ab03560f0c23b92728b6708b40d583ab002a3a0c92391c7249214763c881e50a3a39b42fd8e208aab005468d832f035608b43c244358aaa0c8429a8435002a06ac77190a50f221e5c0f58e6d1bf61f7c68185a58756164a21ac535002a06ac2bb83bd034e0d5402783c30f221e5c3cc8e6d1bf61f7c5e284350b27379471085fb10b2164c8be4435802a10d469a4555864214d400a8d411a9215542d1c1a7097e4ba43c887971cda37ec3ef83ab002a06ac859822d1c423f0c8be86610b27067428e426f84de3dd2190c1b7002a164c1d181ab06423b8c1aa87911a3639b471086570cba16563b28d4a8b2700548898d408b230ef42de8e8a8b17023c0dbc0150b1606dc60b458b835615a41c38569216a3b3c614879120e231ec77484fa8b13079428e456983562a5c77182250f221e4c2b18dfb1cde4bf4107451d8f1a14722b3c01506410c660f583188a9f0ef42a785bd1d160f222a7cd5f078e359a0d5c0150a9e06ac5d84559a3d247fc8c7454f802a06ac6a3801503560ef40108d490ab2387c2a74559835600542aac34319d5153e0d58015077a305c01090b51a9113962218398835706ac2728bba8a8b16cc1cc452783da149a294c585119d13962948e1f09ca06ac1de8021170a2ef472b8b9c8a5313940d583bd00422e145bf8363177913960d584e51775149e0cd917689cb149c0d583bd00422ef42948bb5045a13947a3835502922e9c29dd187171d13961de8021177a08b45ce84e51fd22efc7038747227914a61de8021177a0eac7fe87910f2e3c347478529173a011c8f48ba7005e29345c74529877a00845de83ab1351149e0d58bbb077a00845bf8d871779148e8e283c888bb12dc85141ab81ba148c70f81ab0a4e308463c822b08b9149e0d583bd0042149c506823f0a524a7c5f34529875620b44158f39119e10842c285930731149e5068c7b1846117602686f3210906ae06e83bd004206ac22e8c2311b235b222ec3ab03560ef48d7807883570ef401081ab184606de01b8f03012506ae29383ab08ba307425583c9036e06aa293c3bd0042019c05a9223209a0d9498e848f098a2242291c5270f8e14a41de80210a4514a61a181eb077a00848758c7a8a4f03741de8021262e33dc1168ee30f2e1394747913d19f1148e62d929f19ed146e2908eb720da103207ac149087a03d2011c0231b6a47da28bc4bf0966325a243c65d066215f412686b90ab6121a283d1e91a41139601085c309c90aee30b86190b49040615d815d15661bfc7ff800b0012040410945019f6e05b227ec4191125076e30f81da88ab158c22a44f580ce1fbc0b680ed0c9203aa279c159020513961bc922489c700545d844df8f920d7a240c2b9090113662628edc897b348c25e8cb889870b1c8fc909a897b048c0ae8fff14be1bfa25cc5c309b912b601080dc893f019c04584fd080e151484a431f863e05ba22ac1250852115224ed22306c9122e6da840d088a0452243c22523b1120e61487152396405a23ec1710fdd11d67708a4c846b159411a416f858619440b7447187de1d821a5c3a9094a44d20a1c66302860d2a22ac455121111968ce845b9f263d7222bc1370aaa4a2a1d3c3a70f55115615d9138887f36bc62d428180b6219c140807c8877477411887d306a21a42217cfab12d900a61128513005110460298e86880b01148de807c87db07f479743eb8b0a0e621bbc3a906ed0f8e28990e487c312ac6b341a5806617a40d243df802a35021e0d0e5077f144c8be43a79cfe142a0d1c68b03450e5e2e980210ba1014e37c80530de10e560f68ffa87231f4404a438f877217721c5c331038d0e26118877c86970d2c104838519860efa1c3d09f17cd0e0e3278ef485af0b5c1264377875a497a1b1c231077215943f187ed0dfe0ba21abc4030f710d26572889e864b4c5c6514321a62e33aa18ec32f0d2208946f0815903290c6e21e83a3029243f40b587591b6a47d484a4319952e08944fe431799d631bc2fc8d4880a73a3c3ef8dd900a50c567508c648197052421e83a3203e032c239430da2ce2c82185cea117cd0c0e3cc86db181d0bee0cf86e285df025437b8f0f095e48020efc80303be1bfa176c1050e05020e0fe8082819719bc06542e980023efa16fcea118dd0b3698b8cf6858305f454c8c7a854b005460b411987ba0f7c08c400d854a003215fc067209a488c9098e4c856b4b8485242a58ffe11f47e341af83da13bc0d7429ba0e607ac84b42999f364cb2149d201007a35fc39040b983e202e2140cf45170109de2ae8f9484d70cbc64842478846))) (q (q (ReplayFast.packedGroup 6 0x1845fa89c922b60d340ac8ef318490c0e262830307910ad60278015182e2a6460f82d9180506fe0df82b5009e276c84f8c7a86e734c41b991e886f71a441b9cfdd0e8d0ad615a8355009e276c84f8c65098a0f243cb834b9d1e0d1e5068690856b0ad402783258746274a18dc14908e50ad6027831b056a05f41b590e50a260624190c84d18c906261d5823103ea1f843ef83510e0e1e5c1268fc703120f1215ac0151a36005458d804f13b6131463783c90a860ad218dc04f13b60c6c5239246863708c41d59029248e471c92487970a723a3c3488d22837f013c18d82a50b3606fc611431b854a0c8418d8c2286431314611907f24ed06fe26281bf183d0c6e1d5804f06d6439428985dd18050c666a4805718f50c5e62d826518c90a6e1fe829a862738842bc84e90cb204dc1f78d330252035421285d5150508ce1f7845b149902b611980ac859b0014164c00f14e50a6e1f7841a84eb0fbc13284568477016c05a81771c2a2d6493e823c83ef149c67e41bf87921e5c3ef83ab045a45f485985390a4506ae1f386dc80f31ba46ec93011f7d015655a8054809f013c271804f00f20a6c5c24079809e01e45bf81ab152e08940df8bb7075212cc83990d51ce506fe027807916fe07dc26c4079809e06ac11d8bb720e61e447368275173a1e3c3cf87970f6e3a3c25983a9037e01e41de82c905b22ee2164cbb70746019c29085bd23be2efc26d83fd090e462c5d38b8f244248ea13ac04f04762edc0df8079077a0d545d38aad06362e3a11dc079086a06fa104c1e30b0d07de5bf812108fa2e3a0dfc4c5009e0d3c1668bbc828b2e741aa8ba680f3013c5da84b7009e2ed402781ab00f23a845c24079809e0d3c5518aa700ce01e45db83c70f221e3c166879f177a06fc1fe91df028a2ee20dfcdfb03560ea4211834b02b237847e78225266901e602781ab00f22dfc54b87ef08fa089471d8159171e1be459e8743252d01e6027834f059a2ef40338aa5155206ac1de91f7037e0dfc0fb8b9d041201e45d341f7809e07dc5dc83c9198208ea0fbc1ab009e0f243c88e6d1d520c4a0dfc3bd00ce013c1a782cd177a47dc5528aa903560f1497887910f2e2e9c7368e8f0dbe09d45ce8079842a06fc03c83791496123c99e41bf8812469486681f7037e0b2414a4275809e06ac13a8bb90ac61d9c189c5bd177d0b361d590bf0f221e5c7368dfb1d1e1f7c166400d9bb20032166c1ab045a42cc7f4917d049614e42c942b5a4960152143c71d1c9905160d583c70f2237ec7368423094a0ea42b18de51c4218c4754857909d2196400983471f86051411282291022378454a84f284eb14d40d583bd09de07b411d80298a7e092c2ad8028847737340d541b79fd233ca027c015036e013c11d8c171a8a07c475c8e971e563e1c637423b84763b3c37a8e6f169e06ac11d8569036e23fc63b423b809e08ec7a78be6847708ec0db83bd08f508ee0278c23036e06ac1de8a9700f208942899248809f06dc00a81ab0aee0ef413a8d4506e607c414391131a820d5468d804f04750a1e6a2857719d6080c41e4275850e06dc0d582b5008e0d547de8275009a0eb401c92cd097909d613a81b70a0631da15ac27505990a1e143829ba13e06aa143c27518e606dc63b81f108b909d628181b704ea15cc6914275836e09d46ad8355056909d60338275077a47dc1fe8e8306321e4a13ac3bd035615dc2e681b7836e09d429a801503560a1c14d8d43062e16f46a584b105bd0a6e143827503560a6c18985210b7a427c19081ab18fa12ac83987910f2e39b474787b7064a0d542438c64864b31f490a8c728643082c0d5431385360a1c13a853503560ddc189909f034e00540d58c7b063b11dc839431398ea4a7c6b3429b850e09d4189829b03d600ec8708c74850f09d400a81ab050e16f418e8d431a960ea425590730f2239b4190832506aa0dec68d4325802a33ac0f588411f0e471a190c1ab002a350c83987911e1a352c2388d40863b09d414385bd00ce477c18e832106aa0cf41de8aa086430ef426d83fd1dc61314852878f0f2607ac3cf879d19e2106c1d483e52316407c192431d84ea0a1c03391df1b6a16f42cc80890a9e1e443cc8dfb178a0c740238033033206ac8898d61239e394c7e1431d877a06ac2bb8275050e16f42698591219a148429a8015126243e42a98557125e24cc46185f503d61622143c015063a0a1c6a4856706aa1552143c27521860c7414381a706aa0c8429a80150b1606aa190cd6707c2349c24a9072863b14d400a831d064235242d18d4086430c74023827501120afa18ec535078509d613a81b686331e7451e427584ea0c741aa804706320e8c04483211f7a03c426181ab213e31944438c5089f7283421fc23f01e2220a18ec319059b06ac84f90a503d6316a143c535050e0b3218cc275064214d418c81a706aa0c7421ac089086e0e8c4fc8398863b131477187910f2e1e647368dfb1d1e1f7c5e281ab002a0c742d28d26863306ac19082750a6a0a1c166806723be0ff418c8089086e0e8c1cc81ab098a3b8c3c887970f261e647368e8f0f3a2f14710841b086a195c1f2814d139510d618e8ce4850f00540d58343045a3b8c85292490a3a491a13ac1ab213e09d414381ab18e6158c74187911cda3aa427d4287850e069c13a8535141a) (ReplayFast.packedGroup 6 0xfe1de800d0042041c6b68b43007d07d601783bd001a008463d403f820e0ef40068021009e308c01f804319ee3f540f686371a4d045667391e71949041e6c38115007e041c094c015098a013c1d5802f18362f9c7718c1700b61e5c3c987df0f3a45f4289829b06c9045608384c5077a013c1d5800d0206010c08a842f09aa3f541408907065e33942938d22822b00bc006804f18ee316c6398ee303da1e5c74790bb18ca08741a64107820e00fc0838015001a0e8402783ab005e2f9c56484c51dc6305c02d87970f1e3a3c3ef879f031245f4289836507fa07d460e8db50252462c5fa843d02fe39dc7c4811483eb003410b808b009e044c1de80210a5e101c86489a5209906268f48c0e820f00541de804f001a0084081808900864bec08389db1f5a13d40a1c22d00bd041e0178c7718b6143463241039806149c60f403f9c3e0032017cb33005e003470f83bd001a008401f8c22813b0cd41e9405f9a36461c658403f8d863b8a017cb3300be00fc1d680a7077a0034010804f1abe308c88d8ffd008632f43cb802f1d1e0d1c693405f966600fc053800d077a00840278c23141a131402192fb040a349a02ad35704fa44ea01fc05f00aa00fa02fc0551cae0eb4006804f180633bc021911b1ffa328c3cb802f1d1e20da02acb331cae300c771800d009e010c97d837119c900fe1d6823519de40f425b8cee80530ef400680211806440c611400d81ba2d0c027802900be003484f809d00aa2a641b5817d06ee31d42b1851720e642bc3c88e6d1c4217ec16085630f2237ec12b8e6d1c421e5c3ef8e8f045a4cdc42c91e90b3e00fc211842d08560bea04ed09f013a00a4027800d00be0d5402a834f153205f40818bd7028631b2081c04f008605f454c8377069e07f40d38535063a15741aa8d210a0e479c3a48c571cda1ba46fd857b0f36216427383e509e10156006809d00520152061c3a301850276014800d00be027402780150206041c83987911bf606241608c6f1a02158c92e4189802a040c2a59072820f013c62d817d19d5040e0278c7502fa350a04ec09d014e017c00a84b302ce41cc3c78dd920ea013c5068a9905bd030e21e831a813b00a402f804f002a350c54c836b1ace0f8c0c4400d80be00a40278c1d075241cc00a87970f1e305c3ef8a9906d6308c0068be7077e4b4202ac0151a8641cc3c88715013a0f7c02a8d1b042a4bbc7d881471961027602790730f322f14259801506aa346c8da8fad1961017e014804f077a044c06180890086040c00a805f09aa027402d830d072e173476f88251a023f341b785af020e0d9413f81f91b6a1034202922d0bb6179453b82b70a123a4c8c18684813b017c10584c5013a0f143c88f0d254a113a02fc103009e044c1d1805f02060d5410584b3062a050e8398799178a0952081c3bd009e044c07c801502060ea40fa84c509aa0f143c7879f0286016c186892f0b9a23bc76f88251a02108c0ac836f0b5e43fc24241f5802a013c02183bd0226050c1868fad040217320dfc72d035d050e08184ab22aa12ac1d48ea10785040e6788d6313863b8a061c3bd0052307c5638ac3183a131477183a90f221e4c7868e6d0dd21e740618c1b09aa015408181a70ac60c4c859410381f241fc49740c3802a305c60f8ee30f322f143c9879d0f1e1e7c3cb87b71d1e1e446fd86e91cda00a460e83a9098a2b0c563844b01860e1c18182cb0c5216648598e2109d213b408183352456189c20e847f0d75040e1d490b309ce158c02780450206092c7e1821103c613c431c83e90dc5040e1d482250452378437081590912040c1ff842d0dc504a60a5912317e9030e60f8ee30f2e1b7c74787911cda2b0c5638c0320fe14640f68dcd217615fc2a083850abe158431286e307d20ffc061409d87520eb463a4055897e050a014c1bf0052013c09484b700aa005404e817d1f563b7c6588159024a4a0c741409d802a013c60b8a9906d6308c96883ab235a42fa02ac04f096e015404e806106d60d842898ea105820eac8d590be80ab013c5618be7054a0eb454c83c500aa308a094c04f1836131400a8d4100c22a641b5817d06c2357c6398513217e44ac0fa409d802a0b7a014c029037e0ad4027809d096e0f243cc8bc502523eac76f8159031e047412c934e8253027402784b707921e4473687930f3a1e5c74786e900b611d45fa928d044a4c3494a824d0496443c71080d5263e04a215ac1bf0052027415a804f05b2085451384b70da211d462842d9896e0f243c88f0d1cda1a5c18a42b5896e0c2a12cc215225d02760278c1b1dc61e645e2844f1f563b7c12c8cb4805306fc15a802907ea027416c8cf3008204dc1f78233114a051c65c42d9896e427c1e487911cda0f1c16c8c5a878f013c25b813709d50f0e8588c5a813b00a402784b700860f1c10f809d02a63eac1e1814318c90f1e0a18d2287870eb486592f10f22339409b878080530ef46778d5b11de07b42628ee324ee1e443cb8d5f1cda3a3c36f80291b990ad60df907f183612fc93b8c231dc61e4473682b4869b1b2c628432187de4a2a0dfc1bf069a0e8c02789d301120e8c3d7804f213e30e4190434d837e013c00a8c1700c213141e487910f2e1e646fd8e8f178a158c7508be706060d341bfd28d029605c4240917e869b013c00a8c17098a)) (q (ReplayFast.packedGroup 6 0x223202fc25704b2029c208803f0712041c0068389020e096412b8411007e15741188e2705360ee42cc80a700be0d5411f82c1065e0bb4080438984b2095c208803f04621664053844b097604dc1f7825f08760fd410282c1028e3f22000c3ef026e1dfc0009128870f38bc7f14243a382090c1458e5e86a335146a58335098e189c52d8dab14d906fe29381be83a7074c41541858fae1f843ef8c2906a2410c0c2809486c70d8c5bf412980a6300c0948c1e80a708c41dc8e3b0df21bc43ef8dd90576487440380530a26439c58d43838b8a33ca082c1331d0e059c08286f686f712ec5e34377820e03c4943437391160f3c44843719e023aca190c7cf1c020c82014cc170052307a140c2f105010d1e1a3880c86d70d1c40543618b760082151c3af054500c62c7803086af356c49d8d40869f33ac3778cf0868f0e74010411580aa04540788599047e08c4441431b840e21f2189c4af06ad04060808204822b003408a836d21423eb4855814d061b08c41dc8207117a17244244115801a010c02f811485db052409a894b11c6466c6e44115877207d402c92fb0aca066c1608d9b11da04040ac8167048208148c0838304a9017e1dc81f50bba4b04289801506d64392006c00d00be31dc02f8235022a166450680b91709045602380890b32387c18d811502fa321a08ac59d18dd017e02f811506aa2ee46918de7065e480c38242df865e057409182de822b017c1aa811502923d1c2cc8a0d06262e9c1bd8bba822b0d541dc823106262e3c08a8ba6822708147d1829a80bf0d5402380890b32044c7d68e1f0636017c6b5837310de348a02fc2311276017a089ce1f02250b7e5c38fc6822b057498440fd895e3e5a006c599001a045416f8cf3171607ac07e872885bf04541018c5b03da050e078887e822b31dc02180890b3208d418d811504c231ba08ac17d18b903f654086e6801b0454006814319e5003600682030b3203f411881ed01e208fc4b240fd85be0ee411880fd05da4c241688b9a85db0e8c044816702ba2e845c680ff899603fc3d742df85be04a407e8bba85bf2e7407ed2e1143d0036101800d01f90456044859900860b7c97d82ed1f5a0c6c08a8cf30a921bfc4038fc702ba331a08ac52712760452176c04f0a4e07d216fc2df2142472486942df809e07d409480588207059c176933280ab306c01f8055020503be257836080ab01545f3408396fe01340418dd91006307202ac05501de01341dc8df7010503be02a8b7e81071b943b78b7e80ab2f9c07785c501de0154873851f008a020c64f836d0736166411882df1b42179421c823f0aea0e640468dc7069d0b7e28f85130736132c1a38231077216643d7855b0b421f843838fc702b24a2477e405581de0db402a429f89a2435a02ac055182e0b7c60e4055868e08c41cd8599086e132c1cc85c90ab60a7c6198335098e29f402a8a6281df2f9c0228599061a327c8738341047e0dbc077808d1b8e08c41a7c86302ce0d3a1b7c36921550d8619a86270d161aea1a3c59903a608c4436430d868e305a081c103061a2f9a1a7c15d17f50c365bf804d07720c34601410182460402081c03f17ce040c2e28103069e439c2e48513071e08c41dc8c0b181a15742d087e106a244f21a7c103182e08c48328335069b1724612426187621782094c1ed02520004130412983da08c409443479276307a18ec4cb13e10c6e64f90e706d243bc85580ee862b213c0fd4313a62a379a186c03b1df6385a185c4cb138a1cf44f84303938a27c430682fb8f9200be017849885bf3824403429f80ae201c6a987010d121de48458496836306c460b400d801a0a7a16cc00d14dd0976006825c827f003409f42c1801a347215ac00d1b4d0a960068d9e853700345d94259801a2c8a12bc00d164d09560068d4e848300346ab4235801a31c2119c00d165108a60068d54841700346d24205801a32ca100c00d19ad07e60068ca683eb003467641bf801a341a0c4c00d191905f61d886d4828717e45dc412984c2092c00581bf0e91044e2cc85cc820f00346a6404f801a354201fc00d183100be1208496805330841c48be6802b34fc006c03f077a00340108029005e00546a4804f06d6041c96885250226357c262803d1d0e418c11986f508424c1c65e870d02b229cc05e81288227041c027803f077a00340108029005e00546a4836b212a044c6da8d67098a4b442929123197a4c1c21e8159025337848d4811a822710dc0068107098a00fc1de8021005200bc00a8d49009e0dac968852502663a1c37b93071e1e05640cb8de1066a08f46ba84cd265d00be00a8029007e00bc1de800d0042013c61182c11a91041e0fa80299b0e00a41de804f020e00fc00684c50226010c0be842f1faa0a0426a8015120e0cbc68d4113825200a60278107007e0034014804302fa4bec7d68015028500a608984c5009e041c1d5803f001a307400a8c1706d626ec96883fd0a2608b48be80290fb61f8402280830f6a0d44288918b031205fc5fa4113801a0e841de804f020e022c1d5803f022600844ed852f159208b400a8c1706d626ec24f92d1080e144c014917d008a07f43f083510312085c38c4107805e2f9c0838c73075600bc0278ffd0f2e1f7c01f801518de0dac1e04107805e013c00684c500864bec632832f0ab1) (q (ReplayFast.packedGroup 6 0xcd408c8c4d0266045208cc39b053d04560a5887b24d2090c079889d05660912089c053014e222412192bc81eb063452f872081cb18fc10040b18052014c11440af879e229a04ec0af07a1020e2df8375215501561ed83d92642494c3ac405380a60fbc04180b100aa0fd404e82ba80a7014c02a8d5c8163014c02a8d5d09760fbc09b8c21007a418c71d837d0de21bd46ec870d01a600243ee408380b2014e029805507ea020c04e80f11e3a0dcc2638184813b01541fa90a121a617041ac809d09760fbc12f8903066a21240a38cbe813b358419a84c7150d020e02a8053252a020c25d8453039a1704612408398363a1c37b8f0f213a0612029c05300aa029c1fa8107097604dc1f7825f05be08141608083028e254411591c1135e390c82a868c8107041c0e6803e80a701540298d5d00023592029c0550106014a02bc4d5112212bc25d82a480a703c405383f500ae02c4029839f013a05ec103895f07de35640ef8cb4813b02746ac84bb026e0fbc16f8951028e348204ec039009a00044018fa10e0204d47378d1f00e24b9c0f58cee8107015404183f501624284742809d111a0fbc4ca8d40813b0fd4072809d1ab212ec1f7825f05da051c65b409d800202746a040b1814e095409481068107015402bc0571ab2307425d81cc80af00040828c1a80ab015c07a80b10106044c0448bbb1f4643a465d805519e9044e5dd87fd1ac902c602b80f5010603c4058839b01121ebc078811481730e6c4e29323063902c6053811301120e6c0538149087a0e642ad80b9023208ac0a28135030202c46a18d2125820c32058c04d02ce0edc37780b11a36066c186c355069d06065d88ba725820d545ce4145828a00e47d08d43062a1fa20a2cbb7264a2ec205cc39b011210f41cc81490ab608ac0c0813501722ee46b18d23009a059c1db83550162066c67940b98e9a02e40a241818b56252a041c0f50736015c078881b010604543d7408380ae029c0788083022705ec18d408380ae03c44408223029621ec099808281eb01640c0805702260a6c0a48fbd01ea006c0ac900d057220620c0c30d00b104562d592be80af015c06e40fd899610dc61382da813b029c0b38403116606044474057814e0d041cd8057011242848698e851f5a04740a6809d0f5e17042d4835910920b6c065ce61111102760538207013a3f4408a84c70b8235a204ecd4301fa32c202bc341014e0d34065839b00ae158c1a840578766015c1ea87f10de23a1c04e8c2486a3305c5a981331d0e08ac37c8e9d1d1e195c89e859481970e6c873836901961ebc3ab85ad10aa398416d434d8682029c1a683511fa2298460e4351982e04146a1434d86d2327c873839b069a05ec103886512ba36842d3843921350d36873839b011a10f42d3909a86830d0454c834d002a0f5400a824104562b021a6ca9906990d0618683a301120d043d7855b009e08ac3a681f506aa0b0434887491bf6205c7d682d8869b09547e880148683095402783b702ce08ac20f8fe1065e07b4160835503e90c36186803f02663a1c37886f71bae3c3c84e8241099a14ac779869302b20634195832f058219cc36c8e5122f6081475a88e8861b0954082803e85db348419782e98652240a16fc32f0f490aee078888c80d30da464f80691b6a3ebc245411986ce146c75b8069023249542454253977a3e8c65e4231805208a210ec1350581084e0148c2283a73f4461841858b823582094c16709aa12ec1fa83ef131206044f341159ece3f4a081c3ef026e3b5474d8fba8203066c3a1870d1c62084c7ab8a728197169c87340af8b82135a056d291023502ae099803d09760fbc71d906313421bc437a86f706fa37643868f0f1c0202ac539818f032e117c00480ad0055017e021882921410156265835507460524065830a8053029c014808f00be01542258e1f0229017e014808f00be029c02a844b001a04541aa80af1f5a0db4855830c815f389c02f802900aa112c04780a7022a0d54006839f01122e9c09a82df02062e3c5db81490b920c2a02ac2310052017c7138599014e015474282ed06ae35042e49065066a358202ac59905da2ed2029cbb500022eda014c05f0b32029c0148231015e10fc08084cb047e17141b780530b8e0d42029c0a700a601540998f188203029c2cc805f0052014c02a82310266040c21f803d077217146b1893b1a86439c289904722f902be029802900be389c1dc9295176a17141ab90e70a26171c6b08335098e45f40cb8bc50fc101e638f8dd9141a02ba029c599014e08c41764029814e00a4225805501ba04cc01e823107723a1c3bb81850dea002415d870d01a2094c2084029814e4a540148055165e2cac2088d5c805308c402f8e270772166405384bb06c60fbc12f807918422fd4029808d005204a48738061008a144c1a0921d00661f5c3f080bd0dd21c1c1748a7280f300f471d86f10dea376438692ff1f7d014e11883b9014e014c0808f691f7e01e437f4101a1ce144c90e87d700f33c347dd834c80bf389c1dc80a70536017c02c81d3011e010c03c8107022a4bec7a382c102921594080407983a6017c02c8e27053612ec12f8205043a0b04900872100f21c7a0e9c05f00b208c42cc80a7007e074c09982ed020e0e8408182550f5e08fc29442ed88960fbc1fa88e70486) (ReplayFast.packedGroup 6 0x8148ce87a30f5a375c5c88ed7209201e60ac8edf007d015e02b80f107ea0fbc25d898900f2173c36b86cf0d8e1b4c26a853512fa263c4c8898d08f2032202bc057022a048c4f1803e82470fbc1fa84bb01e2262425c807882030b9c2fb815080f30de44c04057845212ec975842300ae0954213842900b615dc0808123034e0814946822507de4be43f189a100f21d24133824c82474bac214813b007a0594048928d0df208943a181b71d5a07d2080c11525d6108c02b825504ba1084119808b0246085c022810103fa14144e6824f0b863e2c26e92e509363edc0ed41238276048a02bc13b011e03c47b0805722b205420b2cf1b03f1045608a81650581059e19091dc82cb01640828228822b0b0425d832f022a05941d28f09008610bc7a4828109aa0fd41f78a7e82cb0b04197813d02ae0fbc1fa8951065226fa08ac2c1027a0cbc25d81970e420a6c114803907de04520aec255231a081208ac565045a04520a2c22d1cfe3a3c3a18f99049637b427388c482530d0c0fa41239e3607d208bc1ff022b1ba46fd8fc101a504168ee918923d1040628283ec81ff0d8406e40e5a47e2efa065c7cd1a51030e10282c10cc60b643a08380814f21241608683067a029c48640b99e66070a058d1f9058e0e62055c1f10991029e32e86630569023602784ef03e901ee12a8403002901e60a083ef1c0638ea034c1d50f5501862b18eaa80a7403c81f404d87361eba014c5c10eaa03f424b8a4f07ae3e0200dc08d087a0e62000c053000203c4053823f257d0006030804d00a6000400d802900f2054c10d90d300d101e6030801b074a022402980a70462434c11f8079086e0faa03cc00100a600a4053817b02520612030c02900a60184000825280c3006c000804d02a2053c33d8053014e08c403c8f8100c200a4109803d197a3d646a440618b8a327c873806106d2137c20485c70bae176429682890d3a05e416d407980a6006c000804d046200a409480a702f6047403c8c9f21ce08fc03d8a0d12b501ee8e08da10bd21714296406981ca082a026c053000200a40268231214203c403481df03a501a60148053003601340008231214203c405380690289013600d8053000208c4026806907ea4d44014818080d30e7421b85c702c901360008053014e05ec0148129022a2262000c053005201a407881cd00a6006c00083a5011a08c407f805300d2000400d81491e8e00a45de8039009a00a492d80731e963452034c01b00020e94029808d00f608c48698e8500d21614272407b9f5a00060298029000201ec6af8c231cea2ef203dc02900a6000400d823100f6132c73b8213177a349c0268c3480f700a41098d671f722ef2034c201005236e47e88d888003006c029806904620e7404680290002110c272855b1abe308c5a39295097638ec01e80ab0df2040437a40018052357c0008d6680f300a40538d6706323daa034c069087a006c029808d046201e403d8029026a308c78c8d4880f7132c75f85c507420e641658c9f21ce171c27080310b0a0cf414481ef02de28fa03cc0291ace0edc0b380a700f21902034c053003600a41188069099639dc693406980a600a403481051acd01a602982310052029c60a8117029601a2029c361003702c4197807b0036014c01483f502260ba40e640b18036014c122407b8036014c065807b01620cbc01480b90e1232f205cc02917c22e640ae812301e902c60148baf1f4632ba03dc0cb016208ac1cf80890036014c21e814900f60c7418580f1048a0cbc05c8135129902e626586c10172125a03dc0cb0456006c05880a701e2097c19781350292253419e807b0ea2134424580c312aa254c366841712ad097e01480cb00a6006c5d787fd1a41032e05380b1003608ac7d6825f00a642ac1b685cb053e09141978029197a057406588b0853f244436482da84bf014c00d822b1f5a09141978029014e05ec09488b1065221f2122c0291a4d08ae014801b00a6308c05381331a4e02541a586f8840300a46b38eff1a91006e01480530036073400d8053014e090c01483f5022608ac47341df826e047c66e41d387ea044c4a841cd87ea044c4464181914a044e1f78d5e803702c4089814d0736014c00d843709960c744e286730cf20bea00dc01b0162044c0a690a101e200a402980a7028b05ec094887c803702c402981cd01620464089814d014e05144de867d23021a1c170801b14890516014805302260d54058814d214204640c0833501e205120c0cd1921d22f8a0a2c0a7047e08ac4bc41178052074c623411380a600a46b8802900a6045c08a8113065602c40a281811d0e1be437a86f70e861c34787818d213a05741004117822602c41cd8053005210f40a58119137a18246e48117039b04640a5843d073605962658302822f26f40a5843d08960b2c05386a10cfa045c17082e512e625644ba89770be605944ee411380a600a46b881130162014c0ef81cc840300f40148ce30ce63e041f280d3001e3f120efc02904263a1c01e86f50e1a32f40ae8e591eba0e141f29298839b00a402980a702f604a4053887d0486061611588ae830300a408a8bff02ba0634390871f0e2a376475a8bc8828b0454094818d0e421c7c6148e8717fe2014623412982ba059c67041158266047c5ff41138162014c01480a70226))))) (q (q (q (ReplayFast.packedGroup 6 0xec2b1850b085211a2093c2c1014e0cf41d180b123c501a61608061a3ce08a201dc107074647c200fc205023e007c00a803f00c200ec10a810707de26b201dc24103120164002829b03ea00ec03483950b7a013a034c005053604a41144061802a00fc002829b00c212b402c82291e8e04a2030c11f003e041c32d80690ed9007e00a803f000a0a6c1d1843706aa11bc0fa84cd03d6090419a835b213900560d4801504aa007c08e81211382081200ac005053600dc0bf80050536005409f80610272001414d8ecf0ac63a5c37c8e7f1d1e1d0c2bd824d027a46c47e185fb0612067c27c81270f79018601b825704b2025c37c86f11cfe3a3c3ef87431bae092c27b824d027a07ac0f281f10612013c108856300c215ec7e186390bf6003c0cf84f90f7a1d8c3ad82bd02d23de2108c4ad00b208a42b28d8d0b86090209fc015000a0a6c01b813f02ff018409cc13900b104fe09f813d059e0b4c47c413f8e86381c37c874705ae025a09ed031042208a42b184ac802b001414d8ecf0de21dd4112813d21ea005209eca97035104e600f8121040a04ec09c810702fe0b0204ac24b005b12b41168228803f00b4002829b095a08a470986f51cde1be43a18037003e37b2016c0050536384c37a8e6f006e06a40168a9703f60052016c0050536384c37a8e6f0df21d0c01b82251f86007e00580730535001609e8005007e04fc00f82050042016404a86f71e1e1bd438686f11bae1be473f825704b200f40608fb114e609547ae909d020e0fc41f482411de6056472c91d7070a10cc2de8e810afa21dc027401f827a06a40028021007e016409f80950dee3c3c37a870d0df21d0c02d801f020e0b3491982b4803f04f40d48005007e04fc04a86f71e1e016c84e8241056a08940d48021007e00f402c80950dea1c3437c874304664b642b18ebd041e08440fa800f03320ae40688263008a016c0b5808b0066007c7c691bd005a088c0a58673066e0c0215ac0bb251a056466682548003000418b42a58002291a14fc00118f10a4e0008c508513000462d428580023162133c00117cd097e0008c6684bb0004635425380023192127c00118f909160008c7a846b00045c24231800231d20ffc00118dd07ce0008b8a8397000463b41c98002318a0b1c00118b904fe09e8111826600fa06cd23901b1001600281ff04520724120400583fe015c002813f00b208a43f1822d038e1c843a487d7065e0ccc196824b058245ec26685cd04aa14d498c81cb02c604440fa416384ae096403781a703e61cdc0998ccd02c61d6a09fc057000a10f40ff83a10ce205fc23682c1027e1284149400583fe015c0028ff703fe08147028254800b06a402d808b00b208a41029049045a048437c86f51c1a08ac73f87430e1a078c0228f9910b2139c00281991f1e00ca115c1f51e3608a20ffc13d007d068e1da81a2827b08ac09e804303ea08a411881ff1f7a04740a68205155e0b02118c057045704f40d480211a02089402c81f52362381c3e5822b0582087c78483a30a16041a115c13d035200840fa80591a0208948d88e070f96158c3a6804f0427084c19281068427008402c85631d5206962de8240827b06a402d808b00861f5470f823300b204f476f8d0101863f340ac822506aa0854083912f034a051c075820503323b5c6698fc282bb010c0ae413d89ce04f20aecfbd0476057202bc00100ad04f60d48e1f00b23b7c0ac80c306aa0854083912f028e081476b91a30e35030e0d48e1f00b2158c68082251dbe056416080c3020e3e14102813505b2181a061c1a905820cbc70f80590ac63b7c0ac813d01863eac7528254834b46f44d29229003903a607481a51785082e481890b082a2412100c88d082a224a0ffc3a31e9107f69a28fb083ef100c1d787b883bb12ec02081bf87de11920dec68b076a12d485b41a9800208d20c4c0010042015a035c29b04aa1c4c1024035976a01ac0fc805b006a01142cc8d0125b63edc11e805b04fa2344079807c806b07e401a8d5b037e00d46ad805b0aee166468092db047a077487380f903ee14544778938806b016c2ae859903fa34041b688d1244a08940408d2f006a17240c48c0919fa344c03087e3038e0ec435591448313306c088cde321b101ae5da81a91aba00042cc80570312016c2cc8d0111a24b6c7db823d03ba439c035811111b6356c28a81f6822316342cc8d0100b64b6c11e81dd21ce09f446885c71ab607dc28a88c7127214f4732893c80d734040ee81d700b60e74763808b008a01ac01981bd07d604441a941bd808a0a1414881bd134a160430883991e4e0d4a0c4c0011936000464c81890b32171c64e823f0a4e31840ff8217043231a41c58bec83ff08b446741a9800206a40c485c5193506a60fe8bb50b8a0db46ef90b91a1e010c0d48c3e83fb00042cc805683f3000463941df86ce48920edc39914ea074c24b40cb8aee112c341833d10922f4406541d58bca11040e98a67092d074e220864b073107362f485750bd9070e1a28bb0836f3e7c5384185812a374c725418186ba0d7a0bcc39b08d905be532915e82cb406416041238976115202bc23500ae041a08ac5132631015e08a80570976048c0b281471f5613541fa83ef026e27420b2c229007e00f474386f90dea1d0c38682c91bd9048e02b84bb07de) (ReplayFast.packedGroup 6 0x176c0008e1f0b8e0d842e28e3d1a52013c34d8203150a143c253805300aa0f3c0c085310c56289202ac3050676064a029ccf3034634f2016c0011faa005c0b6828f06c2006200fc3a501120e641b0801f009e00b469d8bab1c3e0d0c674402d8b8a0e94044839906c200b4027c0011dbe428402d8d01085e043c280402d874a02241cc8361003e387c1018a85005a171c01fcd29067a21242608a16805b0e94044839906c2007c1d2808900020e642e38d291cf6387c542820309ae123405a8d2b2692005c11e904b1ba209ec4fd8e65060d007e00083a513c642f47ea8147002e112405a848d09220f442e28375093a00061b082450002007c11a8599047e387c000801f141a0a240f589e9220e25aa000c219043600140168e8500020db401f832f009e058c0be8cf2809f08b47f48e070e8e09240e5403f807e0a12000c005005a086410d82a70b8e086410d833d1092000201fc25d04c2097a000c00111e500b610c82890436094c002802d03da07ac2e281f2805b08b42cc823f0432086c45b874b259d008e002802180460084129810500590086016839f007e0a243c4811d00420a4c12784290cb6130419a8c928043008411a802d0526172405581ca807f0e7c973828880771724127402d83f200340168023004203c41b984c70b920722016c5c906aa094c1978021138d008e0108343046900860378021006a06a4850839f00460a2486884bb02ce094a011c4bb03ba09d4149814704a500860d490a11d0a0524006836d215607fc118829307620c4a00fd0d3035100561cd846f05ea05e2007c3ef03f1002e04587ae800b005402b800b03ea007c01f8015045200141f281a906aa0b04010821900b2003c0ae829a801f08b4160832f025a1d243748dfb1f86003c54d4021803e00fc00581f506aa0e8c023800507ca02940f48f09023a00ec035401f8266007c14d8037002a08a400283e50352384c37c86f50e861c346658f5d017a003c1028021020e091c12a844302e2499408d4021803e0a6c01b81331c261bd400283e50e1a332c06a8f5d040a003c05e86f71e1e1be43a18015045210f401082c122860ae4056402182964994806401f801607d400a8229000a007c2bb802d00420b041978c52804315dc1f28217005a00f409980450aca025c37c86f51d1e1d0c3868095041e078c007819901b1007e01e8133001607d40228015045200141f280591d0e1be437a87430e1a05146f68263233d005600581f5000a06a400a805b003e00fc099802300420b04197804f1a5608941c8404f8352005402d8005001607d400f803f00460084160832f1d0e1bdc787813309fd008e0d4816b233208e4102928104a9008600283e5001607d42568015003e00fc099803d1d0e1bd438682cb0042034c0d48015000a002c0fa801f007e12b474386f90e86003c0608fc3040a089406b40218ac606a474386f50e1a1be43a1803d026607d4022805b0116095c12c823325b2034c05e800f018202fc0198f731f8606841878295052e46ec3058eaa803f030c1aa83f4802b12b400581f5000a0f9414d8015003e0d5401f803701261be437a87430e1a00840118f5d0409008e1f2814b199602f4007805280430d54088401f87ea001200ac00507ea0054160801f065e00141f2821d00420814256806b200e03d2010c1a9002a0e8c10e92d90466007c00290fd029210f400d805502d61d642b8838d018e13340788f0b004601ec4a9401f85820cbc25681a9004200140458241067a197400f83a30e7a243200fc4ad0042029a00ac2c103520084111832f11a628048ed400b834e06a40cd8041001600fc099822b012e12b437c86f7041a1d0c787804f1f8608946958159031a0cd40d2400b800a0fd40058041002a007c14d81eb095a00840cd81a7000a0f94034808d01f2080c078896880d312b42b181a90e521b9c37586e91bf63c3c7ae8fc3040a089487e837f017609542de81592456090200fc4ad0ac606a4680822523621d34703804f0f96084a00ac01505360c9402b40158452069c094400b800a0f94160800b0536099409a804101aa264c38686f70e4606a4197809700f20632005c265026a01040f5809b01aa06b44c9800b00ed0016002829b003e00e403482c1002a07d40f58265013606b4005800f00e21c2c93c409b8e621ccc4c986ed24f2002496f4015802a00fc1608005053609541978a69040a04d401c8047013615dc0108219005a08a40f48565020e12a40cb87210e461ba46fd8e6f041e002c0078199036d026e0028015007e0a6c12a82c1065e29a4102813500b209ac083901f2322128432b8463032e02f439087271cda1ba4747857f14e209442738263041101a600f809b09aa026c0838137003e09542548015007e01a41028147114d026e00a803f003e0954034820507461002034c015007e3ec40af811f14d201846eb8335020e1c7c120814d0ce6413c0c7406189523ec40af8348803f007c0348880803f001400a803f0136007c030814d06ed026e0d48015007e270422181710116051c04d8f91073101a600280f080c3081408f8015007e00ee160820500c20b041978205095a00ec0918106807712b416082d9040a06a404583a3016203d40ac8ef3067a23f200fc205023e06a400a803f0116007c160832f00d2008425682d9024e)) (q (ReplayFast.packedGroup 6 0x16202bc00104ce112c02b85c7048a4be412740418b7e091201ac39b086e076c0ea81cd178603f4145869c805f011c04582be8027154c4c3401182be07f2003c08b006205e2001c003177a08d414d8011016e0f3c1e585c1177e001c5db8aa9154a12d419a808b120e235c19e89bd14020bcc14a82a905624d6a008c011174e004c01786f90e3600d47728b7e806b001c5db829b046a445c52e402f8536000c5de85c1177e001c5db84b500222e9c19880ff0cba16fc5dc87b72535004e0018bbd00222e9c07f8bb5074e001c5db829b00062ef42e08279177d00460088bb500062ef414d85bf177217045df80ff06c2001c5db923f16fe06e44d381370c5d0046008843d171e0a6c0018bbd0b822efc0038bb7096a08d474c81f71761004611a8003177a0a6c1cd808b0732169c9688bb10b822efc19a8007176e12d4009801119be4cb2009ca4b14fa0bcc17884728023001c4898bb6800f000c5de829b000e17045df4007846a0a6c0018bbd00222ed40038bbb247e2dfc035808c8023022c02685ab152e020a003c00306c22ef2001c29b046a004401a8003000e2dfc009806b171e00bc5dd822d04e6171c5df402f802200d4001829b046a001c5bf801300d62e3c09884290cc647743e78e010775004e0018011006a2edc0098bbb0aba3a92009c003046a0a6c0038b7f1c3e2e745db839f0596004401a8599011617142e38bb904062efc0e081ed0cbe129c34589f314720b14517400780ee000e00180070536004401a83cf0b8a171c5dc8bbf0976189c19a8632800f0a6c1ce8599046a17145dc85c7000e2edc9768bb10a62442a003cbbf053608d41e884a1002200d42cc808b08f2108c34581c1000e2a5c9689095044a0b72003cbb90b3208d40388bb08007004401a8bbb0006001c5db801316fe3c9400880350aba08d43d090f717622a5c96882250229004e0088035174e000c0038bb708460ed42cc829b046a06e45ce9225038639aa003c29b046a001c5bf839f00d601e41e840079776166411a8007012a2e3c008803508522eec2cc823520921bc490392251761001e00880350536133c072400380060f3c14d4003802200d45dd8ba7005e2edc1da8423000612a40038b7f1c76210c13b4007971e2e9c0088035053606e40a38b9d026e21847354003802200d42ae8235000605643f780b51762012c1514003802200d421183b50aba004c5bf81331c5a1bc404b8003000e3c12009c3b5002200d42ae829b03722e74020812b1e0e38b400983450e562ec40d78367177100be5dd8011006a166411a8095171e00bc0468b7e812b17dc0b88a03064634ac9a4823c805f004401a812f08520a6c5538aa3046a41240c286f90de2196473f8e8f240e3e645d88a970fde0d9c11281591772383427b824d167a10c427481e7065a03140d540118b320a6c11a839b00222dfc04c8bb7099610dc0ba90ab012a2e9c0a689c5063a19cc3df802f06ce363a04ad1e70129026604c918d0129026623c809501f60a6c11a801116fe0e6c2cc8ba7029a027c00b803e812b0a6c11a801116fe2e3c0358fbd222e2edc0238119173a068c5df401181322eec2ae8095171e412437880a500222eda052c099177602545c790490dea1c3409081850cae0a6c0ec8f8081330a6c04c8ba70cf602545c78121007a030404b86f10dea375c3868f7b176e3e0404dc3e51eb90266116853b012b04cc01e80970df23a3c116829b049a47a419a8ba702322efa03dcc291cda025c725811d2015018e1478063003101e603d807916fd01ee5c7807b006a02365c78125000a03c41fa83ef12a2054c0dc81dd173901ee00284cb09a22edc0de8bbe80f32e3c250800500f200d426584d1176e2efc1da923d0d16071203ccb8f000a01ec5db84cf00f101ee09084a1076a057c24187210f62462c91a829d06e101e697c8bbe80ef0cbc0e340718a62145449f406b873e05c42fb92f5063e34aa02ac69d02ee0262029c06f01e1013e7db80b302da006408581d7006500b619382a8803f00041d285770112007c2eb85e30ade00b4297806b0582348470f86450732193402a816506c21714694804f04062a140298d270d1628c4038816f14ca0cec54b8533146e14dc5194071943a281c3158a3680ab007c016806b00aa0b02035c56f074a086c33585970312015670f85c5229500b600f85e30bae179c2f285df01121fd200fc01f005a0b44160402d8002007c1689117005a010c02d8361047600fa016c5c51c3e007c168802c807f140470a402d950a080c0a1401f803e15ac016805500d601c470f803f19d234ec2938d38807f387c5428203117e171c1e7803e80e31614869406b8b8a00b2034d02501321a8a02ac001003e15ac85e8fd5028e005c70a8501003e00040168fd5002e02d470a89e3043615b42b580550b8a40dc1fa80f106ca123c82685c704fa39940b94055803e00040168fd5002e02d470a92db13c6387c2b5805500322d6413e8f6f0b8a042443f4055805a00047ea80171c2a007c85e81471bd200047ea80171c2a15b42b58da325b6278c10d8e1f07260e94044801916b209f42c085c70b8a160c40a935705fe09c406d8d6f00aa4b849b04055979609845d2402d803e15ac02b401f83120e940448399003e17b4222802d00aa347a02cc0670939015669083dd0bd2) (ReplayFast.packedGroup 6 0x3e604082ab000501be004807a809301bc024407f80de080a001c07f00050206040800280fb01f40014085810a000a06dc36d0005010e0218002808b0114001405b80b6000a06ac0db02ad02e62a880b880ab015406a4079873601e2074c0a701d101fe02d807e8103016c040407d80b601f207ac2ad067d03ce04c900907ed02b603380ac81c716ac055805700ce16bc056c0bd06ca0f2c33f80ac80ab038c02a40f19492382c04940ef8b56006a053c367014d03ae060801880d301a40c389071c6e2242034c8b11c6e21f2027c0690c96111c04b400f886e102a000c001001e013a01fc03f000101a6034800080b30164000405580aa0002074c1df0001006600c800080e3003c0388000805f00bc00040e5801e14ba003c00700010256007809480ef01dc00040e3801e074a06fc2990001036e0808000809b003c02640d9801e1eba06bc00f039d035600781c081a7488c00040d182da0002064c00f1029031e5008000818b003c07540c3801e037a060c347000100c60078030817f038c00040bda5a2000205dd2db000102de84a8000816b459c00040b3a09a0002058cde1000102be88b8000815b003c84d40ab952e0002053d0cd0001029605b8000813f2704000406580ca000204bc00f0731016e02d80008067003c01940939a560002048c0b50001023670a800080cf019c0004029800200a414c408b8002003c04f40898002022413792da80c7018c00040898002003c14a80652692078476c86468107000403281d11c2900b60078001054200b4695407b8002003c84a92d1152e1fbc33f854480f3003c265843703b501ae13f8f7c80bf056402bc7ef0001014643d889103162222025c983130a10544c04041a2de000201ec001073a111c041403580020e7c1b392ec8057009c0a84011801e0004008805b006a3a140218175004e42840a981b9047602dc07485c100be434c17b82fd0502000485c935907ea00ac1fa80f3056e0acc105803d125a23044958929263e23da01ec3f5079e00f48718413124500f620a8417124100ae000805b00fa223c1fd82008023000401a8027000603c401e80b51a56005c02582252096374408e815305fa0bdc178821b0372004499382030b7e2d62008c3f51e3a21fc6ae81eb0072004465483ef0ac6045a008c00100721fbc0558cfd161621f444a8885111200440ad819d005500f602b80411ec2009c9a78001006a0e7c02083f307a242341fa80f102ea42f401e898912ce01441b385bf0aa600840b040418082015e07883cf11150106000800f07ea00d401381530596007c0dc817701e20e7c23c83d121f200f44c4898b211a259c02883670b7e17242a981d5131a1a744c886ad0081014625d8b9e808314f484887f3101e0c444bd810d05c6263c064897c807b03c401e84fd112100f601a839f07a206e42a980f100064234970887e806b009c0a89351006a089a01dc06b000100d60138001011e04cc0a880351d8e21ec73382b707ea228c45488a5083202ba01ac133011e05447b04027804e4564000402982ea2f0a013c001004e110c01485ab00f100a60008027000a08dc1e68a8d1405009e94780008047003c21b84cb1d7e0e6c339866d080e076a010c00f0bca0732005c00f00020e6c00584cb03aa00d42ba81cd014a03f47c086950d7d003e045800080130da40014001800200240fc400180020d8402b4001835200042e0800f099e00241f783f5097626241218a0d14d5000606e8001049e040c0e540018042000413380270046029a010c03b035100060008021053d009e0788009250d003e004800f03f1008e0d4811d02824284133400f8012003c01482450462128c2118023004d00a61188009001e06a4014857724ea099c1cf803d023a0fcc2e0824f08b216fc152403d846200a482287ab1cfe06a42e09215049d00a611884a308460024007829f0002009e82d82668023030401c834500a2096a006c11f002100260068009053e000413381330462009c0e5829f035203fc2e38245049e427407787b70e4d009e2e281a8801b002411881a9004e072c0108267026600f40064021835200840204027804e099c29a8577001208c42578029000603c403d813504a60d5415280f904064b844b4407b807206a403d8149129e0f3c4aa407b84620a4c0bd820701823ec44a389610e2e375c0a6846b0e1a1c7c129896301a20b540c8402983523eb48508e85052604743bd81fe804f0024118803d026606a4006c01101220a4c37b8f0f213a0bbc127811904a500260068009026600f40d480970dee3c3c84e85c1049d002627d806f001a06a4265843707360914099803d001214d42e485c5049e0a7c19a8a790aba01ec04981851d02094c3a486f50cae023489e82510e1a05e4149822f07ca009c45c40098396003412284fb035200a41b481ff007a04cc0d484cb086e025c37886f50dee1dd43868f0f1e8238641fe80090932034c0ac9234805342ac0d4400d8352132c1cd8267005213ec3ec800d048900a60d48267000200a400185c10b7e093c0e58335178100a60448e85214205342658437073600a2055c4bb037d029e1c38e3a814b17a42ec83f68047008c000829e813f4b6c3238e148133175c93340958996172401a408d899648ea041c56f00f3022c1cc407786d64562038d04d050e))) (q (q (ReplayFast.packedGroup 6 0x370c444401b80061a9400d84d700430084487890d0d52241a010c021128a1ad449b40218d561ac449a401b8006001c04f9351115a228435588aa8027003400286a5067a00ec17982b10026005400d401d8436002a00dc0030d4a135c263935a802b000c00880048027000c008800300760abc15889bd09ae060c9aa400f8d4a16c4078400d800a003c470801311a61ac400688d68027003c47080050d4a00ec15888d511ba1ab41e788d6801f1a94009800f0059004e00283cb11a9003e02a8699019216c42498092801b0f3c46a400781aa000e0038003003a0014007814d02962fd401c800d183a10dc2658015184a19cc7c083e51eba264c3758b4f002500560018039003a014c08e8005098e0cd484e897f0e420054374809a801f003c0128002801f000c0038005001e303c1978bc10027172460f40078006007408e8005000e004c70986f50dee39bc7878b4f213a3d92009c003000a0074009814b1d9e1bdc78786f51cde1bc46eb8037023a01b40fd909d169e006c6b78d4b00520d9c01080a7005e0f940118f808037001400e814b023a19cc01083e51f02172465c8fb11ac5004e00e808f029e000c76786f51cde00dc0098031000a0e6c00d855b1902000c76786f51cde00dc0fd8b4f1a9617246a2403183f6346a009c01d0006001476786f71e1e1bd4737811d006242745a780131a5100c60018ecf0dee3c3c37a8e6f0df21d0c01b801d023a0cbc0c68159016208947ed8072805f147c05e4029997e33fc6b440219f66000a00ec00300a6220400180050736112c00e8021059600a444884cb005a225c0178889066a0cb4199803d112a18d40188f33112617cc370866710121fdc7948614806300141cd8029112200f443d8885019e22342308031012d00f6440801d004200a4448887b05f2119c44280cf111900c600e8005073600a444884cb005a225c44a8003110200840178889065a0cd41658007089622142ff86e10b3203ca017c2cb005e00ec15882eb05e621fc4498885112a07c40f5924e80530074010887b110200141cd84a1031601440348075007627c491d806a803b2204002839b09a217242e083d100a2010403a847313e210f401f400f800e002a001c0050006016c05d80fb01b616fc00c8b590061000e02d839b001e02fc00183d1008e470400c400f801e000e26884cb00b602ec04880fb0736001c1e7800301de172a007c0fb00b602ec048839b000e002c1e8888104420114062807d008e2d62003c007001e00142e28a9f00a6222a007c0050b8a017405a8007001e0d8400e8058800f0e8400380050b8a01ba003c05b06c200a400285c701f602ec00c800716b203fc73b4031a3820212014c029006200ce2e380048063001419e8077087a016c1b083a101f6013401e804f012e03ac05d80fd0b0a160c04191c101fe02a403e8d29008a09b4080402980b600142e3800786c2001a007c361074200142e385c505a202bc007805b00de001e048803f000e01e2007c0050b8a171c70f801f00fe4b840078a9f1429003e00282d1015e387c00f83610742019c05a80ab00ae016406980bb007e03f433f80ad01ca09b401885850201000e937806b000602140229210800f188c66f800f00520f5c003401d80ce02ec02b80ab06c20e8433f8097006207bc2c0858501662d64239846d003a075c76c8049006501761d083cf00f501362e280fb01fa3992000c08d0122010c8258dd100020314060810f01a1011e071839b153e010407d85ab009a006c068403b818e0cfa017c0c701e9005e70f800a80271724691400b800a002c2df800b0b92002c017801300c6005c04680fd01ee02ec5ac8047067e222419a887f03d633e2009c00b005e0e7c050904b01ba00ec009805d028e0bc417e801117a21724030cd6900c232fa02ec00b005e412c01d801301ba1724065403b8b920534012c05300430cf40124013801617241cf80130126412c005802f0042054c0878097201202641fc833d1092238c481822d022500860dc81470022172401d8021195100ee1a18d5e8043343468881bd1a25004e1cf904b00260f4400585c9004201948af80fd00c600bc01d804b8022135a01dc5c9029a03dc012c8491111004e0108065047a0a0c146802501fa0e7c050904b001603a400985c9029a025410f80b901d2037c825814d00c600bc07b83cf0a8e15342ab8089130d004e031800b005e03f407b80e900220fd406f83cf0025008607e904b073e018c048801900020a4401d8021019a022a017c05b01f6010c06d80bb0b7e2d64040400b873e00bc025805b01f6010c048904b01423ef4062814d01a2035c06c805d0b56002a02ec05d008e01c2025c02f009601740dc8047013a01c60718070813b0e7c54f83d109a20cf44248900805f00bc06b801101c2012e970807f00a621fa017c0a5005e00441cf809d01c62a7a017c0a5073e00440178a9f01be0f442e586d307ea014c54f804a814b4d1c023805b01f602440528011000102962e080a503724d1c0a9805b012203ec1cf810f0205035e10f8dd101ae010a070c39f00b6010c04880bb20960284062917481af4b8403f88b4818b09fc07380e1018a01f40d980d68207025c07585ab0b95038e07180aa82030ce41618a3e81ff47041e78084816f002405b40fd84fa1f9a07dc05b0119) (ReplayFast.packedGroup 4 0x2d2a000c0010329009e0038d74804b001c6b74023800e33e2010c5c9000900761b380048033001c6124013800e001400180dd0026006200dc007000a000c00cc5c71ac1004e1bd800180020012008c0031835000600885c90001003e0018c1b07ea014c78e40018002003c001929507ea014c446930d00264204709401380060fbc6ad400f865e004a000c05b001e0064000800a803300442e3805b0022006c8e085c10031006e00d82211101006e02280fb0022170402d80bb00322d648e0807c8023000c00388490036004400e802b1ad100760018007003621240088d6124ea3092008c003000e3584008814700c1006e0038849003630941cf801d0145006e0018007003600446b4401b8006001c51a40018b8a0002009c01f0015003e0018010801b000c26b4007801a004c0038003000a00440018005073e007435284d7005a006c01040078006004c3528007001e135c2638bcc8037000c71a400f8006009c0aa8022800f004c006801b004a001c0148053001e03ea014c00500361a940128007005200b2012c025003600143528023005a38a41ce8301044206ec0da8269018600a61e5888a8047000c01140258006006c35282fd004a008e04f935100450096696840f0125008e19a88a08037000c00286a50036012c3528335089a)) (q (ReplayFast.packedGroup 3 0x6000800d0036004c0438006801b006c00785770019006e00a80210002006c3c18ecf1a8a43c46b1401b801e15dc00580010361003600580188003003c000872118523b3c3918e6f0aee00340058b4f183d0036000872118523b3c00680210031003600e802f006a008400680308003004c25d805f0001004e009802b004200b2009c00f0aee1e0c0058010801f0374009801b001e387c00f91050e4639bc5a7872903d600da01dc06d01f1001605b800480130024002403981b6001201ac035000900de1c1800480630f44002402f873e0012001c0031ab1001e0038d4a805b000c6ad402b8006001c6b04029800e) (q (ReplayFast.packedGroup 2 0x30842118001182e0d141d791b908a100060068001000e001400480bd01da10342f480212072003a00bc033000f003c000800d003600640218017004600a401d8039004a0024003800b04c20d84013401b8026006c015801d8976063c79e8720803704ec015401382b200360068090801f000407d400d80b6) (ReplayFast.packedGroup 1 0x181330001000e00280150002004c00184af1c61001600080130039000600a800500023072002c0170015000600b80130022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30419 : (runProg 6 (evenMask 217) (s30419,get4 s30419 0) p30419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),Z5337,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2172 44),Z6931,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z190 u72 72),(R (R (R (R Z4736 u8 8) u12 12) u22 22) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1382 91),Z5730,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2402,Z7139,Z2402,Z2402⟩,Z3207⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1549,Z6288,Z1549,Z1549⟩,⟨Z2574,Z7536,Z2574,Z2574⟩,Z3385⟩,⟨⟨(R Z775 u80 80),(R (R Z5012 u12 12) u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1882 37),Z6722,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2780 120),Z7775,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3980 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5375 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2276,(R (R Z6998 u34 34) u98 98),Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z296 u72 72),(R (R Z4757 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1401 27),Z5974,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z7168,Z2435,Z2435⟩,Z3262⟩,⟨⟨(R u16 Z673 16),(R (R Z4869 u8 8) u72 72),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1591 91),(R (R Z6536 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,(R (R Z7692 u34 34) u98 98),Z2626,Z2626⟩,Z3470⟩,⟨⟨(R u65 Z859 65),Z5082,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1939 101),Z6801,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),Z7804,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4022 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5432 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2316 101),Z7025,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4791 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1494 u85 85),Z6046,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u16 Z2451 16),Z7362,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3294⟩,⟨⟨(R u10 Z689 10),(R (R Z4901 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6559 u34 34) u98 98),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7735 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3519⟩,⟨⟨Z932,Z5140,Z932,Z932⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6848,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u120 Z2893 120),Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5540,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2356,Z7089,Z2356,Z2356⟩,Z3175⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1528,Z6134,Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z7390,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3339⟩,⟨⟨(R u16 Z729 16),(R Z4930 u12 12),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1814 u103 103),Z6614,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 Z2708 37),(R (R Z7758 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3577⟩,⟨⟨Z985,Z5196,Z985,Z985⟩,⟨(R u121 Z2109 121),Z6881,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2938 121),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1053 21),Z5341,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z2214,Z6953,Z2214,Z2214⟩,(R u121 Z2975 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4740 u8 8) u12 12) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1387 91),Z5746,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z7143,Z2407,Z2407⟩,Z3211⟩,⟨⟨(R Z644 u5 5),(R (R Z4853 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1554 27),Z6370,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u98 98),Z7541,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3412⟩,⟨⟨(R u16 Z787 16),(R Z5022 u12 12),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1890 101),Z6740,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2790 120),Z7785,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5398,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u37 Z2285 37),Z7003,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3074⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4765 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2439 16),Z7314,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3267⟩,⟨⟨(R u10 Z677 10),(R (R Z4877 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1598 91),(R (R Z6540 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R (R Z7696 u34 34) u98 98),Z2639,Z2639⟩,Z3475⟩,⟨⟨Z898,(R Z5091 u22 22),Z898,Z898⟩,⟨(R u37 Z1960 37),Z6830,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2834 120),Z7809,(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4032 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5462 u22 22),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2325,Z7030,Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4796 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u85 85),(R (R Z6064 u34 34) u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2455 16),Z7367,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u120 Z3299 120)⟩,⟨⟨Z706,(R (R Z4906 u12 12) u22 22),Z706,Z706⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6566 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2680 120),(R (R Z7739 u34 34) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3546⟩,⟨⟨(R u27 Z941 27),Z5146,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6854,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 Z2902 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4328 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,(R Z5548 u36 36),Z1344,Z1344⟩,⟨Z2370,Z7122,Z2370,Z2370⟩,Z3192⟩,⟨⟨(R u91 Z554 91),(R (R Z4819 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1536,Z6140,Z1536,Z1536⟩,⟨Z2542,Z7516,Z2542,Z2542⟩,Z3353⟩,⟨⟨Z737,(R Z4946 u12 12),Z737,Z737⟩,⟨Z1851,Z6666,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7762 u34 34) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3598⟩,⟨⟨(R u24 Z1000 24),(R Z5313 u22 22),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6892,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z2942 121),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5356,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2221 u108 108),Z6983,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z4744 u8 8) u12 12) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R Z5759 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,Z7149,Z2421,Z2421⟩,Z3240⟩,⟨⟨Z657,(R (R (R Z4859 u8 8) u36 36) u72 72),Z657,Z657⟩,⟨(R u27 Z1566 27),Z6398,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2593 u98 98),Z7555,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3420⟩,⟨⟨(R u16 (R Z800 u12 12) 16),(R Z5028 u12 12),(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u101 Z1898 101),Z6770,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2794 120),Z7790,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4000 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1158 24),Z5407,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2294 37),Z7007,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z326 u5 5),(R (R Z4773 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1427 91),Z6010,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R (R Z7353 u34 34) u98 98),Z2443,Z2443⟩,Z3274⟩,⟨⟨Z681,(R (R Z4884 u8 8) u72 72),Z681,Z681⟩,⟨(R u24 Z1621 24),(R (R Z6548 u34 34) u98 98),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2645,Z7701,Z2645,Z2645⟩,Z3493⟩,⟨⟨(R Z908 u22 22),Z5108,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1970 37),(R (R Z6839 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2841 120),Z7815,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4044 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5518,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2341,(R (R Z7058 u34 34) u98 98),Z2341,Z2341⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R (R (R Z4800 u8 8) u22 22) u72 72),(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨Z1507,Z6086,Z1507,Z1507⟩,⟨Z2475,Z7372,Z2475,Z2475⟩,(R u120 Z3305 120)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4912 u12 12),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1782,Z6578,Z1782,Z1782⟩,⟨Z2687,(R (R Z7744 u34 34) u98 98),Z2687,Z2687⟩,Z3551⟩,⟨⟨(R u91 Z967 91),Z5158,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6860,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u120 (R Z2910 u88 88) 120),Z3816⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4528,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1357 u74 74),Z5579,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2378,(R (R Z7129 u34 34) u98 98),Z2378,Z2378⟩,Z3198⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4826 u8 8) u72 72),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1540,Z6166,Z1540,Z1540⟩,⟨Z2559,(R (R Z7526 u34 34) u98 98),Z2559,Z2559⟩,Z3372⟩,⟨⟨Z765,(R (R Z4959 u12 12) u22 22),Z765,Z765⟩,⟨(R (R Z1866 u98 98) u108 108),Z6690,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z7766 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R u24 Z1008 24),(R Z5321 u22 22),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6897,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,Z2946,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3891,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z5370,Z1140,Z1140⟩,⟨(R u44 Z2235 44),(R (R Z6993 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z290,(R (R Z4751 u8 8) u72 72),Z290,Z290⟩,⟨(R u27 Z1395 27),(R Z5780 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),Z7159,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3257⟩,⟨⟨Z669,(R (R (R Z4863 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨(R u91 Z1584 91),Z6526,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,Z7566,Z2613,Z2613⟩,Z3446⟩,⟨⟨Z830,(R Z5073 u22 22),Z830,Z830⟩,⟨(R (R u101 Z1904 101) u103 103),Z6777,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2806,Z7794,Z2806,Z2806⟩,Z3696⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1194,Z5417,Z1194,Z1194⟩,⟨(R u101 Z2307 101),Z7013,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4786 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨(R u44 Z2447 44),(R (R Z7358 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 Z685 16),(R (R Z4889 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6555 u34 34) u98 98),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2651,Z7719,Z2651,Z2651⟩,Z3509⟩,⟨⟨Z921,Z5125,Z921,Z921⟩,⟨(R u37 Z1974 37),(R (R Z6844 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2887 120),Z7835,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4092 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5530,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),Z7084,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3166⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1521 u22 22),Z6114,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2485 u80 80),Z7376,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3313⟩,⟨⟨Z724,(R (R Z4922 u12 12) u22 22),Z724,Z724⟩,⟨(R Z1789 u36 36),Z6592,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2693,(R (R Z7754 u34 34) u98 98),Z2693,Z2693⟩,Z3570⟩,⟨⟨(R u91 Z977 91),Z5177,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),Z6874,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2932 121),Z3821⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z4652,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u91 Z1378 91),Z5660,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R (R Z7134 u34 34) u98 98),Z2382,Z2382⟩,Z3203⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z4833 u8 8) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1544,Z6262,Z1544,Z1544⟩,⟨(R Z2565 u34 34),(R (R Z7530 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3378⟩,⟨⟨(R Z771 u80 80),(R Z4968 u12 12),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6704,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7771,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3645⟩,⟨⟨Z1029,Z5329,Z1029,Z1029⟩,⟨(R (R Z2168 u74 74) u98 98),Z6924,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2950 57),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),Z5338,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2175 44),(R (R Z6949 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z191,(R (R (R Z4737 u8 8) u12 12) u72 72),Z191,Z191⟩,⟨(R u91 Z1383 91),Z5735,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,Z7140,Z2403,Z2403⟩,Z3208⟩,⟨⟨(R Z640 u5 5),(R (R Z4850 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1550,Z6358,Z1550,Z1550⟩,⟨Z2578,Z7537,Z2578,Z2578⟩,Z3386⟩,⟨⟨Z776,(R (R Z5013 u12 12) u36 36),Z776,Z776⟩,⟨(R u37 Z1883 37),Z6723,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2781 120),Z7782,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5376 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R (R Z6999 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u27 Z1403 27),(R (R Z5989 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2436 44),(R (R Z7310 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3263⟩,⟨⟨(R u16 Z674 16),(R (R Z4873 u8 8) u72 72),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1592 91),(R (R Z6537 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,(R (R Z7693 u34 34) u98 98),Z2627,Z2627⟩,Z3471⟩,⟨⟨(R u65 Z866 65),Z5083,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1940 101),Z6804,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2830 u56 56),Z7805,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4023 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),(R Z5441 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2317 101),Z7026,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4792 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1495 u85 85),(R (R Z6061 u34 34) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2452 44),Z7364,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u10 Z690 10),(R (R Z4902 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1659,(R (R Z6560 u34 34) u98 98),Z1659,Z1659⟩,⟨(R u120 Z2674 120),(R (R Z7736 u34 34) u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3524⟩,⟨⟨Z933,Z5141,Z933,Z933⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6850,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 Z2896 120),Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R Z5544 u36 36),Z1307,Z1307⟩,⟨Z2358,Z7094,Z2358,Z2358⟩,Z3178⟩,⟨⟨(R u91 Z546 91),(R (R Z4815 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1529,Z6135,Z1529,Z1529⟩,⟨(R u121 Z2529 121),Z7397,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨(R u16 Z731 16),(R Z4935 u12 12),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1815,Z6618,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7759 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3589⟩,⟨⟨Z989,(R Z5208 u22 22),Z989,Z989⟩,⟨Z2112,Z6883,Z2112,Z2112⟩,(R u121 Z2939 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1057 21),Z5350,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2217 u108 108),Z6956,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R (R Z4741 u8 8) u12 12) u36 36) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z5751,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,Z7144,Z2411,Z2411⟩,Z3219⟩,⟨⟨Z645,(R (R Z4856 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1559 27),Z6379,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2589,Z7545,Z2589,Z2589⟩,Z3413⟩,⟨⟨(R u16 Z793 16),(R Z5023 u12 12),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1891 101),Z6744,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2791 120),Z7786,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5400,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z2287 37),Z7004,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4766 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),Z5994,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),(R (R Z7343 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3268⟩,⟨⟨(R u10 Z678 10),(R (R Z4880 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1606,(R (R Z6545 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2641,Z7697,Z2641,Z2641⟩,Z3488⟩,⟨⟨Z899,(R (R Z5092 u22 22) u36 36),Z899,Z899⟩,⟨(R u37 Z1961 37),Z6833,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2836 120),Z7810,(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3747⟩⟩,⟨⟨⟨Z88,(R (R Z4038 u8 8) u72 72),Z88,Z88⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z5466 u22 22) u36 36),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2329,Z7031,Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4797 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,Z6066,Z1500,Z1500⟩,⟨Z2463,Z7368,Z2463,Z2463⟩,(R u120 Z3301 120)⟩,⟨⟨Z707,(R Z4907 u12 12),Z707,Z707⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6568 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2684 120),(R (R Z7740 u34 34) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3547⟩,⟨⟨(R u27 Z945 27),(R Z5148 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u120 Z2049 120),Z6855,(R u120 Z2049 120),(R u120 Z2049 120)⟩,(R u120 (R Z2907 u88 88) 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4330 u22 22) u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1351,Z5552,Z1351,Z1351⟩,⟨Z2371,Z7124,Z2371,Z2371⟩,Z3193⟩,⟨⟨(R u91 Z555 91),(R (R Z4821 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1537,Z6154,Z1537,Z1537⟩,⟨Z2548,(R (R Z7522 u34 34) u98 98),Z2548,Z2548⟩,Z3355⟩,⟨⟨Z739,(R (R Z4952 u12 12) u22 22),Z739,Z739⟩,⟨Z1854,Z6678,Z1854,Z1854⟩,⟨(R u101 Z2729 101),(R (R Z7763 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3599⟩,⟨⟨(R u24 Z1001 24),(R Z5315 u22 22),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u10 Z2124 10),Z6893,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2943 121),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5361,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2224 44),Z6986,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R Z4748 u8 8) u12 12) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1392 91),(R Z5772 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z7150,Z2424,Z2424⟩,Z3245⟩,⟨⟨Z665,(R (R (R Z4860 u8 8) u36 36) u72 72),Z665,Z665⟩,⟨(R u27 Z1571 27),(R (R Z6494 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7556,Z2594,Z2594⟩,Z3441⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5029 u12 12),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1901 101),Z6771,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2795 120),Z7791,(R u120 Z2795 120),(R u120 Z2795 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4004 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1160 21),Z5411,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2296 37),Z7008,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z343,(R (R Z4776 u8 8) u72 72),Z343,Z343⟩,⟨(R u91 Z1428 91),Z6014,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2444 16),(R (R Z7354 u34 34) u98 98),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3277⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R (R Z4886 u8 8) u72 72),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z6550 u34 34) u98 98),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2646,Z7702,Z2646,Z2646⟩,Z3495⟩,⟨⟨Z910,Z5115,Z910,Z910⟩,⟨(R u37 Z1971 37),(R (R Z6840 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2845,Z7816,Z2845,Z2845⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4048 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5519,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z7059,Z2342,Z2342⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R u10 Z481 10) u12 12),(R (R (R Z4802 u8 8) u22 22) u72 72),(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1510,Z6090,Z1510,Z1510⟩,⟨(R Z2482 u108 108),Z7373,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u120 Z3307 120)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4913 u12 12),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1786 u36 36),Z6580,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 Z2690 120),(R (R Z7745 u34 34) u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3563⟩,⟨⟨(R u91 Z970 91),Z5172,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u57 Z2076 57),Z6869,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u120 (R Z2911 u88 88) 120),Z3817⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4548,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1358 u74 74),Z5584,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2379,(R (R Z7131 u34 34) u98 98),Z2379,Z2379⟩,Z3200⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z4827 u8 8) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1541,Z6168,Z1541,Z1541⟩,⟨(R Z2562 u34 34),(R (R Z7527 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3373⟩,⟨⟨Z766,(R (R Z4963 u12 12) u22 22),Z766,Z766⟩,⟨(R Z1867 u98 98),Z6694,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2740 101),(R (R Z7767 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3620⟩,⟨⟨Z1013,(R Z5326 u22 22),Z1013,Z1013⟩,⟨(R (R Z2164 u98 98) u108 108),Z6900,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2947 57),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3974 u8 8) u12 12) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5371,Z1141,Z1141⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),(R (R Z6995 u34 34) u98 98),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z293,(R (R Z4752 u8 8) u72 72),Z293,Z293⟩,⟨(R u27 Z1396 27),Z5954,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),Z7160,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3258⟩,⟨⟨Z670,(R (R (R Z4865 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨(R u91 Z1585 91),(R (R Z6533 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,(R (R Z7688 u34 34) u98 98),Z2616,Z2616⟩,Z3447⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5076,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1933 101),Z6795,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2817,Z7795,Z2817,Z2817⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z5421 u22 22) u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),Z7014,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z352 u103 103),(R (R Z4787 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u21 Z1455 21),Z6026,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R (R Z7359 u34 34) u98 98),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u16 Z686 16),(R (R Z4891 u8 8) u72 72),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1654 u88 88),(R (R Z6556 u34 34) u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2656,Z7721,Z2656,Z2656⟩,Z3512⟩,⟨⟨Z926,Z5127,Z926,Z926⟩,⟨Z1983,(R (R Z6845 u34 34) u98 98),Z1983,Z1983⟩,⟨(R u120 Z2888 120),Z7836,(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4096 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5535,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z7085 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3172⟩,⟨⟨(R (R u10 Z485 10) u12 12),(R (R (R Z4808 u8 8) u22 22) u72 72),(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R Z1524 u22 22),Z6126,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7384,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3317⟩,⟨⟨(R u16 Z725 16),(R Z4923 u12 12),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1811,Z6594,Z1811,Z1811⟩,⟨Z2700,(R (R Z7755 u34 34) u98 98),Z2700,Z2700⟩,Z3572⟩,⟨⟨(R u91 Z979 91),Z5178,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),Z6877,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2933 121),Z3822⟩⟩,⟨⟨⟨Z187,(R (R (R Z4733 u8 8) u12 12) u72 72),Z187,Z187⟩,⟨(R u91 Z1379 91),Z5662,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2394,(R (R Z7135 u34 34) u98 98),Z2394,Z2394⟩,Z3204⟩,⟨⟨Z618,(R (R Z4836 u8 8) u72 72),Z618,Z618⟩,⟨Z1545,Z6278,Z1545,Z1545⟩,⟨(R Z2567 u34 34),Z7531,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3380⟩,⟨⟨(R Z772 u80 80),(R Z4993 u12 12),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1878 37),Z6706,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7772,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3647⟩,⟨⟨Z1030,Z5333,Z1030,Z1030⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6927,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z2951 57),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1040 u88 88),Z5339,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2179 44),Z6950,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z192 u72 72),(R (R (R Z4738 u8 8) u12 12) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z7141,Z2404,Z2404⟩,Z3209⟩,⟨⟨(R Z642 u5 5),(R (R Z4851 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1551,(R (R Z6362 u34 34) u98 98),Z1551,Z1551⟩,⟨Z2580,Z7538,Z2580,Z2580⟩,Z3388⟩,⟨⟨(R u16 Z780 16),(R (R Z5018 u12 12) u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u37 Z1885 37),(R (R Z6738 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2783 120),Z7783,(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z5377 u36 36),Z1148,Z1148⟩,⟨(R u37 Z2281 37),(R (R Z7000 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u44 Z3066 44)⟩,⟨⟨Z298,(R (R Z4759 u8 8) u72 72),Z298,Z298⟩,⟨(R u91 Z1421 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,Z7311,Z2437,Z2437⟩,Z3264⟩,⟨⟨(R u16 Z675 16),(R (R Z4874 u8 8) u72 72),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1596 91),(R (R Z6538 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,(R (R Z7694 u34 34) u98 98),Z2630,Z2630⟩,Z3472⟩,⟨⟨(R Z878 u85 85),Z5085,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1941 101),Z6805,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2831 u56 56),Z7806,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1206 24),(R Z5443 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2320 101),Z7027,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4793 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1496,(R (R Z6062 u34 34) u98 98),Z1496,Z1496⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7365,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3297⟩,⟨⟨Z691,(R (R Z4903 u8 8) u72 72),Z691,Z691⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6562 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2676,(R (R Z7737 u34 34) u98 98),Z2676,Z2676⟩,Z3525⟩,⟨⟨Z934,Z5143,Z934,Z934⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6851,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u120 Z2897 120),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4214 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u10 Z1324 10),(R Z5545 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2359,(R (R Z7118 u34 34) u98 98),Z2359,Z2359⟩,Z3180⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1530,Z6136,Z1530,Z1530⟩,⟨Z2537,(R (R Z7512 u34 34) u98 98),Z2537,Z2537⟩,Z3351⟩,⟨⟨(R u16 Z732 16),(R Z4938 u12 12),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1817 u103 103),Z6628,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7760 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3591⟩,⟨⟨(R u24 Z995 24),Z5261,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2117,Z6885,Z2117,Z2117⟩,(R u121 Z2940 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5352,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2219 u108 108),Z6958,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4742 u8 8) u12 12) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),Z5752,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2412,Z7146,Z2412,Z2412⟩,Z3233⟩,⟨⟨Z647,(R (R Z4857 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1560 27),Z6390,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2590 u98 98),Z7552,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3415⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R Z5026 u12 12),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u101 Z1892 101),Z6765,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2792 120),Z7788,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3995 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5401,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z2290 37),Z7005,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3100⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4767 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1425 91),Z5998,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),Z7344,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3270⟩,⟨⟨Z679,(R (R Z4881 u8 8) u72 72),Z679,Z679⟩,⟨(R u24 (R u16 Z1614 16) 24),(R (R Z6546 u34 34) u98 98),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2642,Z7699,Z2642,Z2642⟩,Z3489⟩,⟨⟨(R Z904 u22 22),(R Z5093 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1962 37),Z6835,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2837 120),Z7811,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4040 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5509,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2335,Z7036,Z2335,Z2335⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4798 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1501,Z6078,Z1501,Z1501⟩,⟨Z2464,Z7369,Z2464,Z2464⟩,Z3303⟩,⟨⟨Z717,(R Z4910 u12 12),Z717,Z717⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6570,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2685 120),(R (R Z7742 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3548⟩,⟨⟨(R u27 Z954 27),(R Z5150 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u120 Z2051 120),Z6857,(R u120 Z2051 120),(R u120 Z2051 120)⟩,(R u120 (R Z2908 u88 88) 120),Z3811⟩⟩,⟨⟨⟨Z139,(R Z4382 u36 36),Z139,Z139⟩,⟨(R Z1354 u74 74),Z5569,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2376,Z7126,Z2376,Z2376⟩,Z3194⟩,⟨⟨(R u91 Z557 91),(R (R Z4823 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1538,Z6158,Z1538,Z1538⟩,⟨Z2552,(R (R Z7523 u34 34) u98 98),Z2552,Z2552⟩,Z3357⟩,⟨⟨Z761,(R (R (R Z4956 u12 12) u22 22) u36 36),Z761,Z761⟩,⟨Z1863,Z6682,Z1863,Z1863⟩,⟨(R u101 Z2732 101),(R (R Z7764 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3602⟩,⟨⟨(R u24 Z1002 24),(R (R Z5317 u22 22) u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z2129 44),Z6895,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2944 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1138,(R Z5363 u36 36),Z1138,Z1138⟩,⟨(R u44 Z2226 44),Z6990,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R Z4749 u8 8) u12 12) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1393 91),(R Z5774 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z7151,Z2427,Z2427⟩,Z3247⟩,⟨⟨Z666,(R (R (R Z4861 u8 8) u36 36) u72 72),Z666,Z666⟩,⟨(R u27 Z1572 27),Z6498,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,Z7559,Z2600,Z2600⟩,Z3443⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z5033 u12 12),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u101 Z1902 101),Z6774,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2799,Z7792,Z2799,Z2799⟩,Z3692⟩⟩,⟨⟨⟨Z35,(R (R Z4006 u8 8) u72 72),Z35,Z35⟩,⟨(R u21 Z1164 21),Z5415,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2299,Z7010,Z2299,Z2299⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1429 91),Z6016,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2445 16),(R (R Z7356 u34 34) u98 98),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3280⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R (R Z4887 u8 8) u72 72),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z6553 u34 34) u98 98),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2647,Z7703,Z2647,Z2647⟩,Z3496⟩,⟨⟨Z914,Z5116,Z914,Z914⟩,⟨(R u37 Z1972 37),(R (R Z6842 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2858 u103 103),Z7817,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4082 u12 12) u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5521,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z7060,Z2345,Z2345⟩,Z3155⟩,⟨⟨(R (R u10 Z482 10) u12 12),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨Z1513,Z6094,Z1513,Z1513⟩,⟨(R (R Z2483 u80 80) u108 108),Z7374,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u120 Z3308 120)⟩,⟨⟨(R Z721 u80 80),(R Z4914 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1787 u36 36),Z6586,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2691 120),(R (R Z7746 u34 34) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3564⟩,⟨⟨(R u91 Z971 91),Z5175,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2086,Z6870,Z2086,Z2086⟩,(R u57 Z2929 57),Z3818⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4556 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1364 27),Z5605,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2380,(R (R Z7132 u34 34) u98 98),Z2380,Z2380⟩,Z3201⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1542,(R (R Z6254 u34 34) u98 98),Z1542,Z1542⟩,⟨Z2563,(R (R Z7528 u34 34) u98 98),Z2563,Z2563⟩,Z3375⟩,⟨⟨Z768,(R (R Z4964 u12 12) u22 22),Z768,Z768⟩,⟨(R (R Z1868 u98 98) u108 108),Z6698,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2748 u85 85),(R (R Z7768 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3642⟩,⟨⟨Z1018,Z5327,Z1018,Z1018⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6922 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2948 57),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3976 u8 8) u12 12) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5372,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),(R (R Z6996 u34 34) u98 98),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z294 u72 72),(R (R Z4754 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1398 27),Z5958,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u103 103),Z7162,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3259⟩,⟨⟨Z671,(R (R (R Z4866 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u91 Z1586 91),(R (R Z6534 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,(R (R Z7689 u34 34) u98 98),Z2618,Z2618⟩,Z3449⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5078 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1934 101),(R (R Z6796 u34 34) u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2823,Z7796,Z2823,Z2823⟩,Z3727⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4016 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5426 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2311 101),Z7015,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z406,(R (R Z4788 u8 8) u72 72),Z406,Z406⟩,⟨Z1470,Z6030,Z1470,Z1470⟩,⟨Z2449,(R (R Z7360 u34 34) u98 98),Z2449,Z2449⟩,(R Z3290 u56 56)⟩,⟨⟨(R u16 Z687 16),(R (R Z4895 u8 8) u72 72),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6557 u34 34) u98 98),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2662,Z7728,Z2662,Z2662⟩,Z3515⟩,⟨⟨Z930,Z5136,Z930,Z930⟩,⟨Z2011,(R (R Z6846 u34 34) u98 98),Z2011,Z2011⟩,⟨(R u120 Z2890 120),Z7837,(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u12 12),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5537,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),Z7086,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3173⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1526 u22 22),(R (R Z6130 u34 34) u98 98),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7386,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3319⟩,⟨⟨(R u16 Z726 16),(R (R Z4927 u12 12) u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1812 u103 103),Z6610,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 Z2703 37),(R (R Z7756 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩,⟨⟨(R u91 Z980 91),Z5180,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),Z6879,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2934 121),Z3823⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4734 u8 8) u12 12) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1380 91),(R Z5710 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2398,(R (R Z7136 u34 34) u98 98),Z2398,Z2398⟩,Z3205⟩,⟨⟨Z628,(R (R Z4838 u8 8) u72 72),Z628,Z628⟩,⟨Z1546,Z6282,Z1546,Z1546⟩,⟨Z2568,Z7533,Z2568,Z2568⟩,Z3382⟩,⟨⟨(R Z773 u80 80),(R Z5003 u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1879 37),Z6710,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7773,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3649⟩,⟨⟨Z1031,Z5334,Z1031,Z1031⟩,⟨Z2170,Z6928,Z2170,Z2170⟩,(R u57 Z2952 57),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1041 u88 88),Z5340,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2207,Z6951,Z2207,Z2207⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4739 u8 8) u12 12) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1385 91),Z5745,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z7142,Z2406,Z2406⟩,Z3210⟩,⟨⟨(R Z643 u5 5),(R (R Z4852 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1552,Z6366,Z1552,Z1552⟩,⟨Z2585,Z7540,Z2585,Z2585⟩,Z3390⟩,⟨⟨(R u16 Z781 16),(R Z5021 u12 12),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6739,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2788,Z7784,Z2788,Z2788⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5379 u36 36),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u37 Z2284 37),Z7001,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z300,(R (R Z4761 u8 8) u72 72),Z300,Z300⟩,⟨(R u91 Z1422 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z7312,Z2438,Z2438⟩,Z3265⟩,⟨⟨(R u10 Z676 10),(R (R Z4876 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1597 91),(R (R Z6539 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R (R Z7695 u34 34) u98 98),Z2632,Z2632⟩,Z3473⟩,⟨⟨Z883,(R Z5088 u22 22),Z883,Z883⟩,⟨(R u37 Z1959 37),(R (R Z6829 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2833 120),Z7807,(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5452 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2322 101),Z7029,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4794 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1498 u85 85),(R (R Z6063 u34 34) u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7366,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,(R u120 Z3298 120)⟩,⟨⟨Z705,(R Z4904 u12 12),Z705,Z705⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6563 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2679 120),(R (R Z7738 u34 34) u98 98),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3545⟩,⟨⟨Z935,Z5145,Z935,Z935⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6853,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u120 Z2899 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4288,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,(R Z5546 u36 36),Z1329,Z1329⟩,⟨Z2367,Z7119,Z2367,Z2367⟩,Z3181⟩,⟨⟨(R u91 Z550 91),(R (R Z4817 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1534,Z6138,Z1534,Z1534⟩,⟨Z2541,Z7513,Z2541,Z2541⟩,Z3352⟩,⟨⟨(R u16 Z733 16),(R Z4943 u12 12),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1850,Z6658,Z1850,Z1850⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7761 u34 34) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3596⟩,⟨⟨(R u24 Z996 24),Z5278,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z2118 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2941 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5353 u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R Z2220 u108 108),(R (R Z6982 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z247,(R (R (R Z4743 u8 8) u12 12) u72 72),Z247,Z247⟩,⟨(R u91 Z1390 91),(R Z5754 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z7147,Z2415,Z2415⟩,Z3234⟩,⟨⟨Z648,(R (R Z4858 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1564 27),Z6394,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2591 u98 98),Z7554,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3417⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z5027 u12 12),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u101 Z1893 101),(R (R Z6769 u34 34) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2793 120),Z7789,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1155 24),Z5402,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z2291 37),Z7006,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4770 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),Z6006,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7351,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3271⟩,⟨⟨Z680,(R (R Z4883 u8 8) u72 72),Z680,Z680⟩,⟨(R u24 (R u16 Z1620 16) 24),(R (R Z6547 u34 34) u98 98),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2644,Z7700,Z2644,Z2644⟩,Z3491⟩,⟨⟨(R Z906 u22 22),Z5106,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1969 37),Z6837,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2839 120),Z7812,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4042 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5510,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2339,Z7057,Z2339,Z2339⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z478 10),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1504,Z6082,Z1504,Z1504⟩,⟨Z2469,Z7371,Z2469,Z2469⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4911 u12 12) u36 36),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,⟨(R u120 Z2686 120),(R (R Z7743 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3550⟩,⟨⟨(R u91 Z964 91),(R Z5155 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u120 Z2054 120),Z6858,(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u120 (R Z2909 u88 88) 120),Z3814⟩⟩,⟨⟨⟨Z141,Z4444,Z141,Z141⟩,⟨(R Z1356 u74 74),Z5578,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2377,(R (R Z7128 u34 34) u98 98),Z2377,Z2377⟩,Z3196⟩,⟨⟨(R u91 Z558 91),(R (R Z4825 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1539,Z6162,Z1539,Z1539⟩,⟨Z2554,(R (R Z7525 u34 34) u98 98),Z2554,Z2554⟩,Z3359⟩,⟨⟨Z764,(R (R Z4957 u12 12) u22 22),Z764,Z764⟩,⟨(R (R Z1865 u98 98) u108 108),Z6688,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7765 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3603⟩,⟨⟨Z1005,(R Z5320 u22 22),Z1005,Z1005⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6896,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2945 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5366,Z1139,Z1139⟩,⟨(R u44 Z2229 44),(R (R Z6992 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z4750 u8 8) u12 12) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1394,(R Z5776 u36 36),Z1394,Z1394⟩,⟨(R Z2429 u103 103),Z7158,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3251⟩,⟨⟨Z668,(R (R (R Z4862 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨(R u91 Z1580 91),Z6518,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z7560,Z2606,Z2606⟩,Z3445⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z5039 u12 12),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u101 Z1903 101),Z6775,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,Z7793,Z2804,Z2804⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5416,Z1193,Z1193⟩,⟨(R u101 Z2304 101),Z7011,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4785 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1430 91),Z6018,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),(R (R Z7357 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3283⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R (R Z4888 u8 8) u72 72),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1645,(R (R Z6554 u34 34) u98 98),Z1645,Z1645⟩,⟨Z2649,Z7704,Z2649,Z2649⟩,Z3508⟩,⟨⟨Z920,Z5119,Z920,Z920⟩,⟨(R u37 Z1973 37),(R (R Z6843 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2886 120),Z7833,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4088 u12 12),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5529,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,Z7063,Z2348,Z2348⟩,Z3158⟩,⟨⟨(R (R u10 Z483 10) u12 12),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨Z1516,Z6098,Z1516,Z1516⟩,⟨(R (R Z2484 u80 80) u108 108),Z7375,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4918 u12 12),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1788 u36 36),Z6590,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2692 120),(R (R Z7747 u34 34) u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3568⟩,⟨⟨(R u91 Z973 91),Z5176,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2093 121),Z6873,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2931 121),Z3820⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4560 u36 36),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u27 Z1377 27),Z5607,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2381,(R (R Z7133 u34 34) u98 98),Z2381,Z2381⟩,Z3202⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4830 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1543,Z6258,Z1543,Z1543⟩,⟨(R Z2564 u34 34),(R (R Z7529 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3376⟩,⟨⟨Z770,(R (R Z4965 u12 12) u22 22),Z770,Z770⟩,⟨(R Z1869 u108 108),Z6702,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2753,Z7770,Z2753,Z2753⟩,Z3644⟩,⟨⟨Z1019,Z5328,Z1019,Z1019⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6923,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2949 57),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5373 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),(R (R Z6997 u34 34) u98 98),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z295 u72 72),(R (R Z4756 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u27 Z1399 27),Z5966,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2434 u103 103),Z7165,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3260⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u91 Z1590 91),(R (R Z6535 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R (R Z7691 u34 34) u98 98),Z2623,Z2623⟩,Z3469⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5081,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1935 101),Z6800,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2827 u56 56),Z7803,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4020 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5431 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),Z7024,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1477,Z6038,Z1477,Z1477⟩,⟨(R u16 Z2450 16),(R (R Z7361 u34 34) u98 98),(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u10 Z688 10),(R (R Z4897 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6558 u34 34) u98 98),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7733 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3517⟩,⟨⟨Z931,Z5139,Z931,Z931⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6847 u34 34) u98 98),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2891 120),Z7839,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5539,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2355 u38 38),Z7087,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3174⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1527,(R (R Z6131 u34 34) u98 98),Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z7388,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3326⟩,⟨⟨(R u16 Z728 16),(R Z4928 u12 12),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1813 u103 103),Z6612,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2706 37),(R (R Z7757 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3575⟩,⟨⟨(R u91 Z982 91),Z5184,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),Z6880,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2935 121),Z3824⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4735 u8 8) u12 12) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1381 91),Z5718,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z7137,Z2401,Z2401⟩,Z3206⟩,⟨⟨Z634,(R (R Z4847 u8 8) u72 72),Z634,Z634⟩,⟨Z1548,Z6286,Z1548,Z1548⟩,⟨Z2571,Z7534,Z2571,Z2571⟩,Z3384⟩,⟨⟨(R Z774 u80 80),(R Z5005 u12 12),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1880 37),(R (R Z6721 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7774,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3651⟩,⟨⟨(R Z1036 u88 88),Z5335,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2171 44),Z6930,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u57 Z2953 57),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30419 ok30419)
