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
private def s36041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 963877535526600768) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 69826438324271) (lf 8191075021639542636556) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9740205152083657170950) (lf 3408255) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458745999) (lf 1135033563021803622) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480269) (lf 936847138179645452) (lf 15906480269) (lf 15906480269)) (node (lf 16980549845) (lf 7674728318260832927758) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309060) (lf 1116999920173121560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023615) (lf 138550143057966) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 1112511166905303108) (lf 14430052505) (lf 14430052505)) (node (lf 141304358756543) (lf 1071986463619268628) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 86441664369572614550765582) (lf 900827139401121836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472877) (lf 954857689472204844) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 1062927586511929352) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260687) (lf 7305793462074738245692) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 1333096278779019272) (lf 963880284506996808) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8412670170696942895236) (lf 7896044232040197341236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960177) (lf 8191237151226128269324) (lf 16040960177) (lf 16040960177))) (node (node (lf 147337511018500) (lf 11677491246) (lf 147337511018500) (lf 147337511018500)) (node (lf 1369129474381414440) (lf 136349643374616) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184724396580942) (lf 891811142040076302) (lf 184724396580942) (lf 184724396580942)) (node (lf 13872528070710259515448) (lf 9445669792535699652622) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 117660831678550) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 126456722931776) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 1153030368271532102) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889590881) (lf 107762877497376) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53330676293663) (lf 954858787842981934) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 864793393506025530) (lf 8523358271) (lf 8523358271)) (node (lf 1603345245797105732) (lf 7305703361494888349704) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3277083) (lf 8191291225207982391364) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966160048162) (lf 1026937272601968724) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 40136939708425) (lf 9298194943326812946490) (lf 40136939708425) (lf 40136939708425)) (node (lf 111830139851395718072385586) (lf 122055186694156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95668115988618) (lf 15033983072) (lf 95668115988618) (lf 95668115988618)) (node (lf 1532083) (lf 16644276344) (lf 1532083) (lf 1532083)) (node (lf 5704933445) (lf 1071955127537877012) (lf 5704933445) (lf 5704933445)) (node (lf 17114816747) (lf 7674638249566820237332) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715631349909) (lf 954870333990141982) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001528627387) (lf 138553498501216) (lf 138001528627387) (lf 138001528627387)) (node (lf 12913288357932668993614) (lf 1933491) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 17249050849) (lf 1062971568588308512) (lf 17249050849) (lf 17249050849))) (node (node (lf 1008894837821505688) (lf 900818890849321012) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 1135023664799907924) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 9445624753240890982408) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260715) (lf 9445669823322025230406) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 1144031966183538774) (lf 15906218125) (lf 15906218125)) (node (lf 181426532761666) (lf 891811141637423112) (lf 181426532761666) (lf 181426532761666)) (node (lf 2007157) (lf 7231844330904412749838) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645284720644) (lf 783709907374686232) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 466967) (lf 139649252048936) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 129754183655472) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719037) (lf 108861583835156) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638221) (lf 864783496760524840) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810925) (lf 963857192145567774) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 11611218053) (lf 900827140340645946) (lf 11611218053) (lf 11611218053)) (node (lf 106115691323553) (lf 9150449844055423057960) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846282987) (lf 7231763265011608305676) (lf 16846282987) (lf 16846282987)) (node (lf 3195197) (lf 1071986467645800528) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 1026927930309902400) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 13503584176538181550126) (lf 7231916387398939181068) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176731410574) (lf 1135043458626453624) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449747535) (lf 12013633548) (lf 7449747535) (lf 7449747535)) (node (lf 16443416757) (lf 8781532962685419290638) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 1144021517937393688) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 109963242962996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239449) (lf 1153029268759904324) (lf 15101239449) (lf 15101239449)) (node (lf 9445881521099734106334) (lf 7305703374689027883040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326799) (lf 1116987274916986924) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 1135001674567352364) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564843680) (lf 8191020976244990836744) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227925) (lf 1062958376327626812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 1035937874786959432) (lf 97318121824393) (lf 97318121824393)) (node (lf 98530627489893313900199942) (lf 9371783757939645825076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248919761) (lf 9445615748240659480588) (lf 17248919761) (lf 17248919761))) (node (node (lf 918820095354028164) (lf 12483387450) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953460911) (lf 11275567144) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 1071955127135223822) (lf 15101206729) (lf 15101206729)) (node (lf 16712114361) (lf 15838855182) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330320810210796666888) (lf 126454307315814) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526441) (lf 123158724870216) (lf 12953526441) (lf 12953526441)) (node (lf 137453853434066) (lf 13959618640) (lf 137453853434066) (lf 137453853434066)) (node (lf 141304359002361) (lf 7674737335355692335136) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1297089473536073752) (lf 1008913530592428078) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4228243487) (lf 1026922980091658298) (lf 4228243487) (lf 4228243487)) (node (lf 15369789637) (lf 1062946278209880072) (lf 15369789637) (lf 15369789637)) (node (lf 3178785) (lf 9445669822222513602628) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 4094042157) (lf 1135023663659057236) (lf 4094042157) (lf 4094042157)) (node (lf 13490512069) (lf 9298194946625347829824) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 15838838796) (lf 2007251) (lf 2007251))) (node (node (lf 172051) (lf 15436636262) (lf 172051) (lf 172051)) (node (lf 11363716799950966136882) (lf 95668115193886) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 1112497970349654048) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 8781442893991406600212) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393365) (lf 1026927928028200990) (lf 12416393365) (lf 12416393365)) (node (lf 137451571470514) (lf 138553901154406) (lf 137451571470514) (lf 137451571470514)) (node (lf 123710025195679) (lf 15973376110) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018049) (lf 140748226822176) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008911880453062808) (lf 1008905281906409524) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 1117015863360159840) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108012517094375590) (lf 9445669789237164769288) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211569) (lf 15839313990) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 3288719375) (lf 1117015862219309152) (lf 3288719375) (lf 3288719375)) (node (lf 1679499) (lf 16577003528) (lf 1679499) (lf 1679499)) (node (lf 8121131061) (lf 8781370833098833657870) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525670547) (lf 864774700667502616) (lf 117108525670547) (lf 117108525670547)) (node (lf 974871) (lf 105564659515436) (lf 974871) (lf 974871)) (node (lf 122609976631495) (lf 1071955129416925232) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606975676) (lf 8191291198819703324692) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103364831715476) (lf 1008898684836642856) (lf 103364831715476) (lf 103364831715476)) (node (lf 106115557187765) (lf 1144001177240715294) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 7674476113383164837896) (lf 70925010329681) (lf 70925010329681)) (node (lf 3211529) (lf 8781541988576371720240) (lf 3211529) (lf 3211529))) (node (node (lf 15369314437) (lf 1008908580441292858) (lf 15369314437) (lf 15369314437)) (node (lf 141300197728441) (lf 9372080988917983051816) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484325) (lf 8781289767206029213708) (lf 16980484325) (lf 16980484325)) (node (lf 3375425) (lf 130856782774366) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 1116999922857476160) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 9298276000423524368428) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 96766418878476) (lf 17114718439) (lf 17114718439))) (node (node (lf 900812293645844612) (lf 10604339230) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189365801) (lf 1144052856904466556) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302181903) (lf 1071955127001006092) (lf 5302181903) (lf 5302181903)) (node (lf 974951) (lf 108861181181966) (lf 974951) (lf 974951))) (node (node (lf 14429659287) (lf 95667981738030) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 109963645616186) (lf 3825639449) (lf 3825639449)) (node (lf 16711950537) (lf 1112511167039520838) (lf 16711950537) (lf 16711950537)) (node (lf 9408965512754617893054) (lf 1062946279820492832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771900802154638) (lf 810743599766863918) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9298023808194401697948) (lf 1035923582276649006) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 6936696422425988169736) (lf 7181492323) (lf 7181492323)) (node (lf 3408153) (lf 15839232060) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 1135017066589290568) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007083520135) (lf 7896071256936496496698) (lf 127007083520135) (lf 127007083520135)) (node (lf 140753462198480) (lf 1062958373106401292) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1171471) (lf 13422911560) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 12483526714) (lf 12953460905) (lf 12953460905)) (node (lf 14430150867) (lf 891811142442729492) (lf 14430150867) (lf 14430150867)) (node (lf 8523849851) (lf 1153051256509431822) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428900450345582600) (lf 139648446849150) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622825) (lf 138551887888456) (lf 16711622825) (lf 16711622825)) (node (lf 23354900576) (lf 1071971072536854608) (lf 23354900576) (lf 23354900576)) (node (lf 17249067257) (lf 8781541979780278698016) (lf 17249067257) (lf 17249067257))) (node (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1008911880117026880) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 8191237149027105013768) (lf 16443547845) (lf 16443547845)) (node (lf 3375401) (lf 15839297604) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1220741) (lf 3211631) (lf 1220741) (lf 1220741)) (node (lf 12685025453) (lf 1008923973604081750) (lf 12685025453) (lf 12685025453)) (node (lf 13490512009) (lf 9298276029010826690656) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 1153051256375214092) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 139648580960286) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 16577200160) (lf 16443416725) (lf 16443416725)) (node (lf 8658067573) (lf 7674728321559367811092) (lf 8658067573) (lf 8658067573))) (node (node (lf 12416393353) (lf 1144001176099864606) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026797) (lf 9297933715856727310360) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612375) (lf 17180917879) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 103365904662576) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1035926879670681652) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 1135032460892930148) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449960547) (lf 9445732839631948070920) (lf 7449960547) (lf 7449960547)) (node (lf 3473717) (lf 1153051260267528262) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 3154436111) (lf 1144037459983581280) (lf 3154436111) (lf 3154436111)) (node (lf 1794187) (lf 1153019920025387016) (lf 1794187) (lf 1794187)) (node (lf 7852564565) (lf 7674638246268285353998) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190661) (lf 954846693215076376) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515687) (lf 136350985551916) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 12616958003) (lf 15101255893) (lf 15101255893)) (node (lf 2089087) (lf 9445669795834234535956) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1035935127954047016) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 1008898685977493544) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 8781280757807751200776) (lf 6510223393) (lf 6510223393)) (node (lf 3195149) (lf 8781587024572645507120) (lf 3195149) (lf 3195149))) (node (node (lf 810742502202294404) (lf 1135009370007896122) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 141300197695649) (lf 6862999537914772619308) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980484269) (lf 7674512144379207122956) (lf 16980484269) (lf 16980484269)) (node (lf 3547567) (lf 17181802624) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1144021520621748288) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 7084387489496965791790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203773452463) (lf 7305757406889440149516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155211) (lf 13087604776) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681343016) (lf 98966247473176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712209) (lf 720654009127665678) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 8191291195521168441358) (lf 2023655) (lf 2023655))) (node (node (lf 14429708439) (lf 109961632899144) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 139650460008506) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 129755661099078) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023841345) (lf 103364830920736) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552427150) (lf 864786795295408174) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 837768497206870068) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 87970057289736) (lf 15772475619) (lf 15772475619)) (node (lf 3522841) (lf 108864805060676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 3959808035) (lf 963886877818667092) (lf 3959808035) (lf 3959808035)) (node (lf 8486466154191170060422) (lf 9371810782835944980538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140753327751344) (lf 114358605185036) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1216014783430770703) (lf 14362435670) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 483379) (lf 14362574934) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 129752304607252) (lf 14430134419) (lf 14430134419)) (node (lf 17114833147) (lf 87970862596116) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929289) (lf 864777999202385950) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228358203) (lf 139652339056726) (lf 4228358203) (lf 4228358203)) (node (lf 69825498701911) (lf 14899142750) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358772929) (lf 1062963872006799392) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863938201) (lf 1144021519413788718) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 1135017067730141256) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 7674737322161552801800) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506473) (lf 8191291226307494019142) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 1117010368419266646) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399305) (lf 806222407751811080) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 81373390077966) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 711652313336627224) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443220149) (lf 109962437656616) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856248672278) (lf 1112497971423395888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224768237) (lf 8781532965983954173972) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18925174802) (lf 878297596123529256) (lf 18925174802) (lf 18925174802)) (node (lf 68723570860077) (lf 9150593950447406153752) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008928926708973726) (lf 140754066178176) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3318163) (lf 8191237171017337569328) (lf 3318163) (lf 3318163))) (node (node (lf 15369314467) (lf 1144013270727770164) (lf 15369314467) (lf 15369314467)) (node (lf 96718788228421268019740704) (lf 1144052854287220860) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1007723) (lf 1071986462813962248) (lf 1007723) (lf 1007723)) (node (lf 3408183) (lf 9445732879214366670928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 1135032463510175844) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 846775145632071692) (lf 15906513101) (lf 15906513101)) (node (lf 16712114405) (lf 8781442890692871716878) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466535) (lf 105564793733166) (lf 1466535) (lf 1466535)) (node (lf 15101255881) (lf 891820490371940420) (lf 15101255881) (lf 15101255881)) (node (lf 115457138711704186634616894) (lf 9445732846229017837588) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022421519) (lf 1144006673658003496) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138605) (lf 810742501396086828) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321425) (lf 6936615357632695353352) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 130853695766576) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682631024772) (lf 900827140743299136) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 9445602264933595545760) (lf 9297996777246626889772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9298226494919463764140) (lf 9445399575458545303564) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1008911878976176192) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 9371810775139363586092) (lf 565315) (lf 565315)) (node (lf 69826438291503) (lf 87970325725196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9740205152083657170948) (lf 3441023) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 1144040758518464614) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027648652) (lf 999897532962947084) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980549813) (lf 8191237152325639897102) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910035) (lf 1134990678310223896) (lf 1677910035) (lf 1677910035)) (node (lf 1368215) (lf 139649654702126) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 13154803780) (lf 16711868569) (lf 16711868569)) (node (lf 140204578824415) (lf 1153051256912085012) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357582479) (lf 963877534184423468) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 1008900885000749100) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821457) (lf 6493920521460625080328) (lf 17248821457) (lf 17248821457)) (node (lf 3293455) (lf 107764756545596) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 1008916277022687304) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670172895966150788) (lf 8264979113515059462196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248936145) (lf 107761535320076) (lf 17248936145) (lf 17248936145))) (node (node (lf 17985536013) (lf 13087653934) (lf 17985536013) (lf 17985536013)) (node (lf 11879702701) (lf 138548666662936) (lf 11879702701) (lf 11879702701)) (node (lf 184724396580936) (lf 1112497969141694478) (lf 184724396580936) (lf 184724396580936)) (node (lf 13872528070710259515448) (lf 122055320911886) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619768329) (lf 123155772432480) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622761) (lf 136352327729216) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 1153030364848906310) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889590849) (lf 1062957274936934432) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53330676293657) (lf 954870335063883822) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 900822190525055034) (lf 4228341807) (lf 4228341807)) (node (lf 195720855199842) (lf 7674638242969750470664) (lf 195720855199842) (lf 195720855199842)) (node (lf 3293467) (lf 114362363281476) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965370924) (lf 1026937276360065108) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 1062971567246131212) (lf 2023669) (lf 2023669))) (node (node (lf 783713206178758790) (lf 15301959780) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466531) (lf 16912711804) (lf 1466531) (lf 1466531)) (node (lf 7852433477) (lf 1153057304226037780) (lf 7852433477) (lf 7852433477)) (node (lf 17114816731) (lf 8191147083631627206676) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805780629) (lf 963857191004717086) (lf 10805780629) (lf 10805780629)) (node (lf 104466222637234) (lf 139653010145376) (lf 104466222637234) (lf 104466222637234)) (node (lf 12913153249393488019486) (lf 1933431) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17249050817) (lf 9445732852826087604256) (lf 17249050817) (lf 17249050817))) (node (node (lf 8265006124671624773784) (lf 900827139937992756) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9371810785588751483038) (lf 1008923974744932438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143297191) (lf 8191291192222633558024) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309867) (lf 122059079008326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 1026943873429831776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679555) (lf 1112497968739041288) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 7305631307199385174030) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321931657363) (lf 878297595049787416) (lf 86321931657363) (lf 86321931657363)) (node (lf 417815) (lf 95669054717996) (lf 417815) (lf 417815)) (node (lf 14967038151) (lf 129754386006064) (lf 14967038151) (lf 14967038151)) (node (lf 141304224653501) (lf 1062958373643272212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 878307491728326696) (lf 103914386137229) (lf 103914386137229)) (node (lf 11658630518499585720364) (lf 1008893188419354654) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510338129) (lf 6936606350433440595976) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567))) (node (node (lf 15369347241) (lf 954865384912748602) (lf 15369347241) (lf 15369347241)) (node (lf 141300197744801) (lf 9371810772940340330536) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726117) (lf 7305550241306580729868) (lf 15906726117) (lf 15906726117)) (node (lf 3277117) (lf 1153051260938616912) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 1035933476740448320) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 9150593961442522431532) (lf 1630403) (lf 1630403)) (node (lf 16040943847) (lf 7305703363693911605260) (lf 16040943847) (lf 16040943847))) (node (node (lf 110512261243017) (lf 13087473688) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 1144050654123114616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 9396215820) (lf 5436465167) (lf 5436465167)) (node (lf 9298276040562678857908) (lf 9445615749340171108366) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893331) (lf 86871888715806) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 1153057307447263300) (lf 16711852233) (lf 16711852233)) (node (lf 9445881521099734106302) (lf 7674638256163890004000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365609119) (lf 1135014320024813612) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905906333) (lf 1144008873822109740) (lf 139100905906333) (lf 139100905906333)) (node (lf 1859683) (lf 81372987424776) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 8781541995173441486908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3342685) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 1035937878545055816) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 8486367063997741006900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248919729) (lf 7674737324360576057356) (lf 17248919729) (lf 17248919729))) (node (node (lf 918828891447050372) (lf 13087752250) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766697) (lf 11544002604) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 806241100255068180) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249018041) (lf 130851414065166) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598996) (lf 136349911965816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 125357748158536) (lf 12953526425) (lf 12953526425)) (node (lf 8389402709) (lf 16577593424) (lf 8389402709) (lf 8389402709)) (node (lf 17249067261) (lf 8191246169420499304480) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357631641) (lf 1026927929101942830) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 1116994972639232058) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079493) (lf 103363220307976) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211553) (lf 122058944790596) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 1135023667417153620) (lf 3288702989) (lf 3288702989)) (node (lf 110514274869385) (lf 9298276011418640646208) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007219) (lf 130851279847436) (lf 2007219) (lf 2007219))) (node (node (lf 188435) (lf 16644137080) (lf 188435) (lf 188435)) (node (lf 93091568025198314593337364) (lf 102265185058846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 10737836064) (lf 14295916693) (lf 14295916693)) (node (lf 9372081034554964132026) (lf 7305757411287486660628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 101715631349897) (lf 1035914785042776094) (lf 101715631349897) (lf 101715631349897)) (node (lf 137451705688242) (lf 138555109113976) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862871) (lf 16577839214) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956119745) (lf 1071986464424575008) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1335331) (lf 1008913530995081268) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 1135030261869674592) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720617126) (lf 122054918258696) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309873) (lf 130855172161606) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 7449485359) (lf 1117015865977405536) (lf 7449485359) (lf 7449485359)) (node (lf 1794243) (lf 129754385678344) (lf 1794243) (lf 1794243)) (node (lf 8389566565) (lf 9445453619753585475598) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123072213014) (lf 109962706092076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976631447) (lf 1071953476324278320) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606910140) (lf 114359142055956) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103364831715468) (lf 1008913530189774888) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115557187757) (lf 774711505353801768) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332689952801) (lf 8190984947447971807240) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 8191291214212866113584) (lf 3227913) (lf 3227913))) (node (node (lf 12148121733) (lf 1026927929907249210) (lf 12148121733) (lf 12148121733)) (node (lf 106115557105825) (lf 7379481350381815316524) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676941) (lf 9445372553860781031436) (lf 15906676941) (lf 15906676941)) (node (lf 3408193) (lf 140752387571806) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 9518817198302440767492) (lf 3260753) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 1135012668542779456) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 9372062976718496792620) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 1062946278478315532) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793297612932) (lf 10603749406) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622125) (lf 10470227992) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 1153019920293822476) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 1062958373240619022) (lf 974935) (lf 974935))) (node (node (lf 10671546515) (lf 98966516621364) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 123157785346106) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 13289021510) (lf 15101141145) (lf 15101141145)) (node (lf 2105473) (lf 8781442900588476366880) (lf 2105473) (lf 2105473))) (node (node (lf 999887088878010510) (lf 878300895061114926) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 9298023808194401632412) (lf 1116988375569465390) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 106993846205060452603936802) (lf 7231844327605877866504) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3424537) (lf 140750105870396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099802173576) (lf 1135017070347386952) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575462789314) (lf 8265006138411358617658) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140753462198448) (lf 8781541968785162420236) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1215997190170861574) (lf 13423370312) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 864788446912544936) (lf 12886179904) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698586323) (lf 9932529684) (lf 14698586323) (lf 14698586323)) (node (lf 8389615723) (lf 9445804900524521013262) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520954929301) (lf 756691608145297438) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 139651399532616) (lf 16711622809) (lf 16711622809)) (node (lf 23354900564) (lf 1112519963803762768) (lf 23354900564) (lf 23354900564)) (node (lf 141304358969537) (lf 9445624766435030515744) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 123705863954585) (lf 1135002772938129454) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 1116998271174115392) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 107761266884616) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408169) (lf 130855037943876) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 11879686285) (lf 1008923977362178134) (lf 11879686285) (lf 11879686285)) (node (lf 14027399365) (lf 9372063005305799114848) (lf 14027399365) (lf 14027399365)) (node (lf 2056419) (lf 5903624714399380570126) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 17046790270) (lf 14161207443) (lf 14161207443)) (node (lf 12416622741) (lf 94569274638376) (lf 12416622741) (lf 12416622741)) (node (lf 1098995421161226388) (lf 135805525032992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658067517) (lf 8191237155624174780436) (lf 8658067517) (lf 8658067517))) (node (node (lf 6789122479188201341064) (lf 1144021518340046878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 6862999526919656341528) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 17181892736) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 1062952877964099632) (lf 3195139) (lf 3195139))) (node (node (lf 1859747) (lf 1116999922052169780) (lf 1859747) (lf 1859747)) (node (lf 96716463925156082222497824) (lf 1144039660147687524) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255299691) (lf 15838806024) (lf 8255299691) (lf 8255299691)) (node (lf 3506485) (lf 122059750096976) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 4228243471) (lf 1144037463741677664) (lf 4228243471) (lf 4228243471)) (node (lf 1925259) (lf 806222408020246540) (lf 1925259) (lf 1925259)) (node (lf 7852564533) (lf 8191147080333092323342) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136316053) (lf 954870333587488792) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 138550008840236) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 12617932860) (lf 14430150857) (lf 14430150857)) (node (lf 70927023726687) (lf 122055723565076) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2214846487) (lf 1116999921246863400) (lf 2214846487) (lf 2214846487)) (node (lf 103916399599773) (lf 1134999475544096808) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838113) (lf 9445363544462503018504) (lf 8657838113) (lf 8657838113)) (node (lf 3244301) (lf 122057602613296) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631073954) (lf 1144016569262653498) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197630113) (lf 7084360466799689891884) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906480301) (lf 81373255860236) (lf 15906480301) (lf 15906480301)) (node (lf 3178821) (lf 140753461313646) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 954873081494143048) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 9298023799943902789678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144045712696983726) (lf 103363488743436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171595) (lf 11543863340) (lf 1171595) (lf 1171595)) (node (lf 1369121227842879528) (lf 102264782405656) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513262256791076936) (lf 806241099852414990) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023639) (lf 114358739402766) (lf 2023639) (lf 2023639))) (node (node (lf 14429642887) (lf 116558702665812) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 109964048269376) (lf 3825541145) (lf 3825541145)) (node (lf 1008923978503880856) (lf 129755660607558) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023808609) (lf 1062952876890357792) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1318945) (lf 878307492130979886) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 864790094971142196) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 1062937482116726792) (lf 15504007331) (lf 15504007331)) (node (lf 3162395) (lf 1062958376864497732) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 7181033507) (lf 963886881576763476) (lf 7181033507) (lf 7181033507)) (node (lf 1035945575395639430) (lf 9298059835337991585850) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958547) (lf 1062963870664622092) (lf 958547) (lf 958547))) (node (node (lf 9961593105864873598982) (lf 14362894422) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 417827) (lf 15033663584) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 129754385776660) (lf 14698569875) (lf 14698569875)) (node (lf 16980599019) (lf 1062937482922033172) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780631) (lf 900806796221415454) (lf 10805780631) (lf 10805780631)) (node (lf 499771) (lf 125359358771296) (lf 499771) (lf 499771)) (node (lf 53332690001951) (lf 16577708126) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249050873) (lf 8781587015776552484896) (lf 17249050873) (lf 17249050873))) (node (node (lf 123708011454621) (lf 837768496066019380) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 1008922875233304660) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219142) (lf 108860778528776) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522857) (lf 114362497499206) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 1135024763170685014) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 806225706286743560) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859763) (lf 1062930885449515022) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 756688309610414104) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 123156577386536) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419007622332438) (lf 936845484885434416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224768189) (lf 9445615752638705991700) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 155035032076306) (lf 810740301231980584) (lf 155035032076306) (lf 155035032076306)) (node (lf 35738221977645) (lf 9371954879332323426328) (lf 35738221977645) (lf 35738221977645)) (node (lf 1144037465621479582) (lf 5239505895649074839560) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326211) (lf 107763951239216) (lf 3326211) (lf 3326211))) (node (node (lf 12148121763) (lf 1144021519816441908) (lf 12148121763) (lf 12148121763)) (node (lf 106115691421873) (lf 9297933719155262193694) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040960235) (lf 1153051256106778632) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 15839395920) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 1144039662764933220) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 1112496869495832588) (lf 14027432077) (lf 14027432077)) (node (lf 16712114389) (lf 7305757407988951777294) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957885309074) (lf 1026904287253135384) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466519) (lf 109962840309806) (lf 1466519) (lf 1466519)) (node (lf 16711950551) (lf 1112497972765573188) (lf 16711950551) (lf 16711950551)) (node (lf 115457101795695841518534718) (lf 15838904340) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52229017165839) (lf 878297596391964716) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 837764099160358956) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821471) (lf 7231763262812585050120) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 140749300564016) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682631073924) (lf 954868683447631936) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 9445602264933595480224) (lf 7379562415175108132908) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 1008913531800387648) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 9150485875051465343020) (lf 581699) (lf 581699)) (node (lf 13503516619794991923246) (lf 1062937482385162252) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410598) (lf 1144040762276560998) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465223) (lf 999876091076919308) (lf 5436465223) (lf 5436465223)) (node (lf 16443547861) (lf 107761669537806) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 102266661453876) (lf 2023591) (lf 2023591)) (node (lf 15101239497) (lf 16577495108) (lf 15101239497) (lf 15101239497)) (node (lf 140204578824383) (lf 6936768493214165762080) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606352326807) (lf 1008900883859898412) (lf 122606352326807) (lf 122606352326807)) (node (lf 103915996946589) (lf 1026915283510263852) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101206689) (lf 7231790284410349322248) (lf 15101206689) (lf 15101206689)) (node (lf 3326223) (lf 8781532987974186729532) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1008916280780783688) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 8486340042399976734772) (lf 1630279) (lf 1630279)) (node (lf 17248936113) (lf 1062957273594757132) (lf 17248936113) (lf 17248936113))) (node (node (lf 147337511018500) (lf 12080734260) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783081) (lf 139648178307096) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432137) (lf 12013649934) (lf 14027432137) (lf 14027432137)) (node (lf 1693419988264583224) (lf 1062971567380348942) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18143619751945) (lf 123158389817440) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 138551351017536) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 1153057307581481030) (lf 14967070931) (lf 14967070931)) (node (lf 70926889394241) (lf 8781532972581023940640) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1297089471455674392) (lf 963865987097739310) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4228341791) (lf 954865386053599290) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 8191147077034557440008) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326235) (lf 1062963874422718532) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966965354530) (lf 1035944471856726100) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 44535120437257) (lf 9298167925027583557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 8781650055176219508748) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 17046929534) (lf 1466515) (lf 1466515)) (node (lf 5704818709) (lf 792721498770374688) (lf 5704818709) (lf 5704818709)) (node (lf 17114816699) (lf 96766955749396) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715094446217) (lf 1008893187278503966) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004373065261234) (lf 136354743648356) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913288357932668928030) (lf 2023660) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 141304224555201) (lf 15839002656) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1008911880453079196) (lf 954862086377865268) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 1144031963566293078) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 114358336749576) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326251) (lf 1062971571138445382) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877965025420) (lf 1035951068926492768) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 1112503466297262088) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 87970459942926) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 810731505138958360) (lf 99516071190675) (lf 99516071190675)) (node (lf 516119) (lf 98967589650476) (lf 516119) (lf 516119)) (node (lf 14967038103) (lf 129754184212528) (lf 14967038103) (lf 14967038103)) (node (lf 139104664527037) (lf 8781541973183208931348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 846764701413179532) (lf 900827139132686376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11658900736126696767532) (lf 1026907586928869406) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8657838175) (lf 7231754255613330292744) (lf 8657838175) (lf 8657838175)) (node (lf 3383707) (lf 108863462883376) (lf 3383707) (lf 3383707))) (node (node (lf 12148088965) (lf 954870335869190202) (lf 12148088965) (lf 12148088965)) (node (lf 106115557171377) (lf 9298167911833444024360) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980484331) (lf 78074720927756) (lf 16980484331) (lf 16980484331)) (node (lf 3309885) (lf 9445804936808404729936) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1035935129564659776) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 7674638245168773726220) (lf 17114718443) (lf 17114718443))) (node (node (lf 756688309476966532) (lf 1278091) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 1144050657881211000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6375989319) (lf 16577036300) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 7674737325460087685134) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 94568470110252) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 138550545711156) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 936857586157355078) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099733975230) (lf 8191147090228696973344) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606218043535) (lf 1144008872681259052) (lf 122606218043535) (lf 122606218043535)) (node (lf 7084401006900703232156) (lf 837765198671986734) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 1062930885046861832) (lf 6913040483) (lf 6913040483)) (node (lf 3326229) (lf 114361826410556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 11879653513) (lf 1117002668079775816) (lf 11879653513) (lf 11879653513)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906513073) (lf 8191246158425383026700) (lf 15906513073) (lf 15906513073))) (node (node (lf 918828892453707914) (lf 12886040640) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686313) (lf 11678220334) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1112485874916261908) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 140747018862606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428896601853558792) (lf 136352529350776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 126457259802696) (lf 16711688377) (lf 16711688377)) (node (lf 191323345518676) (lf 129756331696208) (lf 191323345518676) (lf 191323345518676)) (node (lf 141304359002337) (lf 108862389141536) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 106113677910173) (lf 1035923581135798318) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 1135009371148746810) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 8781496930589865377800) (lf 16443613413) (lf 16443613413)) (node (lf 3277089) (lf 8781650085962545086532) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3457383) (lf 1155205) (lf 1155205)) (node (lf 4094009357) (lf 1144030862913814612) (lf 4094009357) (lf 4094009357)) (node (lf 14027399367) (lf 9372062987713613070400) (lf 14027399367) (lf 14027399367)) (node (lf 2056439) (lf 140746884644876) (lf 2056439) (lf 2056439))) (node (node (lf 679955) (lf 16644595832) (lf 679955) (lf 679955)) (node (lf 11363716797751741530132) (lf 117658348077086) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443416773) (lf 12013797408) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 103364025614356) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 1116999920575774750) (lf 10805780617) (lf 10805780617)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 17180917811) (lf 123710025162911) (lf 123710025162911)) (node (lf 17248821441) (lf 1153051257717391392) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 1026919680415924276) (lf 319523) (lf 319523)) (node (lf 70922862567457) (lf 1144037461124431968) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870067985174806694) (lf 1062971566977695752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 140750776959046) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 61027123601455) (lf 1135030260728823904) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925315) (lf 135805524836360) (lf 1925315) (lf 1925315)) (node (lf 8389566549) (lf 7231916388498450808846) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339658901) (lf 900803497686532120) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515699) (lf 123156845821996) (lf 1515699) (lf 1515699)) (node (lf 118211661586583) (lf 882808893070671932) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703804) (lf 1062963871201493012) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364630315148) (lf 1026927928699289640) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115557187741) (lf 783718704608559144) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329633) (lf 76974940848136) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326217) (lf 114361021104176) (lf 3326217) (lf 3326217))) (node (node (lf 15369412781) (lf 1035930178205564986) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728417) (lf 7822203208151649861676) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906676909) (lf 6493920523659648335884) (lf 15906676909) (lf 15906676909)) (node (lf 3440961) (lf 1071986468585324638) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1135014321366990912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910847266882) (lf 9372080991117006307372) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17114718383) (lf 8781442889593360089100) (lf 17114718383) (lf 17114718383))) (node (node (lf 900812294652502150) (lf 13087522846) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622121) (lf 94568200896536) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 1153057303689166860) (lf 6375989263) (lf 6375989263)) (node (lf 2040055) (lf 8781541969884674048014) (lf 2040055) (lf 2040055))) (node (node (lf 14429642899) (lf 102265051504698) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 136351925076026) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 16577511494) (lf 16711950489) (lf 16711950489)) (node (lf 70927023841401) (lf 7231970441589584003104) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581619609750) (lf 837765197531136046) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9298010295745849426076) (lf 1135002774078980142) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 7674566185375712411656) (lf 15504023779) (lf 15504023779)) (node (lf 3473689) (lf 1071986466303623228) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 3959808045) (lf 1144024265844047944) (lf 3959808045) (lf 3959808045)) (node (lf 963880284776317062) (lf 8486367067296275890234) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130857723101360) (lf 9445624755439914237964) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1216014782356905990) (lf 14228217940) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466419) (lf 13423050824) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 12013699092) (lf 14295916691) (lf 14295916691)) (node (lf 8389615675) (lf 6493974571253223391252) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 810734803673841694) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 123159530176596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 191323345518676) (lf 1153057308252569680) (lf 191323345518676) (lf 191323345518676)) (node (lf 17249067233) (lf 8191291205416773091360) (lf 17249067233) (lf 17249067233))) (node (node (lf 123708011454623) (lf 1135014320159031342) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 1135012669683630144) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1062957273326321672) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 140750642741316) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 1026938375871692886) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 9372081019704308629600) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056403) (lf 6493920524759159963662) (lf 2056403) (lf 2056403))) (node (node (lf 945853788350218387) (lf 17047249022) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16443187381) (lf 102265856147496) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 1071944679626792992) (lf 1761367) (lf 1761367)) (node (lf 8389566525) (lf 107762072190996) (lf 8389566525) (lf 8389566525))) (node (node (lf 18924945426) (lf 878296496611885096) (lf 18924945426) (lf 18924945426)) (node (lf 33539064504365) (lf 9297996766251510611992) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 130857722863726) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227907) (lf 7305793455477668479024) (lf 3227907) (lf 3227907))) (node (node (lf 11611218083) (lf 1135006071473012788) (lf 11611218083) (lf 11611218083)) (node (lf 96718788228421268288241712) (lf 1135043456009207928) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 909419) (lf 130851011411976) (lf 909419) (lf 909419)) (node (lf 3522869) (lf 1062971571809534032) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449468943) (lf 1035953271707844708) (lf 7449468943) (lf 7449468943)) (node (lf 1053962173263921290) (lf 806225706555179020) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 7852433461) (lf 96766553096206) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 963853892469833752) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023609) (lf 139649520484396) (lf 2023609) (lf 2023609)) (node (lf 16711868629) (lf 12617441340) (lf 16711868629) (lf 16711868629)) (node (lf 69827243663455) (lf 1062971567783002132) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 2214846479) (lf 1134999474403246120) (lf 2214846479) (lf 2214846479)) (node (lf 139100906021037) (lf 1144006674798854184) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010214945) (lf 5460875831733246869512) (lf 70925010214945) (lf 70925010214945)) (node (lf 3260685) (lf 1062971569662050352) (lf 3260685) (lf 3260685))) (node (node (lf 1026915284316078212) (lf 1144021520219095098) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 7121298999747529801888) (lf 9297969755648862617644) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127590605) (lf 1062930885315297292) (lf 139104127590605) (lf 139104127590605)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 954873085252239432) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7822338331541218279556) (lf 7084387492795500675124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248936173) (lf 7305793435686459179020) (lf 17248936173) (lf 17248936173))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 105563317338136) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791076936) (lf 846775145766289422) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 1062963870798839822) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 116561320050772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 123158187999296) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227672) (lf 135805525344326) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023808577) (lf 7674728328156437577760) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 35736342749209) (lf 900815592314437678) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 1116991674104348724) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 8781370829800298774536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195163) (lf 8781541999571487998020) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 7181131811) (lf 1008922874092453972) (lf 7181131811) (lf 7181131811)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 1007715) (lf 8781587004781436207116) (lf 1007715) (lf 1007715))) (node (node (lf 86871016292486) (lf 15033524320) (lf 86871016292486) (lf 86871016292486)) (node (lf 417811) (lf 15302099044) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 129752305164308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 8781370836397368541204) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 900827138461597726) (lf 10268893321) (lf 10268893321)) (node (lf 516155) (lf 126458870415456) (lf 516155) (lf 516155)) (node (lf 69825498701855) (lf 1153057309192093790) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224751841) (lf 9445669802431304302624) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 123708011454617) (lf 864790093830291508) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 1026937273742819412) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012121219110) (lf 1062958372837965832) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162411) (lf 1062963874556936262) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543626759) (lf 3473779) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 1135024766928781398) (lf 12684992653) (lf 12684992653)) (node (lf 876623) (lf 1112470480947937288) (lf 876623) (lf 876623)) (node (lf 1728691) (lf 8781316789903305113614) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 878294296514854936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443154581) (lf 136350717116456) (lf 16443154581) (lf 16443154581)) (node (lf 12618104422856248573974) (lf 936845487502917680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180221) (lf 7674737328758622568468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521223348365) (lf 878300894658461736) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 774706007795662878) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621446814) (lf 5460866824533992112136) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3416479) (lf 1062957276010676272) (lf 3416479) (lf 3416479))) (node (node (lf 15369412771) (lf 864793392365174842) (lf 15369412771) (lf 15369412771)) (node (lf 106115691421857) (lf 8264925063722461151272) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726115) (lf 9445804897225986129928) (lf 15906726115) (lf 15906726115)) (node (lf 3522871) (lf 130855843250256) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 1117019164512288870) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 891811141905858572) (lf 15906480325) (lf 15906480325)) (node (lf 16712114357) (lf 103363622961166) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230218758660702340) (lf 1026927927625547800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564839) (lf 123156980039726) (lf 1564839) (lf 1564839)) (node (lf 15101255833) (lf 936856486645727300) (lf 15101255833) (lf 15101255833)) (node (lf 141304358985951) (lf 130851816718356) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080563215) (lf 864785695783780396) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472885) (lf 864785696924631084) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321377) (lf 8190993954647226564616) (lf 15101321377) (lf 15101321377)) (node (lf 3211535) (lf 1071986465498316848) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 8265006130714777223212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438324327) (lf 7231844329804901122060) (lf 69826438324327) (lf 69826438324327)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 1026926277485690944) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 9371846803936382615596) (lf 811075) (lf 811075)) (node (lf 13503584176538449985582) (lf 9445453618654073847820) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 110511187370119) (lf 10201686040) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071953480082833550) (lf 1135043454868357240) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376005711) (lf 9395658764) (lf 6376005711) (lf 6376005711)) (node (lf 16443547829) (lf 1062957273728974862) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 1143997877564981272) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 105565196386356) (lf 2023575) (lf 2023575)) (node (lf 16711950549) (lf 129755526881348) (lf 16711950549) (lf 16711950549)) (node (lf 140203773386943) (lf 7231916398394055458848) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282383) (lf 1035935128222482476) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 1116987276057837612) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821409) (lf 7674512142180183867400) (lf 17248821409) (lf 17248821409)) (node (lf 3178773) (lf 108864268189756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3195229) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 1026930679290298440) (lf 11342766217) (lf 11342766217)) (node (lf 56630687899719) (lf 9297996781644673400884) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040730801) (lf 8781532961585907662860) (lf 16040730801) (lf 16040730801))) (node (node (lf 774704907278172292) (lf 13087703092) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702697) (lf 10604478494) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 16577052686) (lf 15101206733) (lf 15101206733)) (node (lf 1693423836756623416) (lf 9445732842930482954254) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 31338296188937) (lf 125354795688036) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622837) (lf 139650862661696) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 13960110160) (lf 16846151899) (lf 16846151899)) (node (lf 70926620958785) (lf 9445615759235775758368) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1297089473536073758) (lf 1008901983371526190) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8523341883) (lf 1008908581582143546) (lf 8523341883) (lf 8523341883)) (node (lf 15906676963) (lf 96766150443016) (lf 15906676963) (lf 15906676963)) (node (lf 3359007) (lf 8781587035567761784900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122437) (lf 3359079) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 1035944475614822484) (lf 1417261) (lf 1417261)) (node (lf 12101424440460528091144) (lf 9371954901322555981888) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2007267) (lf 9445732841830971326476) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 15436177510) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 1112485875721568288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16846250171) (lf 1062946279015186452) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 1008913529518686238) (lf 10268876937) (lf 10268876937)) (node (lf 1126004373065261234) (lf 138553766936676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 15972810803) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249018081) (lf 130852622024736) (lf 17249018081) (lf 17249018081))) (node (node (lf 1008911880453079192) (lf 963869285632622644) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356162593) (lf 1026943870812586080) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1062963870396186632) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178801) (lf 8781650087062056714310) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1035951072684589152) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 12013600776) (lf 1925325) (lf 1925325)) (node (lf 8121131093) (lf 1062937482519379982) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339626131) (lf 837753102903230488) (lf 99516339626131) (lf 99516339626131)) (node (lf 319511) (lf 102266124582956) (lf 319511) (lf 319511)) (node (lf 14430036119) (lf 135805525164080) (lf 14430036119) (lf 14430036119)) (node (lf 1153060609606975724) (lf 9445624759837960749076) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87971467526284) (lf 954870334661230632) (lf 87971467526284) (lf 87971467526284)) (node (lf 11658900736126696718380) (lf 1134993977985957918) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6510338081) (lf 7305541231908302716936) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 1062958375522320432) (lf 3178761) (lf 3178761))) (node (node (lf 15369412777) (lf 963872584167505978) (lf 15369412777) (lf 15369412777)) (node (lf 106115557171361) (lf 9298275998224501112872) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726061) (lf 1062927586780364812) (lf 15906726061) (lf 15906726061)) (node (lf 3350935) (lf 15839510622) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 1116998270033264704) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 9371954890327439704108) (lf 1859779) (lf 1859779)) (node (lf 16040943791) (lf 8191147079233580695564) (lf 16040943791) (lf 16040943791))) (node (node (lf 900803497552822404) (lf 1597596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 1144052853146370172) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 129754385711116) (lf 7449731143) (lf 7449731143)) (node (lf 1040503) (lf 8191246159524894654478) (lf 1040503) (lf 1040503))) (node (node (lf 10268893319) (lf 107213927710764) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 105565599039546) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 1112503470458011718) (lf 16711852185) (lf 16711852185)) (node (lf 9445881518900173848766) (lf 96767761055776) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122608365592719) (lf 1144021519279570988) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 1008901984512376878) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181475939) (lf 8781316786604770230280) (lf 7181475939) (lf 7181475939)) (node (lf 3375385) (lf 122058407919676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 1117002671837872200) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 9371810779537410097204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248690353) (lf 108861046964236) (lf 17248690353) (lf 17248690353))) (node (node (lf 7527046286980775231620) (lf 13087801408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 12080873524) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 882803943187972116) (lf 5839167571) (lf 5839167571)) (node (lf 2056315) (lf 1071986463216615438) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 138548935221372) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416524441) (lf 136352864600136) (lf 12416524441) (lf 12416524441)) (node (lf 23354671188) (lf 135805525426256) (lf 23354671188) (lf 23354671188)) (node (lf 141304359002305) (lf 1062958374448578592) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123705863954589) (lf 1035935128356700206) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 1144016570403504186) (lf 12953575611) (lf 12953575611)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933)) (node (lf 3326241) (lf 9445732872617296904260) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3506535) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 1144030866671910996) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614601) (lf 9372081002112122585152) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023635) (lf 1071986463082397708) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 16912572540) (lf 10134659219) (lf 10134659219)) (node (lf 12685090997) (lf 123155906297886) (lf 12685090997) (lf 12685090997)) (node (lf 14295802005) (lf 10738393120) (lf 14295802005) (lf 14295802005)) (node (lf 8658067579) (lf 7305793440084505690132) (lf 8658067579) (lf 8658067579))) (node (node (lf 12416458905) (lf 1134993976845107230) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026805) (lf 139654889193596) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 17181335680) (lf 140202833862815) (lf 140202833862815)) (node (lf 9482770506747171569856) (lf 7231970450385677025328) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 811043) (lf 1026927929504596020) (lf 811043) (lf 811043)) (node (lf 35737953509409) (lf 1117018062383415396) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925227) (lf 8781650052977196253192) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 1071986466974711878) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 1135030264486920288) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 1071955126732570632) (lf 1925339) (lf 1925339)) (node (lf 8389566517) (lf 7305703364793423233038) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525703317) (lf 900827138058944536) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 126455380754476) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 891816092325429308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256956) (lf 8781587009179482718228) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 846764701413179532) (lf 1035920282600914984) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103916399665309) (lf 837761900137103400) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838161) (lf 1062926487000285192) (lf 8657838161) (lf 8657838161)) (node (lf 3178765) (lf 1062963873080541232) (lf 3178765) (lf 3178765))) (node (node (lf 15369412741) (lf 1116994971498381370) (lf 15369412741) (lf 15369412741)) (node (lf 106115288670369) (lf 8412499018511429255212) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980484301) (lf 7305577262904345001996) (lf 16980484301) (lf 16980484301)) (node (lf 3522881) (lf 15973843054) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1144019867797536832) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 7084360467899201519662) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407411994799) (lf 7231970430594467725324) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 900812294652502148) (lf 11275427880) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416605737) (lf 95667712540696) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731087) (lf 806225706689396750) (lf 7449731087) (lf 7449731087)) (node (lf 2089207) (lf 9445624756539425865742) (lf 2089207) (lf 2089207))) (node (node (lf 10671546503) (lf 105563586388032) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 138550948364346) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 129755660206131) (lf 16711753881) (lf 16711753881)) (node (lf 70927023841377) (lf 7305757417884556427296) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581619609742) (lf 878304193596047406) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9298023808193998979228) (lf 1144009973333737518) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235)) (node (lf 3490073) (lf 7674737355146901635140) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 7181131821) (lf 1144024269602144328) (lf 7181131821) (lf 7181131821)) (node (lf 1035937878814244998) (lf 9298023806540972556346) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140753461969072) (lf 8191291194421656813580) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1216014783430647814) (lf 14228676692) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 434227) (lf 14228357204) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 9933086740) (lf 14698602707) (lf 14698602707)) (node (lf 8523833403) (lf 7674566191972782178324) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893333) (lf 837756401438113822) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 14899634270) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 114359947362336) (lf 17249067201) (lf 17249067201))) (node (node (lf 106113677893785) (lf 1144009972192886830) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 1144019868938387520) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 8781532959386884407304) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457321) (lf 1071986466840494148) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1035945571368353878) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 806221308240166920) (lf 13490495625) (lf 13490495625)) (node (lf 2056371) (lf 7231790287708884205582) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 107212853936152) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 105564391079976) (lf 12685058197) (lf 12685058197)) (node (lf 52232641470535) (lf 1153057305031344160) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020102025499227619388) (lf 1062957274131628052) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18925174814) (lf 783718703467708456) (lf 18925174814) (lf 18925174814)) (node (lf 68723570860085) (lf 8486511163792654336024) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621479638) (lf 135805659873390) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3252619) (lf 7674728336952530599984) (lf 3252619) (lf 3252619))) (node (node (lf 12148088995) (lf 1135014320561684532) (lf 12148088995) (lf 12148088995)) (node (lf 96718788228421268288241696) (lf 1144050655263965304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876643) (lf 140746616209416) (lf 876643) (lf 876643)) (node (lf 3359031) (lf 8781650092559614853200) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 1117018065000661092) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 1112477078286237708) (lf 14027432133) (lf 14027432133)) (node (lf 16980582645) (lf 1062946278612533262) (lf 16980582645) (lf 16980582645))) (node (node (lf 6641530511650192507012) (lf 1008889888743620632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 102266258800686) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 129754990010428) (lf 14430150809) (lf 14430150809)) (node (lf 115457138711704186634747966) (lf 8781650059574266019860) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6375612447) (lf 1135014319756378152) (lf 6375612447) (lf 6375612447)) (node (lf 139100906021021) (lf 783720903631814700) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 5903597689503081414664) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293453) (lf 15839133744) (lf 3293453) (lf 3293453))) (node (node (lf 1026919682362589316) (lf 900825487919087680) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 9445602264933595545776) (lf 7084387488397454164012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127590573) (lf 8781316788803793485836) (lf 139104127590573) (lf 139104127590573)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 1333096279248805926) (lf 963880280748900424) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8412634141899923931268) (lf 7379535397975390371892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960209) (lf 7674728317161321299980) (lf 16040960209) (lf 16040960209))) (node (node (lf 17985282052) (lf 11678081070) (lf 17985282052) (lf 17985282052)) (node (lf 1369129474381430824) (lf 109961363914776) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 184723389923400) (lf 882803942785318926) (lf 184723389923400) (lf 184723389923400)) (node (lf 1693423836756623476) (lf 8781587005880947834894) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1253401) (lf 117658214293590) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 125357211287616) (lf 8120639513) (lf 8120639513)) (node (lf 1117010369560772760) (lf 1071965574978715718) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023611969) (lf 8191237162221244547104) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53328528793625) (lf 900827139535339566) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 1135006072613863476) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 7231916385199915925512) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 9445624786226239815748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 1342104577880981538) (lf 1008922877850550356) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 44535120453701) (lf 9298167921729048674362) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 9445669791436188024844) (lf 811091) (lf 811091))) (node (node (lf 95667109314694) (lf 15033172035) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482931) (lf 15436316774) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 135805524934676) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 7231916391796985692180) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954912905) (lf 954849991749959710) (lf 88520954912905) (lf 88520954912905)) (node (lf 1007675) (lf 136354475212896) (lf 1007675) (lf 1007675)) (node (lf 69825364418591) (lf 1933363) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751809) (lf 122056528871456) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 864779649745649816) (lf 878307492533633076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 1117009266290393172) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195179) (lf 8781587036667273412678) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (node (lf 15906349229) (lf 1144031962425442390) (lf 15906349229) (lf 15906349229)) (node (lf 876611) (lf 882803942382665736) (lf 876611) (lf 876611)) (node (lf 9224480056518695862450) (lf 6493974567954688507918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645083369476) (lf 878296495538143256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759956) (lf 138549740404776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038163) (lf 12013928496) (lf 14967038163) (lf 14967038163)) (node (lf 141304224719085) (lf 8191246162823429537812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638229) (lf 837761898996252712) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311917) (lf 837756402578964510) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144036915530088606) (lf 5903588682303826657288) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3449251) (lf 8781532981377116962864) (lf 3449251) (lf 3449251))) (node (node (lf 12148121769) (lf 900822189384204346) (lf 12148121769) (lf 12148121769)) (node (lf 141300197744829) (lf 8265006128515753967656) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846266603) (lf 6493893502061884063756) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 140751448047696) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 1135033559263707238) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 1112497969007476748) (lf 13758931085) (lf 13758931085)) (node (lf 16980549861) (lf 7305793436785970806798) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957683957892) (lf 1035911486507892760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564823) (lf 136351119769646) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 1112503470323793988) (lf 16711868617) (lf 16711868617)) (node (lf 141304358887647) (lf 140747421515796) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375596047) (lf 878307491996762156) (lf 6375596047) (lf 6375596047)) (node (lf 106115557073053) (lf 900814493943660588) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025113761) (lf 78074452492296) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 1153051258791133232) (lf 3244303) (lf 3244303))) (node (node (lf 3154452519) (lf 963875882702389312) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 9150449846254446313516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076833839) (lf 7674566187574735667212) (lf 61030076833839) (lf 61030076833839)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p36041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab43c982e705ca0c9c199832d06160bbc44b801f002e024c17484f5138e27fc47a8a51143e295c392871f034601e41a78a5b14be1ae43858615134a0a541e982230f6b1fb443487b485d31a5435683270666009c00b80fd05d2272451e88f70fd2288a174c6950d5a0ccc28d8327065a0bcc177809b214e0ba44de88e50e3e04144ec908112690ba600b80270d2a1ab4193833301fa0cb417489fb11d227dc3f4c0d921450ba600b80270d2a1ab4193833301fa0ba417382e505e60bbc04d871f0fd20414858893f210229323f4c71f06660c2c17782ed0d2a42b448386b906961c2c38688e70bf6185426f855511c2197c46c834f052a162c0d083d30b7a1fa4859c87f108d42c608280d92162428c51a50b18d721c342aa90a31275429e04d907b020a29242958a13129e1c7c0cc8555151d2926524872513f542964ea872513794216014867d002e35d633c81f6929700a400f870b0e1a185430884e521091e4e34a889705de0c2c19683331aea252c28584f50a0e287c4ff88f514ae294403c839b069e1c9438f81a314b6297c09786b90f261c2c3af86150fda428685089a49297225c6ba8333065a0c2c17782ed0d2a252c4788a3913f613fc27d8a1b147a01e4392871f03462924526812f0d721e4c1a5870b0ebe278c30a87ed07360d3c4d090a1852a0f4a6bac32706660cb418582ef05da1a5447289bd138e13fc27d89c1139201e4392871f034627544ec812f0d721e3c1a5870b0eca26ec30a86110fae0ae41cd899113a207fc34882ea9297009c00b8327066603f44a58691215a036465b494b865a0bc417788970136252c6ba89ff14ae42840ff90b3134935d644b90a7215a03640138017064e0ccc07e832d003e13fc04990a5002e007c19984ff012613ec44b894b214e42b406c8675004e0c9c07e830b05e60bc41778695013600ac85886530b92171c82d81991aea18448554d75944635d44a250ab8e4a1c7c3e986bf151d252e8538027002e0c9c19980fd05e60bbc04d90ab0332252a858c2ef05da0d2c27d8897214e42b406c867506160bc404d90b10fa627a485081ff134e42ce309828c8fa70adc38f81a313e604ac1a7879705961d843e950b185de0bb400b83270d521a54014870d09be197c857c59503ed42b6199832d05de1a5447488ff11ea13ec854c8f720f61c7c48386b90c221c2a853c027002e0c9c19980fd065a0bbc1768201214e42848548a5785de0bb44f3834b0d8a1afc52f871914b5252e00f801711fe295c4a580d909fe024c5148d7580f235d2855c027002e0c9c19980fd003e42ac47f8a5701b213fc04990a3145142ae0138017064e0ccc07e832d05de0bb410090a7214242ac854c4fb2152239c83d86bf069542a606c90a8a1570bcc17782ed08e2026c4f3834b0d8a155c2af857d032142a619982ef05da007c00b84ff09f6024c8518a2313be1c7c1a586c51469429e199832d003e005c4ff88e909fe036404990a593ee428e03c8d8aa14319d415b830b07360d3c17587d70eca1f34164509f82560bac813878ea13b084430985caa13719dc3565099876a1ae4848870ca12f26dc4c6823513e542561c1816aa127195c184509188e2026c0158029003e005c2ac810b03620642847c099004e005c1bd80fd02cd42360bf8d769aeb026c6ba817f1b11422e28a88caa11305340495087823a0c22842c2150611420e3b08796a10315540cc50098582402283fc2c10d2e1b1432f507d86b60d7c4ea507b91ee240c39288e8a0f301e44435077828e024a804c6c520112a1e3928a86a0eb211c43f878ea0e7211c43f87b0a0e321fc40d42898d721c2a143c28705fa0a22837c1d1042941b63fc878b90a61e2a377c6ef0c8a1baa835c2c10d7e0d22834c2c106852f8e34086ec97c3409c3f443ff8d32083c2cd85c687f70ffc17783fa97bf2f8c5ef871b17c1419e5fe871d181d419639c83b50e19418e1978232a0c30134808505f82ba417604c804b0151416e2718434a0b302641308481009a02aa3fbc8610fed415e194823320ab0bf41fb44dd8d261372801c04f2005414e2058436a0a30264027847f01552a2e5458a690e3e283a827c329065e071a826c2530155412e10585ca82170434085855908e200ca824c09b017d411e10885950b8d411614d90438ee221cc3e45041813602f405f8091011e04641de832f2015153623d8099081601bc21a8033095602a405f80bd02260ef42a681af0329404604c90108f7b21c43de475781421dcc3ab87f7083140fe298903d8eea40ee42988288f8712cc32f47598eb21f0a81cc5db08e940de09f80f6a06b149432f47bf90e61efa819c26f016d40c62ea826b048140be26c902d8c822074815c87910b51ff643887fca0530bac3e6902790fe1f5a812c22d0121408e09281a4a0431ef4438876ea03f017c05b472d87821ae4396501d88ba090280dc76f203321c43bd501782720c2280ac8710f35404e3ce88730ef9404623d80aaa01f119c255500d895e1362396c6970a9e1cb438640eb81c603ac019500b8d32082c184500987760d2a803c3bb0d8a0d1a802c1d903d200ca801c47f083d40061cf81a107b1173610885cc9fff082c2e34ffd89de04442914ffb8b1a168a7fcc30d056e0d6c1644ff7861a0d3c1ea4ff58b1a16f20f0c1d503c200ca34fc68d0d3d) (ReplayFast.packedGroup 6 0x1d9443186a4931b0ed43758321055e0fda472c107020a250a375c099055e099401480170bda07da2c5c8bd0b160b8c38d86eb11ca42d44f8898d0702429a4d9c5f10ddd23961718721119e1bac35c82e30d3a00a400b89b30a3a1a0447286e9070207c24d9c6eb0d72162c17189b3076a1a5c15f8321129526ce014801713661bbc2f881f0936742641c0890c8dd70b8c393871b0b1641e44be8a170be21ae4375838b122d162e17189b3215e162c4b4ca170e4e29c22c5c2e3136641e435c858b12d2280c50389c90d061ba41c48922a16f1fb4505c86910cd281e1ad90848b170b8c83c872712c2162c4de9085069a0d5483589dc8b170c7435c86970d1a11c415f86830dce17a450386650d4a21943ae883f0b46162c2c6865f1416184438587090782137c2ac49b385c642ec4ba90b7069a27548608369136543064f88a710e2a29b24f8c7210e362a3a4d9c8bd0e4227c485f8235136542fe04d82a9215942f6014801f0c22185410a50bb85c642dc1238029002e0df40f850b7917a1c8446782470052005c85b50b9848e00a400b8a8f216f1bbc2f481f4934f08d44d350b58e360abc4c6509987060e2c84c50b1a10621b2857c71b0e3a280a856c615050d274616089d0a157088c35290a98f6e215c43550a7813242844c650a5857e0c8416f50a18be2099284cc97d0e4e26124bac9690e4225d24ead08513921c844ea5085863a1a3415b866921031a94164907b8f26219283cd07914da1c8c50150798e421c9c5094d75821a0f040c84197876606420c9c19305fe065a5f0c69721312a0e0d28a7f8ee2299643987aa94bf19fc2f485b30ca61b9a483c3c1120d296e34186e894af1d8c3f74a3d8b2a16ca4e8c3af0685241e04d811921012396014801711c90b8e17188ca91cb0df437785e90be207d2173c08d08b50b8e44b802b003e005c34a82e309aa0b9c3e989070a16143c33d8507086a270447280930d5a272403c82f1065a278c4de89d10e3e172c30889d8920f1f4c17382e30d2a225c48389c9147a19e4356832d137a429438f89d90bd2292635c86e6947b1f4c4e489c509aa00ac0138471097a1a542398029139a28f428b88e5020e292435682ed05de0cb44de90a50e3e276435c865f0e1618442ce4a498d261a543228677214a275438b89d9076a1c2c38685fb0c2214dc4e8900d04023fd440fc81f109b215c4264a3d8fa627244e286950a360ccc35686770a562752483c7d3138a1354234802b003e005c28a8511012610d420e88e5138201e44f189d1120e23dc4e649078d2a19e452882f10d5923de2098db28fa71a5433e83270d590b9e34a8029002e0b1c1738d750d590c3e43c879085cf225c18782c705c61a4c26a869508e2026c013801705de0bcc19686a906660b9c288850b01fa1f4c4fd8a0311d2036408388f7142e241c35c870d0a6e156480681911036066c3b2878f0255241e4fd8a030a56284a47bc4d508e21bc429c85571de51f4e26a802b004e11c425e8017058e03f417982ef05da1a4c47b81070fa628f4257867501b2241c3298a4913d21afc83f8a6d0e3229c2524c675061e0adc349809b069e0b2c72c87cd0eca206c806853702fe06644a24907861e0adc1a5865f13d2162c1a782cb0f9a0cfc42cc76510b219023e9c10705e20bbc176830f0d2613540d1871f120e29241a587d3149a18444d247d38346041c349867501b204ac3e9878f0e1a1d9429b881b2019292608386930ca629242e484af01b2109409584db145341c43c749078e3e00ac0138471097a0c3c4838653149219d406c8a2920fe42aa524ca490d722932514c72503460c3c15b867501b204ac3e9878f0d721d9453f89f10fae080451449078056009c23884bd08e600a432f859d0e4a28c446748f78056009c23884bd08e600a483d88f721521c7c48386b9148b197c2ce8a318bd21b9a514c39b05d5277e3c98790934b0bc4177870b0ca6171a173c333065a0bc417782ed058e0b8c34984d50d2a225c0158029003e005c049843505ce141c4d2810713be01e44f18a291462282a514c079003e00ac21a82f1145229145288a650e3e2a0a528c5950b9129161638029002e07da518d0af0b9128a617882ef05da0c3c15b8a2914ca068c392812f14fe1e3c35c876506961c2c3eb89ed0c2a0e6c4d681ff05d528a630885ca93c7109c6dd49df861e0adc4fb8a230e4a1c7c0d18a31146a1ae41a5870b13be184430a839b069e28a44ce8201052a0bac5f083d2934b135400f802b086a23a483d88f711da1c7c48386b90e16184447f842720f236ea173c2e309aa007c00b833301260cb444b82c70d2a009c07e851b05ce221a4d0c7eb0f2721e43e742e985e60bbc04d81910afa0662173c02b09aa007c21a82ef061e0adc349810705ce286c4fd807905d21e4c097878f0eca1f5c17583a107360e7c52689e3127e153c3f4c6c50e191e4e17982ef0136066c0ce8191127d0ba610081ff148a42744d042e781b2428c45842e58eca1f5c17542e38d2a225c013801f002e42143568333064e0b8c28384fb0a2203f451c89c711ea287c04987e885c71a5484286ad0f260b94171832706660cb418582ef112e0b9c28584ff1472271c4ff88f514a219d406c8a570e4a1c7c0d1834f14b6297c16586b90f9e1c2c3ae86150fd64282173c695210a)) (q (ReplayFast.packedGroup 6 0x199433386e70bd22902433c68d10ce2932470c293113d1fae7b68f65087e3d6a3b0c6970c22412a174c181124e0b8c239802b003e1a04284850509e210d4174819b0b0a1fac23480170056107c46588b11172221c461868d063e041c33286a510c621b43b2876110361e5c097812b01ae134c25684db088611047d146318d7224bc47242e985c61a040c082e90b122384493863092af0c8c11946319196234c38e88c711590ba617184f10a0a1a040c0809b0af218c42f882e9051a402444d9087113d0ba60c082e309e2249c238855f05d2255c158875f915a1d7c46549579196234c38e8957115918c60158473003e10d4373864d0ca61ae4318497d92fa1c744c446318c7218c4153861b131b082c2e447eb8bd21b9c31c86310c9a1ae4153898d0c350f4e3f583d2932b009c00b814301f126461d8896e931b082c528498581b23b524bcc109095e136a495c0990afa18ec49549758d2e152c38682ff09dd24ae0b3892a92df081c152828292d3007c00b8961829a023a47bc69521350b8e17181810052005c47b82b107020df44b089690c65258617188f706fa0e04014801712c225a62f481f892c30b8c47b837d07020604158832908e600a400b863912c208cc0fc8207041619fc524861a8fab0adc33487d492c311a44afc459095523ee271855891ef23dc47d495b8cfe28c247dc8fb0301255e1d983fc9287081c14148fb924e232a3eac68d06264202146c3bf0c2a081c14642e385c61f4c0c088fb05c6060415f83230d06077c16f906b08e223c415883fb07ee050c17f830107660ec42ad87d501ea250c4a5c6550dd11f5684b894b12561c6c3ea494b93de1c6c4f449438562148c28e84ef08a2415a493c6950662426a47fc2fd05de08ca47dc8f5119623de47d88bc91eb0ca41da82b107ed0ad615a863891e323dc54542e385c61bba356c69506621ab2474c6950d591f564d3898485c700a400b82b58bd217c40fc418185c6060447d88fe83030b8c47f871b11ea23c436687d5030223a415a837d07f642e485a42b58e3625e449382b513b124ce3468667201a1a94483d0bd103523a6195869717c20ed435c89070e160ff4474892f8c421b9a493d06b0e360cac1fd83f9076a0ec44f990b5046a26da491c21f05d6409c3d848f591ea23fe3ea88bc91eb0b8c47a88fb8e4e22b247bd0af12d123d60c081b7111923c63ea82e311e2248c390892e91e30b8c3ea9079030225d404c81b702d60d341bd89d491d31a5c23886450c961c344a585588fab06041718099111a06e40b381b90a12035c07687d50cce19a44e242cb856e026416547d591d2229415b868d01321a94432875d05971f3c165834d02d51d8e3b187d491d30c74189895a91cf0adc16548e58d2e1ae438448e18d2e1ae4384861f0dcd236e526871d13f5236643c88648b1721e440c41818302162c46947a7a16204b22c5c2e30b161c54467458b8b161e9c463c88d0fdb06ec3f648678cce1a92423c2bf06fa0c8434182de8fdb026484a47d78d3229423d3c8ad03020b8c3afc71d11a518ee04c8027002e03e407e838902d50e8e04c81670e3a24c20c0c2e30b1606044c642b5869a42120c0c6b90d2e00a400b8181033615f4832870d0e120bdc1cc83bf0bf6184415a875f07461a0c31d475f8d1a236c47488e111e223fc18e81ff052a199c352886310ce1d943af88470fda3fd41e988fb069a17a4377463b8cfe07da1d1c2b508e611c4234802b0052009c00f80170dce17a4211859d0cbe12f427c80931162225c45a88c300f223da15ac02b003e005c28284f1012610d445888b9112e221c463807913c5060635c81810cc2199433486e90dce17a44e68389124d060615a8a710d721a5c34e868d07460e641dd83bf126e1c2429b854b0c76236c4b0895f12ae24cc18f88e5057206744e487a70fae060413882ea8c771ae434b869d074624dc384854b077e0eec1cc82b514e21a3418e863b0d4a218c3b287d711ce236447088f503fe042417548e78d721a5c384854b14e22394473493785fe1ae434b801f0e0e18442c484a90c3e414c37386490d0213bc28f48e7863a0efc1cc868d0d4a218c3b287d705d607fc44f463b81360adc15c89dd11ce265449b89bb052a06743418cc519321b9c13a862119a90e8e15a8a710d721a5c3468a070e161c342fd86110c2a14dc2a5863b063e23944a183a3056e0ae44c889dd132a24dc3418295033a1b9c3108cc4928702644b0895f12ae24cc4b782b90736067410182eb0fae1d943c7812b01ae18fe0b3888c856b29c435c90bb112e1a5c832854b217e0ed450385370e16184431d88e5063e17ec1d182b5056e285c190899087471a3431f89ad13da07fc1d189f08c7f1a3410086a510c61d943eb881b108e0bac2de863f09b2279c1d2894293231a344c889bb03fe0e8c15c89f0a17b21fc43150bb8cc2199433486e90dce0df42f489cc8c771a3446d88d911c2239c47a831d03fe0e8c15c810905d61f5c3ed87650ec2218c41086a50c7613624c6c98d217542ae18e868d215542ee1719099919e1c8c45647b790ae1eda4c6c98d1136426485f889ea14f0ff41788282a1330ed45039087846a22a2538c09b0a9e064a50bc697004e007c385870d129642f42a79086940f0b04362834a931b2634501c37f111927c617587d71393) (q (ReplayFast.packedGroup 6 0xebc44f88a90c7f08d448f43a387460cb449788ce85c700ac04d8e5f05c605fc7868739074740241da802b0052005c04d88a906763c14446837f06f6226c11a889f12de07c2171c02b0136397c4488193117218fc39c86ff113e09d4789402b8056233c44682e303360e0c1fd83a305c6066c39787390d4d0e8e01588cf07460b8c0cd8745117222421d1c88d12220b8c01583a303361ce446783830e5e0fea1d1c2e300561fb446742e38056066c238809b12560e8c0c9873d0aae1bec5098a6d05c62a3c38f89291ef51bee1d1819b013611c40c9892b0e7a155c08c819107720e6417e869b0c7e14dc23982b51ef6138c45687650bf6186c39d8a511186234c45488cb0cca1a3c35b86fb06321a8c43ed0bd10f91d960cd83a30c7e227c04d891a856b1c4c15a473d8336026c1d181930056233c2bd82b51ef518fe04d8764874724ac015819b0e7a3dec499863f0746284a31fcf7b005611c449a89110abe13f431f493583360e8c4a749338e7a3dec49584710ab624444a289390e3e254239ec92b08e21cf42ad86a68e7b22b431f87130056066c04c8891111a233c1cf816702d60ddc39e80d701de03b41a688a9119622d445283190cce3fdc4d088e685c70b8c509492b8056066c04d892b0e561cd45098a6d03420b8c6ba894e92573dec01582b5119d24a6281874e923739d413a8f789233148428d8731122719ec356473988e2026c2ad855709ca065a1eac3b50e6e0ff2015c3d50336026c45e802b111a1ce4443819f112224641d983f503220dfc1b68303113622a41418235113d1ce6353802b07aa22f439c84f70a5622d239cc47121220ed42ab46a78336026c0c9891280570f5404d819b117a1b3423888ad0e4a00ac35381a31ef61d3c0c988870a06155a1eac3d5115a24a448887391236066c238892b07fa0ed42af893307f62234278908e9267246c238892912221ce40cd892b07fa0ed4498c4fd0abd24be465871511a524ae39c8f7b06520602494c91b112121fe04d83b1214d1ce61ea88ad0e961ce4389891b0336026444888d3119605dc34783ad0d62198c37c887d10fe21d4494816b111924a61a686d6923f280c44d491b8336026c0c9857b03360f5445c88ac9233026c48bc2f305de064245cc09b11710f560cd89171ef61c641ea8a7111a50f561ea8890922f0f540cd809b112215ec0c9491590fe21f21eac19b013205c41cf89150e2618fc446816b02ce0d3406b80ed01de229445a830d0cea239c4d083d4922b3dec3918171211618fa489c8911223026c0bb81751ce5243683c8a0e921705fc0aa490385fe0ff2472c1bb07f5236e064815491b31f3c05048c7813e000c0aa47f590e61fd245cc3b307fa0bcc0c8486782aa206e80a876e8fdf027c20b87cf8ef21f9c3fd4765877a0a0c18181908ec320b4438880c8ebb026c856410b8fde1fc443d402b833600ac0148017003e026c35381930aaa0f040c8810b117a068c44346a79122068445e463f912206744434631828e023a174c0d911cd0b8e53681a312050b2e34686a6856b0b2c458818105c60ba41d182b50afa249c238802b004e13e425e863f0ebe0ab401480170d2e1ae447286110c621d7433f81f88c7f0ba4015802708e20b8c27c84bd0746161401480170c6e18e42f485f10c7e1a5c35c86110eba07e231fc3a305c6060417482b50ec918ee1de8282856b161401480170fda0ac44ca884705690e8e16582e3074612a445843a38596060417183a308e21fb419482b107fa0ed41d985890abe13e448c43a383020b2c174892705c61d8429b83a30c7627dc5168a1b0e3a0c6451a854b143e0424499463b8132144c31d863e874702643e785130c76059c1d147cf93ee28b449d871d0e5a28d21d1c63b1256245c485872d07451d862c482e28597060449388cb03020b8c165831f06320c4c3b088ad0fda0ac41fd837d12251d8645681bd110d0b2e17188c705c60b2c27e869b05d2060449380990ec218ec0b3891707461ae42a5870d126e23923b0c2e3059606043b08765924e1d7a3b0c57d0d3610f400f86b90e1a239417782fd05fe184482984ef0c9218c44b4823285970b2c446475d88e600ac01482bf0d062912165c18105c60ba4493843d0a3e1d840cd809b01321fb40b5816707160ddc09b82cb10361cb40c888db077a1d7438e897d13ba08d44cc475d8cce02640b380d702d60e2443387cf13b10b2e0cd809902ce035c0b5838911721d9438e8867116a229443286670eba0b2a3b2c1090132059c06b816b07121a344fd89bd0cce0b2c3ae881d10ca403429f88668ec310f41748181124e147c17180990ec21fb40dc816b02ce0d341c480d7028e236440d876513fe28e44e3871d0cce239c83d886691b31cb43af481b8132059c06b816b071224e449f89350e3a199c43387cf91b20b2a3b2c43d003e00ac21a801708d2107423881710212206c3b2855f0de2219c43289330eba27143e7866911cd206e04d881b121a11040bf8e62921b026c0bf8e609037026c84647659e3e3cac2208d968ec306041748927087a147c19782e30ec20ac40de83fd07f60ec41d783811222245411a890c8ec3245c174818105c61c7443388630eca1d84498872d12151d8640d843d003e00ac21a868d1236247c49889790ec2109c49448678d1a219c35c86a50cc2) (ReplayFast.packedGroup 6 0x102445c48c38132230a4c6c69913190a2634b82888fd310243f4509d8d32427247ac73711e9411e34c9046a0971a64825443b881610ea219c40b0865030e04d80c28e131a5c384434b85820d2a1a4c2c106911c4634b87108e171a5c38544bd881a12f2056c099015902be04c80ae814f0264053441d88121072387c6970e1d035616280d485bf0afc16f45c98d3217222e6c6990b99171634c85c49ff319cc7fc4fff8d323ffa2e3c6990b8d172e34c85ca8873102c21c4435881610d22cec40f0b39108e204842288431024210441f8812107a05ec09b017902ae04c80aa8153026405444ef8d3613ba499c6511265400e39d892683031c4c0c048538812400a418c8531061219e064886701494366034813f008a435e228808ea1ab0c240a082d301ed434e3fa8768a1a309e483750cf84f20c2242ac83310a943363798606a18704fc86150cb87de4312864c05103e9431e3b4877d00fa02d408f81710381431603280670611430e86180f8924724ac03e831b1245430e010808ca0e741cc10f50c1887e00fc85e849ea17f00dc85f476d8fce1db285fd02b217b203c85dc771013d40ae221849e812f3e3c2b48f8c812b025400a80968fb3016c49541fb85d6190481587d883e707ec00d81f2817f026c036827f017d42e633f86eca16b12cc2944a2d945a12342478fd68f371e6c43887a9034d42be0b58aaaa15b1d643d147dd85d61fc43ee479d90e61e72532c02d01f9282e4418a0b0d3d209e5328826a14f102423b841ca1371da43b8c8730ee1425e2048055083d42461e88f92a00f0b04803508f940a286438d8a10905320a442987f8a11b1b0c3864be988ee114c2554be7a0860a825f2cbe717ca1c6c5f4508b9df613147d85087a0860a72840c063008a0232543ca8702a50d1e16083b9068d41e623d89f1813227c2835c6d31649419619d8b0ea04f194c2f085c90c353f1e5938b1d0e362c8a060c0c10c2a156a7c4c6d30ae614c2795c57318893c163cd80dd10e21e1a759c14d038d3a9e0ae81430381212e434884a9cd307140e0832b07ed326600a8c989cc7056400682449cc312c432f4e5f845e0514046485b90b6190266acfc9090a3f6a662c02303e9326601181f097c3099c0b88a40951f12a458d4a8b8a5e020e4ec880e8103020c0008080950f0bfc1fa4a718eea1eb40d4478990c21e22536c0c902b129a63cd88710fe529461038284949b1e6c43887a8948b018c02180908f5f1f9c3d74a41813603024e4c3c9034d1f064e4833b0f821e840ab4a398812012422b841e946b05c40d34a3183ee0b4c1844a2d90323efc2498fb8903312242438fc6861f0c3c40c4a1f824a00e406480da9437047c07c4a178e0e156a509c6470ca61bb21a2c6bf0689283e207865e8fc321cc3f04a0786560fd2501c5650a61272622e89c893ff0b4c07e49fb929e071a4fbc13f011d27ce0518e2e93e3013405449ef90e6209c29849ed80c641224f4c4bf01f91f8e42987e28ef31f9c3bc49e782e225424f1c11f00f91eb642987ac93bb1f2414e49d990e6209a4eac33b06c9273619d8b1693930cec12149c784923e224dec0991379271604d89bd80c602f24ddc037014126de34d86970abd26b623289a18d361a5c2ab493385f2196c2e3492f8d2e1aac4d24929845e024a21bc92f086e121c244848b0ade15c44998561134201bc49484631e86269e224905a925315847f584651251268623284631d663a9c27184490aae1844219492f886e12142b78fcc925700dc03f4437925e1214245843712563a4c24284890ac211942b88f2f0312156c37f8fce9333246c06488668f43214c3d049518676055a495c951125526562718556925710dc27184370912122c2b0846508c615642ab86ff125611fc6f4844900de10d2495c489091624aa4c4c1890ab5254621b892f12a11b6e36d86e10cbd25f6034844b20a525be141861a92a30274244848b0ac2126423284630ae2120c27184490aae10cc21a86970dfe1c04109806f00e239a46548309029e24e63558520926f08441424437925e12142438489091624dc21b8fc300de3a8a21bcfc308c6112421b8fed12723a924a7c3e307e20c224a2c46308d224fe16282c3006524e63099048926f121c7d549358c2a1d3a497c48708fa3eac497847d090e24ce499848509161584232856f0ae23a2c7cf89291e4d24ce2b78fae8f9720cc3e5492f88fa24bc30e84850912138c7ce492f88fa1224245856108ca15642ab86ff12573a242b881891e4924a627181890ab1247e415852e8fdf00fc3f7491b807a027a488c183030e0c22486c2011fe9234e2b884a2918711fc05747e980aa1082306c60d08e90eee34b83bb0fd11c3634b870c9173012422b842091530cc4119480b857e03b419282de86870b041a1477b8ef621c43b347ed828607223cbc90d20f22a1c534476b85e60bbc0cc4765a132232a3aec80b08c11cf63fa880e8e7300fc05086a3893a18fe3bc87e7102d0d0e1dc834287470ed41fb42e385c60e8c46786a31ef622f43538717065a234c80483b50eba22a41fb863f113d1bee430876a8d4f232c39088bc8d470b8c467888d035a22443a488cb0cc61a341f687130056026444681b7110e041418f86a310da20e43cb812b01ae05b21d1c1bb11190b8e171874d1ef60fec43f83a307fa)))) (q (q (ReplayFast.packedGroup 6 0x24a91bc7850eb948d68a28158a30b46142a152338d9a17e2918c11f01f948be0a39080a45b123c8c3522ba19e48a60c680bca44f1fd420c45a58a4e14942d2522580be124405a5211a422000c8f74a1b8076105c03e84bf1435488e3e9851ca44320d43c291b6a22f133c88b521f937a0ef44f6521d831e26f290dc54309aa10d290cc26f0171485e2288872a423484420b487380d2414c4398434a42b01a4205845120b540ce24b9032a42713148af92119052477a907c3130d41483613a901ea4170c0c142520989c6171c21d5207a40e0372900c04100b611049005207800e01f2902c0c923ad480e02c8041240346a4869915f8082457a8ffc82d0dad47f612d80aaa38705ec2b391c28b4b16942d5865ea3f727648ef51f9a3be46dc8fbc785105547d601c805923521da43ce91baa3e705d485f511788921072009c40500be05d40099116a3e3054409e8308a2d744fc8b551efa3ae159c80a90fea3db124c3a950cf817a433c82451eb864a0b7a8f4c78d1055479e13f82810611479603190e2a3c706340c78308a19f0ef486751e1808e018c81251df8ace14ba8eec76923b71dc487041dd83ba00ca8ecc1d10611475e0bb8154a3ab45cc8d449ff829227fa8e9c4e706114746035806d0611473e8c98474a39b014c8e5c47d099e1072526ca4d034947260ba911902a91ec601181f684470b943d88222a38f052409b8308a38b102c81c51c3a36e06948e0c7ad0f0141de0229076a37f011c04751bd80e60c228dbc495236d46ee0ba88daa373032406e51b782f602d28dac4df097946ce02f8491236305d48d7c0b52036027a8d6c05900f946ae8cb809ea353049403e433f808602a219ec33d067e07ea8d3c48104c202b28d2c7cf21d5468e3c58774a34305fc4335195a32a407a8cfc49502fe02e28cec1d70065466e0c489c4a33302fc48889c4a32f1f3c20c51958efa1dc405051938bbe177432f51918192242a8c7c0230119463612585d51376462e3bc875ca313092c4dd51878baa1f6a8c2c7db105d460e204847d08e9460624a902aa2ff085c03f50c988fa43228bec4e101a212f28bdc02d03e943262d790968203432416f40fb8202006407d5179829e0722424c7d90832105c2dec58d040216f433888491012168a8bbc05103ea00b407c5175876e0d128b7d16f013d45ce84d809ea2e313143f7516f8ee61bec03e516d8ede40648a8516b881245a620f841d08ea16942d584b30a4e197a8b3c4c501b943be0b890eea24b0124892516588ae023a43cc7770ede1d6480c8878a2c711f422585af21b540868109030a2c301240a69124a2bf131420b515da2a21df48adc7710145456612d9050a2af1dbc052515580aa16bc21151538b2a171a402c5a3107620128a8c269203d407680e902aa29f125c13a902aa29b244405e8a4100d609ec184514b817a01ac1845149899e108a8a3c6cd0a6543de24b90f6a28b1e842305143808e018c1169141829a023289fc5df0bba44f626484cd0cbd405e0a59016a2771fec89cc779013d44de3b7809ea26b10a420b87fd0fe544ce273811ca2631144048512f8092133c886512da1761ffa895c6810dd1444e88988daa253013412980a6a24f12d406a5125889601a404751238dfe155a890c6c9068d447e184911d8226045c019511ba03202d288cc7a10f0202d288bc77d0169445634284d2a22729a487551118042023a887c7530fe5443622b841ca21701a4019510989ee10d2883c4e3086544160088240a207110420b5101829a025287dd0fb048143fe412852ea1fb431404650fb8f8a1d7287cc47f009e02a287bc059206543d61f981bea1e720cc42450f180de43be13380c2a1db074401945b1807a02922d4c5a90b62197a875c4c50835435602890d4a1d30124034844b0121439680a90e502a9439e80a815921cb003c3a950e3808e08b404650cb87c2432a870c037013d437e13e9048a17f016405a504d82660504184504184fa2902815c059016d409e03780c2a01b028400080b69ffb09bc80f4ff782fe242c7fac007016928b601680f6934b099455549798482002405d4923845208c4184490d80de02f243cc0b70012090243bc037124521ce031904090e319348134757807e1d5a434c69b1ff9219e01e886690c3121485f485f890a40aa42ec69312f1216e348890c90af1a5c4d2484381324132420c6911fe916ee34885ba8b7b1a442de44178806105a20dc4030835105620184148833100c20c44d98d26136241fc69320191a8634686a08d4b1a3435244db8d26136a37cc68f0df11bde34786f6885f1014217442d880a10b2215c40508550b2615b82c8859b0adc1664429880a10a241cc39b1fed0d161608344903328b43f8c48510311eee3f887ba8f331fc43cc47e790d221023adc7e70eb51f163f387c48f4b1f9c3d2478d8fce1e323c2c7e70f091f6e43987da802721cc00948219072208241dc8571085200e42b8802906721e442d482d90f221da404c879107d164e41985928fcb20cc3f2475590c21d52400c86110011d4e43887528ea321c43a8480790e220b2320c85f0c81201642e86408b2720ec2c94461901211823edc80708c11d4e402846085d71f6c17540138ea6004a3adc75b00251d563aa80128ea31d4400950dd8136064a80fc491203d436e024841e9173) (ReplayFast.packedGroup 6 0x1b4c9358083810614c29a0d02b03fe016405a803700fa04141d4934082f309f4944405d80ba05e405a53c1828e02529dfc49f277b476c4074cc5802a33129ddc78310aa181a9dcc02307fe414a9dbc48f26c54ed622793b380d2414a9d8c5950b894ebe41a878501694eb608f8561038d4eae2458059093e4ea6925807ea74f05d40ab53a580864042822d04501450d963698364a747092c71253a18a0a025222fc00f08be4e7419d87a3048b1d64122539f82c2095c053539d867605629cdc175034e1eac3d4879d203202cc0038154a7330584053539785ae07c29cac15f07da0e5a9c9c22703a207c29c8c0cf026a03f29c7c269016d4e362d685a70cbd1826956891a8a8320544068855100e15142a0817109aa030c21d82670b6a18229c5c1af12194e262b19387890e128221bc49f086e128a9c2c3ed07d618da9c1c04908414e06244915f0e7a49aa9bfc2b9074a1f7286ac1d121a94df61c086eea6f701bc2df9052a5bf124496f4eb38b0a3aca84bc477212d4de612580a0a6ef174c402537583ea07cc0e982d90cbd4dce16383370d9a0e529b8c48104c602b29b7c47b10854db62bc84aaa6b71164021928326b54436021847f22192f8680a87bd02ae2f8411f536b8076111420b536993da487c9645367807e105a90dc8072032159c8db817b00ae486a96fc7fd2032017c96180b509aa4b7a0e6c1cd10814d9622684aaa6c7016c215452d882e20a42965361817a071c035806d129d4d7e32384d2a6bb40a4942535b88f6113c25553598a624d5e89c882aa6ab4b640525353831224324d3c40b134d255e0fa81f90416255a967c90d2092138c967843aa6a301bc82dc40b20b549ee96c80a285c30c4493d4131821220fa094c13105c204a29a7c47b067d46f603891bca69b11fc20e5331807a027c31f92ee9e374cc478d534b860608ca9a4c86f0d494d1e7ed9345887e3f229a1c44500b2122c3b7877320321bec05b80b500fe4c2c08283a903fe4d0618d909e8847013c2115263a4c601f299ac44d26694cfe4348518a67b016c220807c94cb014453281f8a677087c99cd0a90d494cde21e91aaa66b138c28c5331879a4cc2999c81309394cc61e58f109e373c6c1e88f528d471a8c04f532f881611d20fdc58d03f54cb60378434a65711146e952e189224b82994c80910c94c9e222849ca64b00543d853238912127a990d07b05994c7e02880fd005a07da98ec49125854c6e245849ca63305fc85f5317956a2adc2098abca62b199c35053138a9e4be61e0870e990716a402a842297f309347c84bf7819200f497c815897e7320c0bf8c7297e32fc46008bf5069e2fe25f8cbf117ee0d5c5f94bf186a60d745f853119a564c3e21f8d14a61b1cf424e530b888a00ec03e5309807e0282983c48b016d4c1663384451a054c0e406849e9fef405480c84951fed4c063d08812a5ff1dc497ec80f093d46ae01f91aaa5f7045401952f98f421dd405252f780b202ca97ac82d11014bce24580b88177017c24880baa5e3122c24f520f8cd2483a43dc76310f5236601f88d9082d4bbe242849ea5db017c02c8da0a5d7016403f490b994a34dc4858cb4a5d3014407b52e7819e03da3abc4030ead491614e8cd50f964912485c0c9233e404c48552e5a18a024a971c019002a0472970c48d1d494b7e0b885589feb3fd40aa52dd8086023a96dc91b25b340f429752d7901e1fd48af52d5890e1f6a969c4f508694b4602f842aa59f0844966c3bd05094b2e23d80a8822f045c086808ea593023c048820723e14b1e02191fca58b1bcc2a252c380be10a2960c049089621ca95fca6d01be0d5c29952bd8b0e0fb40e452bb8f4a20aa95cc18b038d4ade0a083ef03914ad620b92b3905214ba958c6f317994abe240905ca55b18fc250492b806e016481580b5125601f41d48105052207fc43b52ab887e4932954c2d101ed4a9e02d8428a54b1cf420b52a3807e027a8ddc125019203743c39015237547f624091fca5431144049850308694a7e16689df02594a763e981f0a537184c3dac2110b8d1af603c90aa87b31ed41ec46bb8d761af423a51cb80a611248e5529987561bda94bc015004607e294ac2812527061c520529184d6090a947c43f09394a3633486a4a51706ec1bd83f8a51301bc82452878d621bda942c66d062e0d74174528380d210d427e808ea163199c09590b10d414a06306870aa4ff11dc86d527d8712202a93dc0d9025549e6243849b0ec2150285bc72306321a8485b83d6a4ef1ae438652758002027a939c563093549c6924885ea4df42f4926526d87821c42935c56f0935210e0268842839b073410182408f67073c0e687b294371bec50d50f3a1e6216a934c7b70fa11ece10f87b30b45499e0c481c68f6720243d951a9807246a2932d0e10c7e4932931d24b093904ee0a7813b06114986272811ca4bf211c0f947558eaa1dca92ec1890179496e1f981c8a4b3406c8a7511ba2362032928c57102ea122c928849ca4af1e1440b5255a49a494e3a9880ca4a3203480c90be80270324009524f82ea02d2926c5710939492e3b68816a3ab016c01b91d4a49320044085247810614d2922c815093d490e31f80a0a4830624820523fa08209f448883ef04560aca3e3d0190f8d24a60a28928a47b12540bd80b8a477406491252398042)) (q (ReplayFast.packedGroup 6 0x4b34944460584d61812a59d4b3087a537471c936929bf3eec2208dc4a9bb10f4222843f1b7638bc9b4c06300864da2a59d4df087a01bc944890d077a10d408c94dd2965537e21e932b29bb011c43954b3a9660652a6dc573079a069aa6cc09b00c6011c49f41dd83de07728bdc01922f5535e15f82c303f145fe02b917f198940f681e80a4a45301ac91454d58d2e1a6c0c4855ea9a30b5c0af94d0a9a7102c22d88b2a9a30fac1cb514d80a245340f9929703f2089411594cb0586452a8a6c2bf05a6453418190cf80da433aa67c06f121a060c86754cd8d321a6c037843aa5671314959915e848b00fc19d82450149532e13d8187018553268af8a6911b5531e2b1856f1ba1420609f9080a88351048af54c5807e530e921849ea98301ac0c684e5019e04dc08e4f438ac615bc7a154bf8d3210eaa5ed05b1b9552ee24792a6a97309346d55461a8c250b2a5bcd87240a370aa5ac2d714ca07cc08f8217010152ce21e8dc508824d447dd54b183e64a5c1539048a95f17548f654ad845651e2a55d1e502a2018c91554a982ee055aa53c2bf05820e52a52c4891df9528e089810d25d1434e222805103e607e410b802d25d203fc08f84bf0102434c9b554a1887e4bbaa4fc0a50fc60d8aa4ec22f0119526e21e93cca9330d2c1db9048a92f099c14f549580c627daa49c03f292310643fd877926f14e1e2b59386a91f05c42b889c8a91b105c39ec73d0945522e0fc802d02864ba2a44c03f26f1521e232846f88de17e2a42c43d20b5520e31f9378a90340ec50152ada55a027aa3fc4e10cbd51f60c48a40a8f7007401881f0a8f30b3c0f9547786960e3aa3ad4730875452e488914aa8e71a6c08c8308a19b124c8665471826a4202a37c4190e7a50eaa36c2d703e5180622e8600a53f0c4494f40138922004a889c0412225030604d80c0a83f19aca0f500d891640329f8c24927e1042e391810aa557121495552a180d24a82858c31f21614a0e2289282a4d71224935544b8072512a961c491258541ee189907aa7eb16049fa445f8022117a99ac041013d4a2e2bc9334a37700e48dd517186424a2a2c9c40322e1101e2038592a1d701048755445890251129c8c045272150461899410a727011c9c9540987425022968c49125a14fee1d393faa8d711ec056528d86264a328dac5252369445e0299116a2bb0dec8ae534d809e4d32211c47f084549f6341927ca8d319e43565467969a2c9c3918b4ea8cb518424f4101820207caa31c069089e4092a30c73d083109163bb85d50489517e3ba92a2a8bb0f4414e40b784ea02da300c5630c024e24a2dc7610a894ac62b292b0a58b1594962545380a2514aa2cd04d01ed206e951881b057a0ae40ac4755857a0aec01f875525455036023940c9fff16547ff52a9a09a4aa2a2bc45120ed4e5e0289396a34b00fc8d2891aa8ab15bc250545385ae43b482692e8a8a3100c3f7475b8916100c15e82bb00b2111401d849f0eb6205aa27c47f108551362b8852e9187013c461544b857a0adc09280daa1b7112c86d527f88aa49faa24c05b26154b5e96b924ca88f12142219362a88b098c05554438ace4b6a4fbc04513ed40960239024a8831f3c2d8543fa3e2024aa1ed3db0c7e028a4b0c06312c1431e02c90c6a877121c939542d890e50b2919c059236d283e2068a0e8a9b11ec055844d00de4a242a6890d20a608341de82a30c260a12903c5310b9e48ca48fc2610bf11e362b8844500761314092891f0eda1e34903543980de269aa1bc405091a1d4aa1ac54f0e1945260299148a66714bc243903b266545ae8b5841ca867125490d515588fa4552a18c04908961072a17d15f025550b62b5849ca587110496153af82f612542b393aea857138c28d542989164932964c06321bd45d603189c5259227b21bac37522e941eea08907b241d02be24080aea46b0cec2ea9234a1db102c03990eca84f13942ac54258cd61ad436b48e78ce6239aa11c53b0261508634480f323d5507e1af86d6a83b1994a0dc31d0d41506618f9314a82f04640cc54158a1e03daa09c3b705050f5e33788e682170c6433183530d6a0f5c08586d6a82319a4164540f81da0592a06c22d03e9502e1df870ea8131c64a03c6b10df150161db834aa8070e1c37747bd8f7a405411f800d02b14eee24b93baa803495c8cf50b78cc642da9ffc3bf24ed4ff60aa881b01454fee35b86f8a3bb00dc02c91dd00fd40763b790190eee1d6480e43d9862a0f6410f53f9864e0b7a3f1c7e30ee94fde92c90e0a2bb1a2407a90a4917b092c8ae4733918222f401943a3865a1ccc1d14a87865606dc54352c9877a4b22821c29d20860292318c0450c614fd6380818b0ab54ebe9d78542a7e71e1441a53f186764e748569290a7df0dfc1fd52dfa5be20329f6c56f0c114fae2b99022a7d3032c0828154a7cf01bc01953e589ce4f8e2e18308a6074e3c80c9302a633125498c53e1a71e1f1c14d53df84d20a6a9eec47b20bd4f6e2b884a0a7b3013412e80aaa7af11b430d53d5878a0e5a9e9c06d05090d961e58364a523175494853a980b6110c9d453d180de243421a93cf82e213542a153cd8b0a12aa9e5c57f09554ea69d4885e9253011c494454180de15029ddd3bb016d4f2626a843aa78f4a2422d50e78676175487353c5823e06a29e1c4890ade) (q (ReplayFast.packedGroup 6 0x1bc68e5245890e127c4068403295e54cc7e74d1d921a4a24966817104224f242a149e3938e00ec2018d1d03124d4c2be925d28fa4da402b806d050a127c1d88811038e1bec4f14d1d9fda338e2449323187f175492949c7809a02fc94a89c719ce338c09d8c3f1eea121c2b1930d1a393dfe262852e93f7161c4fd4d1d817e338c94a8ce722964dac8af84bf248a3b1a61fc0bf19c64a54673914b027606242be81c707e20f9c7bf86ef1ea641a461f49c78bf600eca9989c71fce121c2b1943b291a54144068811097e201c37d8d1d0042015c037807d1dc6047c0ae80f89a3b12fc05e81712a86150c68e84d52092184c21d4d1d817e4a5468e8ee302762444922c15d05a603ea4e3c0bf252a06249a9857d28fa346468e8267229604ec0e383c507ce271c92255338b7a217a4dec26d1c9254cc4de84032a9236f46ec93532a8e3732aa4c4032336010c4b084511f8a3f3caa3d43b295e20329ccc25d273126f64de8dd2aa8b1a6c34b855caa83203ca1d5533aa82374c20189bd1fde50ec916880e937b018c0a68043011a25844de81712a863514a6491991df60c8c1949532aa872514a64905f197554ce0ae9532987f15bc369833b187d55066e9919b1fcd54fe3ed8850aa7b050c0af82d701f541d642d9075285d54ee4a781c2aa73041c41f53778ba24dda30cc43b0c321572a9bc4e30ab90a263978288a93b011c0a5949caa6b057c1f382d12a67072428280faaa630ec41fb552f8d2a1482a96d19b1c8154ae1d8828484db09b47ed55298f3a475aa93c4030ea5549601692e8aa4719044108130a05f130c260902ea0db457c8369166a92f1d341fd530f876a1c3a65ec07d00fe047c10b931e84ff132c65e426d84fe4c3c1368e48a0e712247bc481f901e234a093c85b0402049c83941cd907e207c0e6548f8d8e0d228dac1770a8909b61368f76a2ff170c21d4f95867652a22dec05b090a00ec407880d10221fd43fe86fb26d610649b185bd00fd32f606891b484db09b47a2495782e206744ab46ff83a61672136cdd30dfe09b44694957a92e409a136c26d0076203c3fa841926d619c440b87af10221bec40687fd102a1f2c4ab84891973100c8c349579f2a0f242b889c902e2092414e951b04ce409c7e7426d8076203c3fa84190b3e4dac25f88110df6013412e94b522fe1e347808cb9197a09b4771948f09c610ec1ff8956aa434c8c7f7551f842e07da37fc6ff1ba5547625f931e8dff1bfc46950f1a1e2272237fc6ff0f1a205c3d7948f1fce15aca7a8f90a91f203c3fa936b00761064338859f097e100c3038cb9197a3bd426092d50bae176440246ff8dfe1c4c31c46ff901e1fd49b5803b083219c440b87af10221bec40687fd0bf65474a8d8ff10dfe15ec7c88fc909c6523c2ae551d901e1fd49b5803b0832167c25f84110c0e422aa8dc48500b64d8c03f951784323feaa86c04d2a195426037950389c610eaa7fc7030d9551c6a3881f68c0f013412e8606a8e300b407f48598b3e105237ac26b04920a72303c16305ae03fc2dcc02d03f11366426886a84db00ec991880f0fea106420b867110221bec40687fd102a2154244944926c64a9c2db85b90b46049c09184af107a21143ee937720e2216413686070dea1362918c6711ff73fec42090b3107948460d280c5246109fe6a2827e9cbf0a144f6427f84fe4c3ca8b92111cbe27b49059508a43b0c0ca7f521193da26f40b8921d1cbe0a14103922f2a35397e79b8e5f2a3a349c90f80bf137a010c031809b2a1251c40899503272212fc9088fd2aa3b3bac9098fd29cbf487c05f89bd2a3a349c72f551d937a05c4a8dd4c91dd554661c281f6aa2f09fc71c520b85fe482aa8ac3b306fe0fd209ec13d2a11544e85486a0aa230afc16181f6aa1f12142438f62aa1b0974a855509a43e06544de550580821314a46427f9c924c3c13f5369891212147e7427f9e8a4da43fb881104fe50b47f3427f84fe10444f6820724524874031809b2a0909fe4f6921d0086018ca84827f0c694da64de8f4526d218d2a85c163014d4da69b48f76aa07075c0ef803308c602aa9b4d50b26d2487c05f804300c61044a81808b02e20654089950d00063f9ca16880f0f3a0552a86c417097e3f9c2b5942d101e205c3ce87af240a272477d8f9105ae03f2a85d21f017e018c04d92292a154da6021806301364da4459893eaa171044a825509811a541e6a091f0aa0b010ca8194fd058224fc4a288ab27b20cec67b5503811a47c4a80c2bf0586192c32d85b303ed04d60228135019e03e2a7fc2fd032953f61178227061127a629780c513d153ee410883ea8e3397ca384bdd852e0a4c5ee54f9821a0c22a7bc2d7272153d60bb89c8a8e351c40ca4e5f808e018c0c68e5e8c0b175430254e5808e08bca7250f1853a05c487854f3805a07c272fce5f061153c61409026a96752cc81383b307821d3aa59c3bf07621d3a987d4b3261e5334a788c650882343aa78c445087e318a987d4b31a561a6c34c843d00c610e49875167807604940649166a9df10fc71754b3a966349c208843f260a344c031809b081624fc0218c88a9db157c27e855aa9d70b5c1c754e98502063c06150ff8ace131487f54e7823e147aa72c2d303e1538e092920501923c12a70c1770a85537626291dea30b159c8c252cd921a) (ReplayFast.packedGroup 6 0x1a422789f680bb206c01f817d014223643bb876f0ee61d6480c87fd0fee10643d98d291e6e213c7dd849100be4b4498e81cd00ba46dc2c6909e909f485422894331fa5210603484510126174e356852282fb436440d803f014223643b7877320321ff43fb84190f663eec2e99225203e4b4498e8ff702fa09c442788408ba7125c694803f0806130426180a50ede40643fe875325a24c742e885d30bfe190405d882102fe04c2081c1030c5a40f4081876d01ae00fc05087730df61dbc80c881b0c4255c47ee8dc51a52125cabb92eb23e633c2861c33b08b9427e2ec902e99e30c6c02c902b016a07fc678445d88ba398a09ac045026a03fc1628308a07b040c31681030eda00fc74d80a10ee2203cad6501d8ad21ce2650c03f207a280a3ccc7990255280e3698a0297d715f4a1548779942328c32f41038eda040c75487b31fb61164ad18627055a0a9c7f7827517d51ece01f957084e71754ab441038eda00fc201828f1a7e350c7548dd32aee26ec02c876f0ee6236437d87f725d6106418d86710f661d4480e810304e209cc43b4cf58af223ea678c1050752427a3b6c24d0eda18b47c88cf119ea1db401f840321861fbc8d5809f097e167c3b787730df65664a5e50c3848e00fc2018d7f0fde46ac04f84bf0b3e1dcc37d94b499eb33d43b6862d1f2133d63b68cf5045a434c0af90c2a1a718b47a250c3827e0fac04a84a9039133d667a815f1b32434c7324cf58eda18b43b68f4507d61fb23b6c76d19ea430c01f959d013e1dbc8d98ff71f7648547e953a182ea0552861ccf50eda00fc861948b1f19430ea688f3702be04fc1f581c9045a04fc02293a12185534601f948b813e1dc4913c80f25e133d63b68e7d19e308b4acf473d8e7a10623b6c03f19e21db467a959d1b8a434e8d591dd0b3e085caba4cf5807e100c6bf91ab013e1fbc2cf8773097e1becacc476d807e1db4678cf8d1b5639f46788cf521a51db601f876d1cca3cdc6cc8ccf1996434e24590bb2af51db616b824702be534491386e30eda35fc74d85e921a51db63b68dc52b36085c8ee476d82be0b5c01f948b0b3e10643fd87f70eda204498d95af007e566c10b92eaa9170144a455227848e00fc6e98d3f1a863f6c75490d30916167c913957aab5f15bc6eb55ad8c424c8c75555ab845a568aad4c03f2365515e0349456aa9b0b14aa65569807e55a2ad3c2bf058607c2ad2c4592049568e22c93c0ab4311649b6559faaea167c8d5559da85218fe31f92a2a97b094416b929723663fdc6dd844d29790736248805f25a24c74906805d236e0732518c0512a22008c0358a30aa970afcaa5559b807e55d416b93970b3e00b420c92e90ff6047c3b691acab330944a5a50d180de08942e190d0a24715ec89155978b3e3312acac71520f5564e3788fc70e3a1c7c59f55919a4e10fc6895157a95e455a1ecc3a107b1563e22c91e0aa7f113482950cdaa7e4332a56c2512959499ea3e827b0afa0624aa2925d00da499aac6c20126770c7499d52678276452c1f79266ab17375c2208fcc8f9f16c43e790ea87a71e4c1e95481937652043ba55898fa607daac3c7f90f160382ac2c0230036023a8f5c68723d5560e81d8532ab0301a421c510fa21e457a633cc6918ce0c223f6c5850fd92d163938b44aaff15bc298557985ae55e2abec02d003603faabdc7690efa24aaa7dc5612635213ea7d884eaaf354949cb55779376426c8d6557584a251b2ab9c22d22015106a208eeaaae3122ca6153e5886a4f94829556fa37a416aab6c25129a155ae1ae8ae4aad3125c13a887990f20282952d2a5093d28b60a18a2caacf05c447d47bd86761ef48ab5235819248d2908d1d702ee48426c7c4c51b1d55960229174880f073c203551d8b3e5472ab1c5670a61558619d87bcaabf018ca4e9198a7fb03149fe555d819e0652aaad5551dd5556e22087d8aab305c4aabc8671dd527fe02889feaaab3eec79b91d51b89554e3bb955190aa1812aa7c1711331553615f80fcaa9310f42c95521859e0c22995c5d30ea54b8e10885ca8c331394971426d9fb63ddc30c826d087a4a44995551b859e0cd2a82c43f088a36ea136c619087e1114136803f1ba6092c0508771101e3f2490a8fe7270e3d12921d24325dd52362c98ec68c333ddca82826d291a1864125803f2a41531605087712a811866125806f007e0284a628771090e203c25185611fce06242718619138d5236136954904da52346e9824b0bf600fc05088d90ede1dcc3fe86fb0fee1064338951b1f91552e1908308aa4302843b8880f2a4155269b49547807e550ea41849eaa0b09b401f8f4526f2207e3b8881ea1831214860548d9eee5234a82845125215416136948d2336092c7e484850e72158c7f3548d84da5414a46803f242a550a439c4510816011ca6c8872aa873c447ba90bd285954ce2438feca91b541490a826d1fce121ca4655059eee09b47e484851e8a092c2b88738a91b3d147f3824b0ad61ce29ccc04d27314f260379053261b4a2410892cca5770b4407d426d84da3f6a948c04712c1491619d9290938f062406149bd89a20b7407e426d84da39244e389bca1633dfc95d88da938f111421e8dd3008625824dec26d1c92271c4de4d1d8ac64aca414c8291efd278e08290b0938f271c4f18487093e20344038563248a))))) (q (q (q (ReplayFast.packedGroup 6 0x3224681813d05f20bdc17682fb18ce11143b3c81f254509e666f8c9104fa410486f928902e200543b3888923fa0be417b82ed05f632ec8fe827919ee3464683833b25564c040ab4889a89e337a3b3ccdf289e04f417d82ed01ae054c64890df00ae09f4944876718c256dc62f4767858200e4092888915362a5c54f8cf90192110c11c8766953f049424c844508b62a7a648c65b05f20bdc17d8d5702e20654648806f2411324609e849905da0bec1608c6f1922495466081531962049454d833b19de095c828878d19f1330602590ba992312646378d1f088633040258c90998331bc68f805b198246a43b4879d11b5355e17c82f705da0bec9e880bd002a47f46ab4c91a3fa32429e8c90d0932495405e8015217747f468c4c7598ea337a6aad4ab21c131d617b82fb0a6e065409e849918ea3554ae493d10816026c16182c500de00cc01a813d02ee572cae8840b0ad6121c932843d2175572ea838c56ab93126417b82fb0a6e065463a8d55027a572c21284870886499464753d18ad6121c15f8c6118fa499487084450ede1dd467c90150f5a014c26792109aab012c820890d23fa3464648d2551aa931be09e8c6f24aa318263ac13d2b960bec17b8537032a126463a93d120822434a1d880f0f3a48146609255196131d609e856b090e31d43d5880f105e50b421e844302ee572263ac7710f3a57349028c74991f126463e8c8f24aa188464855d181360b0c162840b00de00cc0258c88ab9f04f4ae553d1887a15ac2438443088a4f44a278cf8a7a3026c16182c5081601bc9e8890d006620d40b8804f0f5e408c65755cd9236438462d50bb81360b0c162932d00de13540198543006a42ec41755cb85f20bdc17682fb18cd57262a1902309aa4cb465846a3807a1a8a885c2c3058a102c88555c788160b0c162804522155716031956497432ed41ab8ba0ab8701140a3954cab83098c05755bf81924722122c03f049a0294122876f001a40549ce55bd849a455aadac76f2545089603794cd044a08acada55bb8f520692abdd0152af556d68f180bca9d70944a75557ba3da003c8eb4f059e0a236a9eac56709264f522ccc5990b8d4f560d28543100e1ea2667c3c1204d317616393d4839b073462e804b23fa49547a241cda4aa04f46cc925518ba0734adc8f44839b4954247957b0886380c7908ccf1996073424f559f8ede19c426093770ea555ee79b9255aaf6317402591fd24aa04f46e9557baaf6495462e813d2b72374aabdd255027a55ecacf928f1b6555ee92a957aa763412c9d883ff03e94956ada9254a9cf1354a735255a4aa31747ed8fa32b7316bcad6c47d229155060258278a4ab110424795ad24a9549e916880ea4ab495482c8fdaaa17542c9265255aa4e1754220848f080a4952a93c5d5091e38e4a54d2a32a4e1dba8a2d14529514b5696a9540ab6f10fc9d655b58886123cad6c4052aab175492a522d880a48b262ecc5d20b23d1462e90591df6317482c9555027a56b46e955b384ae05a2ad8c4bf2699555662e813d289e56c477595551e6d56c621294df1f4555567d1906d1b89317662e95551c7156be2ad84f10abd555662e8425027a56bca6f9554ab5f3174212813d1f463f6c864843d2aa94b5e26f84d298bb3174ad7843f091e4b5c70155af98ba4a3c21f93318b263ae262ec13d18ba4cc46b68df32b5b110c02d848f2b5d4cc67018c5d827a56c4ad68db31ba6095402a85af22aa432423e94d7097e10f499892ef18ba203c89f857113b217e43668534ab6304f44308d98a5af4b5c6f955afa3521bec408924cab5b110c2479264ab471dbc8738daaab3f04f46b6559b8aea1282accc4431f45563e22091d48ecf1d443b391a8aaf704f46e25577863a087aabac04908ae2582ab4c43d27a155962048049127d542e873880caa0f027ca55c771101e4e1a98ec4570c6148d622c9174a3cb05a487c51e18f4a20d28a1c04908ae2cd68f8808e84f3095ca85413da28609e40218063108647848f28465128a2cd409e91e4966b52ac28989a084f327b413d8279008e2cd4031822d011a322498e4cbf892648d265dccbf19760c22a77c43f1f9552f602395a6a96b100ca578e40a91753bc71c542b8ae2158c70053ad8ae24aca98ecc8d23e1391624484871c894b2622c9564966b563c59a522fa116105a849c167072d355e6aa8d5706112cd68a18b34929719244a550678d361472668c16d03912cd68f28b3513da09ec13c9092966b27b413d827923c24b2403b828f19a248bc12391e5008e08b4ad385130a2e419c28691f11a5615c456d8b3f167a2cd41008667215548be04e822d04aa48bc0b38aaa99a308b412a80472b4e47944f6827b04f23342947c63f2555427e0868194a0cf1a648334cd199a247c2849cd452a0d419e49991f09a5319348494c0ba0ce302a433c8671df50e360af82d707190e161c280fc8fdb057c3f649f784560894184476d82ea3fd202ec05d0eda18b4310862b13ee34a281ed15f0ff240ec3c584c5299203247bf8171275a03724fbc9f725e2203c2c9848b0806461c77e4d299cb23a6c75593811d5927de2c98eea909f15a479f47b380d2113c21a476d80ba164c77d45bd890a4a3a0e6c485007e203c40687f50b7a106420b95270ce213049bb410382ea02e202ec76d207a040cad5805c82fb) (ReplayFast.packedGroup 6 0x165489e500d8812005400f91689feb40648194e6384d6355e12587c507a2421a69bc16320b9347e3d2875c9a334fec43e928c9a0f050c5f54805a7b6203c3b887c48d6715cc1e882692735163e2c786b3100933e624484a099ef018c061459b841e166c2e44cf382ea48923f7c40325461fbc677d59f235533b6082937f269133363a488e8859b0c4406c82cc99831a442c690f29977014416b81f8821f043408780bc996b1c545924cb1ab262d0a657c5dd0b3932ae28592d2995341241de80bc8f63011c3d88092993f151c23a4c9d8b5e01540fa4a9b82ba0cfa25cc4431535045625c811501a91f1612580a28f4b1e943e28e62992749c4a234c9188ce11941da83af0d9531ce0379052953f11fc82f46058b6a1812485c2f905da08cc63942c1816a0b0468148eda646203ca6187bf000b00148184893808a40da160cd4111262a7c6798c91016a350444988ed049a242c476803f09320b0402e833b0f7a2c4413393c6992302d46a08893121623b44b4c13d00b9242e54f8cf311da10f40578499260a564409e89692b8e48541268ca5121632d254fc8ed007e02bc16082bf07d609641c78a9f0d9a027c3ba903b2afe353a476d0591911224e6a0889311da31e617c82ed046631cc64448ed91260be417b82ed05f6319c4498cdf088a324417c82ed046631e44764c91807e167ca484c7985860afc02881f698eb120482f4c7385860afc026826103e1315e0b0937097e7092c13949c180b24c0a4cec24b19bd24ee04d82c3058a102c9f34893808e224a485d1a11a6d224e6a0889320b2337c1608c89194a536412588ab113a097c19d8cf29127350482c80af057e0b14449813f01ee057c66f8c79191200fc67982690f7923b62c98cb49127350482c8893191232d447693350ede406480f8d1291db09a466f489391260be405882f70506416420180af05f60afc885890b133a114490a814d1382066447680d912761fbc5f9499d84d232aa485d10b08a22672449c0b10932564466f8269242a242a426c13d04d902d66a08055109a0be417680b518ae0954119484d909a01544494a9f85820afc12c8a9e912702c417c82f70cba432462b828319be0224134889f2ac921364268ca500aa224c6a04c5785860afc2d781f691270b0c57182f905da0afc2d78892909b01546a0825501691f4642687d095c7026cae249ef901e20343b89019201902be6a080af18e6315c4f78c9318ea323c12f8ae2991f09ac6474c7598ea1dc440789ef19224a246894c938c3a333463a8771101e4f6c24587750f5a27bc0578d4f194a15d41e88a35148131d663a8c73014531be2e4861a93df31cc66680af04ce32743668c6f0aea51744f787c898df315c64e86e30d9a31cc6668c6f192615c481f80a2993b31d463980a318ae02bc1338c7305820afc3bb87cb053a0f1464bc25f071d324621292ef0136126417c82f705da0becac88d131a06110cae28c66991f09a46544c57815e333467983c918ad31f602c938e98f3092c1248c7898e731cc63acc6f191131ce12580ae98df41646a04c6b8086511262cc3c9115d315e14782f705da0fd41609064960f0f244bf4acb888646a2563cb07161e0d5c5924893846607da057c0af1a812226267934c8edb1db404f4651a0323fd213cc43f00b904d623f905121f244bcad940af999a09e466f82f705f602bc0c8813518e619440ba848b0582224c4488acb154e059c0b595c704b231f45639225046e48da328c13518e605d424582f705f606441608c5711262b2c85f833b0f0a31e412c8ac7046e1d7209ac135091619443b6c00100064722328c09f0ede406480a876c826b15c46358c970ca212fc09a816b04b22224ae18c58911315c416082bf21c21dd43d6903b0a621b341c783c50352047caa6805318dd1946297927b1056091c3bc90e11112316209ac2f905ee0bb432882bf058a03fc09a805318b231be54b8c9e98d7035c064891b02ce1dbc3ba901520764e742988c9d0d9a0964a534a9f8dc60e3a43bc24d04e5197612a88888caf48ec3b740b585860afc2d781f8815f09e46668cdf04b64b1c05a8a9f18d61e3432b80af0096494464b46578ae200ec2408099256a12fc9288c970096058caa68c9d023e31bc32b880f10221e7437d939d000e4c2a32bc5710cb6195c325865d25564c9c43b8489238a32a2637c46b127e015c98586fb1022234a635cc5918c3122c62fd42918b7203c406879d20321db254fc0b508222a7a05ad2c70902026417c82fb016a316462f848b0812013c49f805700ea445cadf8c5a816b02d421e92c704b632942b8848b18c205d485f877d0f021e743d69023195e012c057816319da0cec9d34c618902026417c82fb0812013c9a6893f097e01d488b91bb19692a7e9639304816b4b1c05a8c9f24a2317a05ac0b50916329205ad2c718c231640278099081224fc02b8175153e02d2630c2f905f64b1c0278099081224fc03a80570902318492688110df646a488b8c9698c347cc54fd019101a50a254bc44500b9222611694bc84f3333466f8c7504f2222469b9439152e573c2218d12952f126454b8c6f027a18846354a97952e102404d8053127e015c6448053057e0b1401b84cf01fa047c8b74a979a262a5c6478a9b890a499254bc13d18ae316c63084850ae21a8a444c27919be)) (q (ReplayFast.packedGroup 6 0x1a7c211886316de2dd448a93fa94172e245c58b871416501a957c1b7281d2d7e18e81ff0441108e1489338810f021c93e91a70e861bba043c165010e0fec0db9421156e0fec0db81bd157614ac56140f18e421c5c5eb4087857e2f44180894f010e03c4a1095f908460eccaf88b5f2bfe4abcafc8acf01514abea1095f908464abcb024b6797962d9c29e8bd8ac0b2e9c2808b611fcd57fe28992af174f4c5c7d84b5f83da029a072cba72bfe2f2a043c325057e2f44180894f2bf203941d995ed13a2054c4f8846316be013404c80870066076c0534b5f864a054c4f682df0d0e50842118b5eac0709247094f0b8ace158c7855497837a525ab00cabb154e14f456255fb8152099259ccbc9174e2f34461c69f10fa4fea211c42303da230a568c1d30cbd2b3e232855a959b2b3c59c8ad10a722b3204bc0971f252ce629d853d16712f46192816517a157b60b2832507622f461fa95ed2a952dfe01b87bd849a1ef20b2c2a902ca57ec1588517051e50845bf40e5864a03945e841978362065aaffc359170557f638a8bcca2ff01cc8bf43e187c2552aafdc1b72bf303b40b454cf9c0638e472094cf1c5d55de09e8de512d23a125d1c1d103e90596154816510160ac41478ba2a67307fc99d4ba3a8422cdc5bfcaa9156e2ab456081ff2aee0c743339338966f1d243e941658d061a1c16e82af13a2508419281650fd244a459b8b7f2bf22e8a59bc7e9166d57e65c2841317492f065558ab106b22b0a5d2cb81174a0d645e04b37a62e3e0a098c53f026105960db8153045a4094662825302c92b3e5a18b370a7e2b3aafbcd6d088a38e25afd3171f063c845af8e84ab3357dc1ac8bab171a56645b755f796d62ddc5c3959983fe2d8a5e1c6d31f212ee6a558bc32b323e625afc33b02ea2d7a5d1cf831c460cec1268b7a96ff2ee45d1835916fd57d620495f38bd216caaf8c697076a552aa89c31d2a260872af7c3b10d320844aa555ed8c8642a60a182de97a30b7c32480d4975f2e9c5d5871b175d2e165e88ba906b22e125e2c05d1d092f0ea558db296c755dc3318b6296d3180c7fd4b63a1521a7a5b0cb6116c62f0c29f8bcc96c714f429d8bc496c32d8c5b0853916d157ae03680bc8fc70d8c3f180a2ab632b0c55d852b156d0826280905309dd08161048204874f1ad41d3928723fe220235bc6b7122a09ac94c5341887a56c28eec03b092a47742c9809f0ee61bec3b79019268157a648c8556abcf053422b8094abcb482c4fd50d780d2053486b55e38ac6491a96ec14d00d2114496e55e18c2a0a12aefc5e108e947ee8fd95dd8916203c9ed55dba9ba20ac3d781a4abb31e1491951978076465c4dd4a7194e2438290cc17b243108161028032abaf1b04384500d934e112480680730b32441aaeac403295d491e26292daa073159496d49238da63dea30cc09b207108c62b89247249908a60a69101046208a430c818b030a51cca9789228c3344040a69545038e432c1f0808f0c32248aae9c6590ca614a2ae8c6031fdd573e19d8f92a15b05fc13490aca39f10242d291ceab9b11ecad05257a44a495c2de55cb830a4b460c594fca25b00dc89692d0ab93176c8c14a1b8fea286aae3c47d2861571626a921b892a486aae1d4330ede4382ad9c04b0a99541e01f9506ab3f3fdcada4a8382ee2a0c95154cf80be533a8c8c3b307ed404e8c890132631478646d91e10a85564623b845326d9560600a90a6a4c7016c931557f88f64f2aa21c4c52885559604a809100ce47c2856c157215a08faaa6c5590aba149c948551983fe0a4410f5255840e4952a8ac2bf06460c22a82c7312521538ea71835506c22eb2a71cb9906b22e7aa6fc36106b23072613c35106be0d6c613512580d2112c0249125012213dc7ff9580a99f50b492b91b6a97b4184136523b8092112c0348092949b05dc52643f18b0e0fc27a9c24d1ea5485e38e923a927724ec90b49bd80a226f2a55d50529bd529e0d69514a58300e4a714f438ae23d0a666d4cd299d042e1cd810a995f169c6574675865a3332166c67505992b8e57192c0880f175c203545382be514a19ec2b9067915062498540a6eb54449ba5491a41227b2a2ec6c108e949d63088556a437486c9d7876f24e94f9e23f9116a7a309fc2d453cd88a218c288dc48b00b2446c993521f8a763e3a005c49520321d4c00591b6a40b025488881df01ed45e605f929522952936902856b024a29321f8c3f122f1439622693508edb125c0ba90e50ede1db27a9c24b1ea5450e05f921f2285492e82c884c995f074c2df8caea35b127c92591aca78f0574894537f88924322931c4850886498a9bbc4050076110420b84190982130c9bb875ca6e313c499650f380a643ca9a4c47722d1486624b9218a66b184c8235305887e4d9a8b2c04922c94c0e020903ca223006488845b1898a4b642d8503fa07e16c2980cf5902fe39b2969d51903e94a4630a83bf0e15006e011801b012149ee6548284a4e30ec41de81c6a4ab0ef4a3952518e2e310a91dc7150e36311291bc2a5065254c289dc03f2276106a904c14d08b20254153820724124a44141520987620ef475951a98ed6413a879c45321e545be0b19370a2d3114c9e6513982fe236c8099224a1e7133c85346178c2e08442cc50bba3be47e4415800122714196541891aa06f) (q (ReplayFast.packedGroup 6 0x1c3432a84ee8b570ea408282e487bf16ac8e743a5888a2ce210fc56f0ae63c72079c5512119021e59f8b410e2a2d0a042c087043e021427b8ab6810b02140f38087036203cc1bc837b06d20df45618ac115622aa455c8aa71556198c346831d057204241d286a50846218c55682e52bde080455f42cb8cc64cea11cc7210595065e7858f0c80270c9404382d7010a07bc1ef821f01e60de41bd836906fa0afc5c384f70a1a2dd4048819700ce01a4af8855d16c2004c1ed89d12ac9004e5c283fd07622d747bd8f631c1e3b0c7398f0d175e2dac01e823900252d765568b5d15552e36206840909a52e1e1928b8b010e0f7c03b821f01e60de41bd837d170d2dd609e8b7507f92e1e5568aa915861adc5608abb15560a440ff87212a252dce5c583d50c3618ca5b6c6cb141d087e04281e7043d2b865dc8ad88d6b1c54570421f864a06f43a68b8b010e0dec5d28b6d010e0df41bd8b9506d22e3435a80f31726198c0de874d069a0c945c38865105a087c14783fd076a2e5c38a86d6843f021c1bd80f317260df45ca8663170e21ac3db831d0e9a087c1be837b172a07f410095f117222e5c34c871516e6552a5d2cba5010e0dec1b4823515612e9e4318b86974b021c1bc837b15552e2e1d882a907f92e1e18e86a487bf079c04240f38a2a021c1ef80f3156d230e1da870c87bf021428b8087064a230c1ef815296cf010487584c52b0d0f7e0f781e70d2a0afcab283df0fa5230e5b3808682cb1b0c81a40859186143c46180f3097e0594043837906f60df4192811f170a02140a9850907da0b1c5618ac115761c8478180e11ca10216043837b06f2230c079850d14162234893888f010907b602381ec970b01340534b7788ca0ecc1da855e96e70f6c7bd4b658e9a18e2070c03d01c1230e043832516e606f4461808706f62d940b29383174d2dd61d983b119ed2dce55b808696d308b45054b6787da1f4a5b2c08706f60df428995b09673122c8d64b3784da3d7255bc37b06fa56c2498c7210e2e304a238c47108d600ca3a5cbef08262fb21ccd48b1c4507b61138ba2810b011c042919c82cb07b415f8325010e0df41b4837b06f20594af889310732521c1a6874b154e58045618ab1157a2b1455d86b5074a19ac38b86d725ea1be23a5c3b328e6155c0ca41ed810e0df41bc874d0a2a0afc1bd81652be224c41cc8509290e07b41d983b10e96187c23c85f90b322af435b8abf158a2ab41018b6883db144c498808706f20c940f682b1141512d608a80d5096a1462505c047198a02421ccc1bd03620f7480b83ed07322742498c1652be2021c1be837906f624c40de81b107ba0fb41cc954b13a31a5434d8acd1a7a21d643a8ac09263021c19288c385ae054a3a5c9310b1105960438379064a05941f582d703a250340a94745860a433a102c5672bb50596043837d06f60c940b282fd040905963a5808706fa0de459b837b064a0bf40f681650d1203cc0e88c9d02a6143427b81b107da1d14232855909a619543868acd15823fac43acabb0e422b0a3f4c72115811d2e043837902ca011c5d1447388d211cc2fc446f88c611b42fc4399959e11bc2ad40e19236468c070416583ca021c1be837905fa0c9415881ed07321a24079822702a61434864874502ca12d426947458bf212ac2ed93848e5f04540b243ada6f2092c5f34399810e0dec192837d05fa0ac4102d5b103db06f43a683fc82cb11a4231820481cb14f41d69406810f0c940b2808705fa0fd40db9421156e0c940b2808705fa0fd40db81bd01ca14ac55d40e581ca059404389d1064a0bf41fa81b107ee06dc0de942115861cbc55d86b7141503961928165010e0bf41fa867d2151021e0b280e5108e0e640f68087255e508435bcab70cce2b021ccc73f0e9507b60b280e5073207b404392af17a20eccaf889d1157658044618ab0873306f43a283fa83db021c9578ac081cb021c9578bd1076657c44e8942101ca07b41cc86b70fd22ea45b28bd3177a2f3c5e3853d17561f8a3f4c6b70732021c9578bd1076657c44e89421167221d45d787e901e303c4afe8bc890eb508404392af0d6e21d459cc6650ce22efa43ad42113a257c45e883b3010e4abc1cc86b710ea282e55896011582230e3f18ac490eb2eec338960116711fa65ec8b6717961f8c5ea46b7873203940f68087255e2f441d995f12842145c28187e90aba2d8498b8faa87330594a4b40e5810e4abcaf695f102ca27441cc86b7292e50845d28b7501ca14ac5d6823517111f8e38d88c28d6f3d4450587e317122e2c5bd8b77170e1c5435b887528491f8e3f18f5096df2b0c562871515812dae5cb8b930e362e3a5aec2911551282e192867d05be1d243a5c14307f50e6604392af2bda57c40b289d107322cdc7a89421157a079c3a587e38496386a3a5cb8917022e2c5bd8b77170e2dac33687150d6e218ca0d4399810e4abc4e88325170a1a1c16f814303ce021c9578bd1076657c40b283c5058e0fec1cc874b0a0615745b08e411ee6093c19d87e2873305941fd942113a2021c9578ba517a20ecc1cc95ed2be22eac3898b7514162d745ea8b7308462e225aec7132b322dbc5ae8b8b0a7a1d345c14b6f86b20a445b74b75971a2e541ac8b769417282c5ba8b8d06b22e525d5c6670cda2f525baca0b16ea2eac1ac8bd496eb) (ReplayFast.packedGroup 6 0x12bc5e8830f098d0a961d882a507f9309633782c924d2546239fc73f17dd0b8608382e098471d044d945f78bee42e21a2c3b9068930861b98342983f011490242ab86520aac1fb46758cf219d260ed2ff0145306e8de843a89bb19ec5f742eb8d260bac41084dc983351749404c17804e005c07b4c13a3a2030a5bcc865251916ae34882030b552d56190837907ed2d4e34c82110611257e1cc94ce92331134271905b00e62464ab7813b065a148248cc18b076a1572442c59b0b92103c0194867a7e61512250c48b18b61282111c39d03fe0c5411145d388fe34da223c2691eb5045e0a6858508b2433c04a8117209e09cc3a585d3068f43148df411788b2053404a8585068e1484489862f022e1ecc311904b0c521d2439d8273201e561486788671f22111c4af859d1d66078c0f38bf11ea6467208bc047022d219e2c28459029a02541a389130c5214843a481c902c2057c724862f02e2449c43344478b0a11640a68095068e1ecc4898623209618a429087490e76146c33d8919180209cc80790a9219e48240cd849900ee3e444af8eb303161b2c32f84cb05be22145868b53069e0c3461e8c4118762d545ec8427020e111a5a9cc1b189e5744624488596f222141a98c2b185e574460b48859842307c60e8c2316a630a46128427020e22125bcc35706ba30e46198c35183230c430185391fd9257ea7e8094868f161422c8273029a025486783470c92257a4fdc35716f1257e08c804729fa435c0c584ee868f116490494911826188c314862f13f613d439d87490e62447c8be895f0e96468c1a38fb0a3470124853474b808e435a1a3c03f08223e4404e84f50232135427786550cb20d1c2d982651ea62bd45f880a517a61ddc3b786310eb21ff402b874b1ece49147e7474ba5c210bc2148fef0c061d2a4afcc130c52257c23d8e4892bf16144af519d848e4e94b01517d829a161460989fb0e920724317862902e205840af912710ce3922893ce4904963dda88fc14d0b0a304c22c811904e642a404a90cf223d27ee22c8c130b0a046413990a9029a0254867852309624d244fd84ef223f4fd4a7e4c138232161422c8273029a025486793490d5a148c25889fb25a213ba5ffcbff182527ee86c84d28ba7161485482fd05ee0c0417f81c713f60ed4489911f0c9212c42e9511f8ab613ba489c51b12261482759c3af07723aca867c69b2a5d42a623284aa9feb50049c44f638dc60b5c12f939497cb081c5f24f0b8312070a62acb4118a72cfc3918b1c988f172c84e82132091305634d8699086530466298c550e46311a600c32f066214825ffcc1118021c545ff4c118e3a1c646084c13982a300c3918c12870b0e1407c45a58b4a572272fc6450b65352669e825f08dd1b7e12f8cba8db31b6436f8a0e9a7b1b743728a0e9a4f1a0c16f4d13819213148af87f30ff240543c5903b257d0826242844324990446088820899d30e7485b4ca5995e45f432f4b698fee2044978480b85464122114c57d04511a1e2b19332803708b45b4801b012a07c4343880a993b0d7c2984a6994da29a48754c9b8a4a11d25ebc45321912ec65eb8bb3176e1c6c5d84bd799362f5c38f8bc899371c743938bcc8b1f19ac2c74c8f99520652545c0730b86414a24dca8b093531e6aa993788ef70164975877b2065319e034845120492d9e1638b66800b092c0029378920f00fc95a4667856e0e7c81489de8263199c09889070d412fbe19688e897db0ed48464be785ae0144a3843bd877a447a442c5392812221426e4be5877a53e24efc66f06ba0b22166c2cd13be0b825efc5270aad200e1c48a5a888f1e3c3ca90711006136c22384ad0822134a5ecc107025d2216410888497ab014407e4bd38cfa4fe208dc11b25f52f46083812c868b0ddc1a24bcf891251525dec0f901fa0b5c0b54b938baa123c3ae4aff95fe2e425c3c43d00b92bfe57f8cde967303bc0a9465d816a337c32e822d008e54024cec167154d242e25f90ba8cb748b43ff464ba3ea4d048dd42ed85f20bb45c342c380b22ce215fc1b5017909ce5c982c3057e242c5c98273133a322215fc2c3172609cc12382f905da08cc15f42c3972609cc12382c1133a349c9d28c88857f196c32582c3057e07c40f980550b6509ce1398b9397222bfe3168d4084e70bdc5c9827305f22ef417b8b9304e60be472f8d4105da0be41198afe977b0054142904895ff2bfca884baf97be2f9438c87230e4a314a5d5c5670a852c0e2268c72814300dc5de80a095ff17b4ad3428b95fa2bfc38d8b0284e72e4413986291a8109ce5d58b93172209cc25482f905ee0a2c32582ed05f635246528c6711d2353c5e780590baa2bf457f871b277509ce6528bab1726352431990c918f209cc6814b5f833206fa3ddc66316be1c543dd886f28352eae5d58baf008e569c2f68d4097572e445c982f905da085c4998233276a2eaa5e7cc8f19d209d464d4bab99be35246528bab1a252f1e23d93d8977f09bc24b93e0977b426caad4bbb888a4eaa5d7c0472a21224e02f8ff4858b0afc16288929757017c248826f27c12e4e5c98d4097531c8c7c94ba588fe4f625cbc8d5172b1c744664b938c3e2e461608d26970f08cca804b85845a579a5bac16121f12dae1338b39a0324c1a55cc03729852ade586834f162d27462aa83c10232)))) (q (q (ReplayFast.packedGroup 6 0x207c7e08919007e091c98487730fee10642cf88d9097e34946908e8b0df60ab4018801d005e457c77383852592047c6e08081042e4b4c5f3481f9232091c984881f18913a2e5be8ead189256a448c4d1388d653b262fc8bd1d150ab662f8f7b101610241568fb5175a344c02e8e4c9a270074012840b087a344a62fc18318be3d22689c0912b15202e012880a99132eb47264c5f9f26060c1478c5e98b3484c7ec4bad975a3f7c231801d015609849b78c590306118c00e80ab01524fbc4574c5998b224640c1846308164dbc7bd8f4d07923e4c12e8d37297a3222645c0c90922017c8e44c899e9a376c6448eb124063c0a50dc77d14361dfa644cfd10882376a62cd3a518b209747c94c5983063d249a78183274a4dbc9f78c591ef52eb65d68f7b08c6210a5d6c183175a3d2262fc3fb18b12eb61478499175a18e24b7c69906020c1434b896e98b7118c00e80ab06fe02a25d6c183051e2eb400e9444894315c42504c4983063d225d6c3fb18b23e4a5bec40b1f99240e204840b1741060e0c1840908162df44818ba19772534a481c18308c6102c48c8fdf1c9a3f3419f8a9b087e05844818efe96fb10247da818308163f7c8608fcc8307045c6eb81830c3e3fc20c1c95f1232102c5be840b0b0a0074017802500621ccc2069049017a49740c1940b1fd613bc46a853911752df67e68f7b1fe6123c6a88d4d1d5a43dc3be87850fea4dda547d01b137529a60b092ca92bf18b47f8491988123ed2481cf931127010468948298136149caef43df88fa0f7a3d3c1db03d600ca2bac107063e1e9c35044df85e6240a20dcba1069e0d745d64415883639042d78e230806167c20a8df321d61fcca578e4b0fee204430f93891c71106e6468c890b3e16bc20a841b0aea4e342928df31c46224c0b884df0ab2158441490ea9127167c2d784151be6444c711457584be388c6f985df0dba15d487587f30ff21e2c81d88931c82149c36586fd0e06393472585d5098a01042018c8d191203247bf80df0ea615842b9856f058e123c7018e39071e24647174893abaa392c30e8e4d0aca3dfa2bacdf31c460cdc534441b882a37cc2d78e230b3e386c19d8a68882b106c70184151ada16bc711859f0bda224c7268575087a57dc220862d0c3e38bc70893b907a2257c8a98fff05e20bf49cb83f71c3605ac1248b7c92bf54fc883843318e6015c72084d5275e37922bac59f0b5e388c20a88931c9a2a3c20d8e031ada15d4316895f1c2115d6711803b0ae92a3e20d85731c05257e2d78e23082a35b401d859f08321fe481d895f13d312fc297495f8b3e16bc71184151ada00ec20d8e03112639342ba861f1c961fcc80c90f71bca026c3fc87ad202a0f4414785eb0bd2178c9e28e03191a32244af82d717aa00bc06280d108ea475c9c685271c81257e7268e1b07f61b4c5478c448aeb388c71c85750e79224e6b6803b1125106e2d78e23082a35b401d859f08363934449c6290c3a38e4afb8e4b0912519220dc4151ada050c02885e30bd217ac2f689e90b5e388c01d859f0e26106c25f8c4908321fcc3fc895f202a40ec4498e10989317b46b685af1c4610f4afb84410b0a187c71785232772280ea34929c92bf32340a184150bd635b42f185e90bda27a470d86d319121fcc3fc90192076280c2988e410ade09fc71c938d0c3e149c72590f71bca026c0c48475004a02f220dcd6d0076106c3fc903b12bd288e70890f71c9527a60288c8d19120b5c0af839501ee305c01780d1271a1b2423a495f9c361b4c299489380a2224c07c80fb018a0b5c9ce8e1a9127057c70d86d30a6215bc3168e388b6f00ec222946e882b3234644895f04fe48549c68e2f0a4e316c20a857d022e466c71c8de50b6e15bc726862b1c22121430e849f1c96224c40645b7a336379496f931a882b3224646895f18b609fc9c685270b5a464c2d78e231c06105471c847908b215e43148e4d0ae6288c5128474882b4854717859f082a37942488c5f1c05105670185270d5e48547178537191a322c6438c89259238e424292ab101e20343ce87f50ffa106420a8001000610a421584d502aa05c4084855f205e1c0c2db8e4a92bf32342d78e231912167c7208c5b12be27a425f84150fee20446248e03259250b471c4c499c8232346449495022e557c2288e39103249ca4f4c95f00c6390462d85af1c46323464489e9210252740f38227272232a418449e9991a32242cf8e03259238e4a308003090e4934a94880e92bf39040a38de512be045c22c8c491c0638bc02f809503ce27a2624c4591891257e6f28e41028e16bc4af8e390b5e388c2b190d91c5e05fc92b495f92be3ace0348451237d316e2d78c5b242a0e6423c95a098b716bc62d811721b20e6262dce41087a051c0288e0318b6079c7598de513d2015c8df4eb3887a3234644917493d3159c02891b70efa27643ce89e923ad316e21e93c0989301a4318452d9c6e37c42b284c50a593106292938c987b149c9c64c399ebe09a47444c358d2a1462619cf93049e3dea5e2cbc51ce930c612591968b4b169423e841e985f0ffc8a981f69857100c3ae4be58be21cec377486b865e2f9241dc3b3035a0fd2416c32905620f5231ec66b283a21ac432883b105a168c31e941e936326d439189b098530ecc1d88a4097a304141cf82e4861f) (q (ReplayFast.packedGroup 6 0x2041e8812f052a152c1e2810908123c8422385a108020efc30a870f0c6e15fc4228a890e4e29ba2d0c447081202041e58f83025e0a5c14a854b0b421c943e987c70ec6229a3e3c515066626a4474864525211d8e3e9812f042e102400e80250ec6142c2838093144a23e403c8db28ec7102400e802f01fa3b5445b80d91115111e04083cb08123e0c09782970a960074017844709721f4c2d087250e32276c53985070a2a03f452789851211168612f898a8a97042404084091a0a340c7ad8d3d07963e0a223c71d088e263a25cca8d0e322a22223c7230e3a17c4548430b987209d41358e6c853f0a7c7a783d11e290a7e1e583cd1e0d08761608cfc825f04242048f5b1a06341404087c7025e34f42f88f83088e0f2c4bf412f8f8e04bc23782cb01020424204829f11a211bc18582f11a06103c206821d06460cbc40482e9142226fc4bf86630e2a1c841b08a19140a3e0c1c783bb20fe1b142a58685097228044fe807712990ba639188cc825f1f1c14f8959010217b41748331064604bc3b18a8914f2275c334858d0b412116391872514d51d8e04086d30ec52026480872311d51d8e204825f1f0516862d0880916f10ba614f830b12b204242048f5b010225c410e896312ee25b43e9833307961c942c6866b12ba23744b585a10a0e21144b3876305d11f1e14f832911310a7e4ac810908123d6c6818d0501020a7c69e8f83079617c4223895512fe261c4c0923711ea3ecc4bd8603131d111e2048d031a0a34f47c1810904923d6a14fc9590812340c682810901022264487861f1f4626d44b9829f0c2a081c119919913350a7e1e2840908163e642428f5b138a3a1402f8447271e1f1c14f49b59132243c30f89b50c2a10240848f5b08163e647d1848501022714742805f088e4f84200824728d211ba4e2c025209126d62048899121e187c7d1895902123d6c6818d0501024f5c10382331336557c79083d1115d266e133840908163e642428f5b1a063414236846b081a3a1402f930727c21e0c12387cb08de0a7c9c683cb0d963e0c1a08282921f04242048f5b1a063414040801d0c6e3ecc4cd8a59121e26d41e58f8314d2097c6a48e230596265e1258bfe921f10247d98a5902123d6c48792371f060fdc82b83b3075e27140c1833b132d243e2048d031a0a11b4235801d081a29a412f8d491c464e34365836d0496243a52cc10908123d6c6818d05010211b4235840d1e420f444da83fb07fa0ebc365938d1a9126d604084091432285438b86f3140a15e47d5499b88123ecc0848f5b01022a044da8f21105a0f44135899a936b042454084091f6618dc7ad8a8314b209ac4da4a83821218dc2048f5b08163e6400e802511ea4c3c53489c71c4622f47424a81877e294252cc409004a2a041378a58950302044cd87250b0a26a253ec4471d092566207840b131a1724108895908120424012844714b341247424a0d8c2217124f6c2f120a9277e207840b14ea26344b649b78d2e1ae450749b1861a277a4c0d23711ea4f5a4b9c46d12bf20b41948b8b0c35253606c830e90173d543dcc24b1c3912e611982f5271910064d8899a843b08744bb42a388b6144c04641098c4204242048f830c5a102400e91fd1c461024205824d054604f4405845b17722602151c4090306227415188a287b7145c04642cb806200745014259a8d207c20c1cfb304ea3a12084c4091a0a0422097c12f1501042612c846d08c609cc69e85f90c4218b4018801d03064a740f882cf0816103c2e2828f004a0b2c084843d204908764b1872312e504be53e87231419042609e840b081e1714040840902122a241ed8fb31f323a1450a85d500be09d438e93ba821301dc205840f0b8a0a3c0408401145e29f44b9820107b6284439283150e3229ac10e8a8d262613e428987b9129a29644809083021206740974401851e0204331872307b62834ac6896287b709cc018802507d62e2c1ed821523e2438a165c4090816116c5dc8965145e28ac51982010595060e0408409081608b4a3482b108b62ee44fc8a2f0e4628ca09bc14301f902062048fb5175a39341398183026e12e47bd840b2b16020423684631e92375c6a98ff1080234f42fc859f186112e64af8b7d026e060c7ef8f490972375a4d0c17b235d04de5be813713420094ad249a1826e11647bd89a11ef6322400e802512323ab44f689c5011e02446a98d4f10d52466125803f123126866448137081200746848d0b246a317a48cc269232910066198400826f3f7c5d68183026e381c20490c11e4d04de7ef8183175a102400e802f123238a409b8571255637e4407814713b214bc25f8bbc92333f7c947891888033dec04081831f260fec583438586520a92156c031003a00940178732826f381cadb8e3e81032eb47268137097e091c48c93090ee61fdc9b3843d0eea40ec231852f0ac212ac48c824701024c243b987f7260a3f7a09bc137175a060c0b3888e826f007401782ad070a051c48c824726121de43ba87ad18923a2c040803f0ee61bec08f933d136e158423585671a4226842008025026e05248248c711dcd26de08f846b080200940d28a8302e2030c69089b7028e31c409b81491dcf479c5c98ddc9a43051c6e84081881624647458081087a3494690801d22ea562a40fcf7f2372067c46d40818816) (ReplayFast.packedGroup 6 0xc401282a9065613f45c583d5042a0a3c184810d119a198c2848311080241c45d34401a156110445d889510ba22da154c12f119a198c15481ff088e0fec44586bd0522100444e4447851e1af444542a98cc6111c14782a911c626bc10086bc888f0f541fd8321069a111c8428992888f0f5417883b52bc10fe62848908855f0424157850705970b2c28882e9918a22cc20988b6855f07ec12c8223055e0ba45398b330a1614ac52742e9865a0f5441688b3076a102400e80250816145c0468bef08b61914313870a855f07ec1968259059610f41fc82e9105a0aba174c2cb04e61a540fd825904460424236846b1292276c33d82e916d90abe0fd8259006200741ea82af03e90fe60fd825904460fe4163843d05960424018801d0cf6252441681f687f32fbc0fd431183fe08044d7425983f60c4412c42ad8446235212cc3f9044611ac206840b04b20bfc17b83b507660ebc15c83dd14e627d44a9855b0cfa13bc4ed8a6106ae487a12cc44707f20cb41fb801d005e09641bf8b55121e0dfc1fc87c7055a14ac48e425987f211bc1bd825888df0fe4223846f0fa60e52237c2eb04b1111e1fc8031003a0b2c15782b103e907ee0fd88ae87f307ec45788cd01021c841cfc2ad062306ec44742eb875e0c841b483f68447088c46880810e2a2332174c321075e0da41fc42b988da11ac18083af16d9088e04082b90446145c288850b120a13fc53787d3149629744eb8539020e0364188883f104615cc3cc422385960ae41118a3285730b2c13982b90de2020438b82e914c6141c17585150596273c2888507003a00bc07e8507148623f406c8a27081613ec52a839f13be109c770439f803a009410b809321450ba6040871705960ae419686f108da11ac2318409003a00bc17485170a22142c47c84ff0fa628fc5298557139603f406c8ef30de614fc8458efd128e24942fc8621294d0ba6040871705720ba41cf84dd147d0e7e13982b90de2141c1758507003a0b2c018839f12ce0ac40fc891d03764fba1cfc031003a547a174c0810e2e042420982e914490bae34a846d08d6007401785150cfa283c36583af06d245c407c8bd285d3042420984bf059609cc34a80810812007401785150fa623bc4e180fd01b21b4c8458d491d990ae637881fb021202044a6850713fa0b2c2888a09082627e20fdc10901020f140fd86f10e32253425c85110a0e0b2c5198a4b082629e20fdc1fb11a1088e3e98a79021200c400e8413149619ec35681f683f7020439282e9044607ec22392910c8a1ab449e41fb84460ba40848507059614442e6894909f60efc30a929126261c3c32286af0d8a14dc28a86ad03f625041cf82eb12ce291c4798a3b05722792175c41312da29d447e8a5513d60ae618a8201020e109c15c82ea83f7259450e8a2711de28844f08a2b062a080433681070d2612bc15c839b03f5088e174810908de199c28389590446144416589488447042427d854f2626255435785150a220b2c2fd822312ca28745138a2113c2184433684af0572330451542238c22257420989ab12da29d447e8a55044627aa4aec9a312ce291c4798a3b13ca088e14a869100f2041c1114959821251a4288894912aa19143564949946e29ec2098a4e8ccf02043928109081e102c22389a913a20e745298693127a51a43e986ad131a298c4e5867b14ce0adc1868a3f0406104c512851711f2041c9ae446f85d20204392846f1352251c333893d927a298c165c9590595088e15c8222927b167c018801d2b11199e1ce80810e4a0424207840b28d21f4c356898d14c6272c33d8a67056e0c3451f86910406104c512851712d623e2237c2e9078a0424207840b0a222574123835f059611bc28389630fa6263428a89491f220e3c3338413268e293c2bc83ba8ccf267c49e8a2b138623bc3488203061a04143334949948626ac4a48a75139e23f41ce869104060adc186896ba50a0414814496392ba091c17482cb08de0d7c28883c50212118c00e8025081614543e985070126258c7c8838f12d6104ca558a4f26da0eea4b5c35f12ca267c4e183151849258e521894911fa273c0ce82cc92bb0ba428888b30a0e042444e88b7082623144acc5ed108925064a48413128116ae18b840f08162f442d581ff1192263444c437386e6401a4aac3c128690ba61748080929b111c50c8a150e2e2812487d41501fd237646e908e897312e4391871d152123ae34b86b904e6283a422c40f0812211212cc031003a09640fc48dd91ba29cc38e8a6a91bb1c9c38f8a8c908b19e42d948098cee29223e3c67b17191d8e9d18f5c8b43118c00e8c5b01560abc1fd43b187620a0a166c1050599153e2a783ba88030dfc447412f881e102c5064109821210247d841098b42187c200812f042e0424204801d004a102c3e3876307f51f1e0408409080220241d885a11a0634140978217021234f4468861511aa1c54466832d0f8e0ff2404c109081200948248a7d11451f1e204801d004a102c3b1d141174116863b185a108123ecc3e38e8504de228a3e3c02520921d8e20484010b4204241d8828505e227b41fe8c571c46092c12f889c857f009415f45cd881e102c30985cc8803100445745a1821210247ad454b840242aa200c109081210047ad4447888e2a4438f8a6e888f1c9438c8a728803))) (q (ReplayFast.packedGroup 6 0x7ee44782a303f64254072428981de0a22151c1fb01ca1d0c2d042898d022e320fdc1ad037603941c181fb08d61d0c45b839f112a44ac8ae86bf0d72229c4d988ab11aa156c44e853d06aa3e3a0fdc1fb01ca0a8c14485fb01ca1ae434b840f081a09cc308865f119219fc33b8683118a2334453885b09b24a32151c8d501ca103c20482a30cfe57ca151c4bf05620afc460810903f6085c204801d004a102c17484a905450b2e1658108857f0204072871b06222332158c74301c9085629c83f483f712fc44c81fb01ca0a2446a82b10e86400c10a808102122334174871b118212a431b41fb91320394207840b04e626343a1900312e6020446682bf03f626da15fc8d527ae1c6c4c882bf118108562f4863283f70394341867f0062007447a838103f104be332831281cb07ec00e802501ca0234048850d116e234429581fb01ca0074012808d0122144c46040e5842a11b409781fb07b600c400e8025005e226446883ab11461734464831f0e8e1cc43a488450e66235445788c5052e0c5444e80e51106212c42d85fb06c20d4c1b9888e86c30394440879306c2223a072c0e50aea50221b0c52b116e1f1c06b80f507ae229a18fc88f03f62264097846d11a20eac4518361115e0a5c44e8713119a198c18e86a110c624541ed8025063e230439a88d50d620e8437b85fb06d60d4c1b9c8ab184202f4143436b91821cd446a87130cc60c7435086b123fe219218fc1fb113204bc23688d10756228c1b088af052e22741ed8561126a1d3c1b583730ac222bc46688ab073614ac85b831f241622dc0cd879905e22ce21b5c34d06a6401c45543618e262334468866303f6226418e86a110c624541ed8031003a009401787370e9a235439980e5112a14e49fd88ab06d622742e2834d06c2223c41d8321114d1716842852b114e22dc8ae888e86d7118c00e836a87571c4c018801d004a00bc14a88af0e6e1d343a488d50e6623341d5831d0cc61a84431891501ca501c2bac53911290dae1b58c212bf511b610a862912050f66220846c825f07ec1ed840f0812102c44c88d1025e240c31185c5119208042ba8f651eb6369c22088b3095222bc097871316c62334398851711aa1e641ec457583f62264464820111a204bc389874916c6233229cc5370a7215d445d446d887e368a213c66906250fd629e8894863f009439f41fb83f6234211cd3d902d107ee09782390b0607ea146c2f3269507ee2318239095611640fd86bd047204bc31483db025e1c4c207840b131a2324457888b06521d2439b823307ea233446a8207063e1a843588427114507ee2318239095600c400e8025005e11b409783c5047218a41fa840f0816263414688a703ce07ea146c12f0e260c344d8879310ca0a3235ec463047212ac018801d004a00bc362873286270c4c990920e8aeb1034205853f823213ba213c87d0ea90fd620784090cc2198c33585b314ed0a3635088cc84730fd411c828d0de204bc018801d004a00bc213874f08db1ccc28586bc884f0a3411c88af07420fd4477888b0812102c22d8077025e1c4c1ed846d08c61d1c27c8505119a22ec45b8663283215d443180d9122a229c94381df03ce17ec2fc863487eb0a34207840b131a09cc378846d08120074012840b119222cc481808f07ea109c435861b1146180c12c8fb2884f2324378840d004a102c44a8d13022222ec213853f1f850fd6205869b1176109c68a4239851a1ac4378812f0e26103c205898d04e611ac018801d004a00bc19487490e9a08e4481808f1192233439986630d3e218c48a80e50eaa2254451925510d622ec2ab85391a7508e6097874d0e920ca414686b10e26103c205898d04e60f6c2048031003a0094017845b11de01dc46488cd0e66222c18f823910c621b448a908301ca1d5444a88a30766495445d853917b24fec0cd88ab07ea0db444747558c064a62146c12f0eaa238c097828d11aa1cd43cc88af033600c400e8025005e1ccc0d08d75112923be204840b11dd1e66018801d004a00bc3cc48ef8116116a146c8e311aa04bc398828d119a22bc4518ce906be0d7444e81df114d238e1ed80252092081c33e88d48f3322bc39981a311151d5639b88d48e7f49ec14341fb83f61c4c46888c9119a231445786630632163435093290b450f6e1ed88d1025e1c3e317822d12050f6e468812f0e1e23341ed862f12050f6e00e802507b51c3e468812f0cc6152e44c828f081e102c312862f0b8a240c46480770a950f6e1ed80908d8b143435ec52b116d19f61df95e08ccf00ec99e454f881a326a27ec4051725004e042801282cb1a5c0b244dd8902247a25cc069086911be09e8daa888f0d7ca6f4401807e1062072c71701c90fe61c58c22862319dc39f42e788aa468a144c3b5051104be366812e857300ec9a142af80da28c2156c4030ea90aa6244959a854b124c9954259a9de3f72111c1432a690856468812f81020abc0978031003a009401788cd0e421cca097c12f0a26088c46a81fb04b204bc41684a908120074012840b05cd04be15781fb04b2088c084846d081e102c139812f06520ac4416898d054a0ff45468a8513720ecc1d782b90d1a198c101895313ea08544a4868913b60c4c67683f8842b0ac419485ad16e504be15781fb04b20ab444c88b3025e0ed434b82730212) (q (ReplayFast.packedGroup 6 0x10fc02d803b24c6511c03f812708311bde21f8c608dc7006491c4231897e10f411846e1a032483236dc3c921211b664918f508daf0e141fe83b314811b1667981752382536a35ed035075508c63668230847f08fc79646a588ae012435246bb849a028a352c4cf028e22e404a911103ce03f234ec5c50a51007600e87a68d1b00744144689803a3062342c01d22390ef600e83bc8237007408d4619803a1862334c01d193d077600e81dc8c1b0074a6c45cd803a24fa2e2c01d0d7516f600e860c88eb007480243ab803a11d2075c01d01d5078600e81e080670074019423f847e0eac6cc845721923d122d5c80d2711168622b90c8874300742fc86bb074115d61e0853d8aa60b2a207c047272e008c0a3808c847f3c8411f840f0a79152e13387bc8a7b00fc21f84852a863c3a29cc02329c9103e21f8969081d08fe11f8e0289b3166c30d44638f4a30aa0adc26902b508fe207823f008647f47a2423f9e8a3cb4787840f0086511426c846282b70cec0bf919f0efa1e743df823f02b5118e2318e648a273fdc40644d984d245443be879d0f7e3c64124833b09b113ee2ea826b04924fc422f800d21f513669ce823f801a08fa236cbcf0da615bc041446ba232055a231c46308fe4f6423190f902d2118c23f912f081d118e24c840f20b2492c791442b8d920d22209d0591e89103e1d58d98881b12ec9c643f58baa0cec3d284fc87570eac20583f507563cb442f88110df6203480c8c930d22121422184991c06332c7a38037248607344958e64881718847a244098ac61a8a1fcd1e318250fd67a283ab07b7120442143d9a41a48b43be43d7a8ca48c495243ab87563d121e9d07528c90eae7878f2d20b20eac01b8e028757121422195431c050e960e981f8874307d40f981d30d12197a15ec5d504d6433215dc2bb057a1d42105c20b0fad0e7e0bf8495235d0dd634490a486e71a14730436b9eb209b473943618e321c745a5434587b23d842228da0863f017c24891c9000646ca18cc4d50f650c4e2b592ac855342f415442e996262c6438d8b1485c30d5c56142138ca6397a107c01d041e084c01942cb803a4234a2e870c857f113499640e586ba039215bc0ff0a1a03da158c69b18690a8e24285bd249210aa144c03b074907ee73e81631cb104c6a1d8111abaa2032084c2f506020fda072c66f136221ec36b40d98baa52a2040cf8d087e3e1a018c031088210fc6e340319b7a11147de402585260f4c7fc401d82220094018801d116e09cc0728681136e0c7c0888b97010100c628382ca803b12fc0888109003a0094018851501b20ba2018c01d004a00c427d813101b212fc18f811102120204462894908261c74517413182220094072840d08161ae44ba40d9863e04440408b9501ca19fc1584031803a12fc08880250596147a00ec31f004a144427c8513003a0c5c18c8900803b039400e80310cfe2312018c31f02220204072840f081200c438e95f314ed00c613980e5136e04c453d401d8ce20c7c01280e503f6007406c88d712020fe435288df10ca1e4c7fc401d83f6035c2cf802501ca00c400e828913a624b41fc83891a4e0c8c0fa42898222020418f871d0222039446a888f114e1ae440141fb84e603940fd88cd05120d844db42898222020418f871d11a908561c389b283f72334338831f0222020401280e50d4a2194436879321063fe4473834d079a07ec49083f9130507ee08880e505c226cc46f413181ca103cafa4111804a1d04072402f8d2a419a012c0e5003a118c08880ab01520e2c0fd846b00621034012802f081622bc39985f117ca0c5446687130e561a3409888a7042a0adc90786bf068a0dd44318be3112a156c4519071116e508c2d588bb11161404434413182220394231801d015202ac18a872b11aa07ec457838b17ca233438985f1006200bc01287330d0649f41b986ed111622dc357836b283104460728111026219dc15f873b010104c6018802f003a009439981fb115e0a3c072840f0812233439380810262229c341862b0b66231438786650a9504c60fd88af119a0c6439380e5241e21bc52b9001107222544558345111d044615180810626223c072840f08161cec395831f073e26341d081fb01ca11ac2068025042a0d140e3855b0512044446688d5112a22dc09888ba842b00c400e8025005e1ccc46688d51156085468c88a6874307ec072927d038e079c1a28031003a00940178733119a23544558215118a19943f1439f873e03942078409006200741d086832be607d21d0c39f28f504c618c8130873f0394447838b21410dce07a8b8c86d70e844318915042a1be2151c1fb06d622bc15188c086d7039433b82be862b0e2c4d9431386260c5415fc2bf11810c56040831501ca1cec46643158626039418a808106d609cc1b9840f081a1b8c66986da86e70c4c18a808106d609cc0728373113a4284072437386e6331c36c8f1086e7092c63b86d91e890c5634e831486d7039444781fb0f320a2493e88c1115e1c4c0728319034222dc4539315112a21941a2879311560d3ca08431381ca19dc18988cd118202040fd8727115d0c4e447831301ca0d8634188a686270394370816f0cee233406b87130cc20c4a18fc1fb115d0c560fd80e511d6237215fc1fb115e039438f82b191d62352151c7271199) (ReplayFast.packedGroup 6 0x1fc11f88030f2600f404f8771101e3d6c40a93890f163a123c9c42500fe08fc4018061080a3afc2ea88bd0f26395c8cd8ed280ff018403f891b0ee2203c2b88cf880ff0184242807f100a3afa3cac8690f2a08b4212884b2bce08fa425c795027a217c4258ea884f304f413c486980c21e5409e885f04f309e47d8485f8b42188403090c11f65216609e9577087e3a12425c31f00c1211680d93788f2b1e542d08f77102a1e542d08f77108a1e542d08fee908b1e542d082c100c212142128d451d52557c402823e907749ec8244817aabe193440b48398bf2091c60e482982be1b7c16b813f2a49205eaaf86192336193c294479992323dda3cac8030f321e5240ac8bd00c11e6603088bd1eb51e562128799047e20547d98061090a10fc7bc879504961ce240ac2c110063414aaf8e8490074304030479980c2121403f88051eb501fe9478061884a01fc0cd80608d271c0c438423182e208c414e468f8d1e1a4c93c470fa19214148aa45dfa27a1c0c5ef407f80fe177c310879880ff06a403f8e110bbe06a472481a9090a454480c880d28aa1874726407f83523924160870f1006177c2fd81a900fe388a409c6dd072d200e38781a91bca177c8aa84cd099211f42d781a9191a110c0d48c930b6a177425f865f0d1a1cfe3438e408e1f1c3c0d4873f1bc91d3616b815f25d203ec01684bf10b21b7a39fc5df084a08fc0d48c8d2abd177e39f874d03520f646f24415882a3312093c5df024d17762ee86fe8e9b1d340d48e4b08861754242840524a64c8a3a6c425047e06a43a6952d0e1d1d362b181a90e99083e10788848fc711f451c47e19ae204f46f447d78b0e496a3e3c14d22c91ede1478aff24cd10be349842e8f4f3aa49338fe68f4735547d54799835239223caceab2336158c7f44793a3da16aa3c5d19b1f551d5696b8522800b1dc43df80048e8715c4956473f8352392a387cd6d03531c3c0d4843f0e8d1c3e04e84250e1e06a421e84430e6b43246e9470f8daa018237bc9611d09173e2b1808327111646a1d8f728a272cdc73b43f388b60d0c39f43db8c8a14a20d4c1a9289e0fca12ec46f1af106a604e842500c20f6c12e939903523b5c06484850a264bf21edc3db07e5144e3ce859087e70fcc12e809d090a101421280610b9e3ddc7ad851325f9173e82c85ce8dab414422b95e703c6214a2e7c0c91f620b045ba8f9104924e7419d83f50f461e843f2878110260d948a8943b1d5235147f78ff11fce06242c380bf252a04ec9b0451393b21f6c2e785128bc30584ae04591a73a3e42289d1550b5e12fc8a384dc87e706a41ebd0591df50f4e289943a84bb0274212825d00c10e662ed81730bf20eac1c486e50a4a2b440fc40a980861204a22816901510d8e662914084bb41641b1804122be131406488930fe61fe47c890150f1640ec0b0825d14da037c9b9853286c706a477d422191264c0c1f983eb1f25055e0ab877c8403224c7a841a9813a109402581a9087a01840ae8201027e307c0534201887a12642128889177106a60d4809d084a018463a8a9f1f6106a6110849903520804151c84d1d5108860d48201013a1094030813f278e08842b08ea702e2489480c880d294108860ae849924ae05c47538b65037d08060d4809d084a120454d8060835302742128061278e080424c8dd30c6a3ddc2fd819b03510806212809d18ea01820d4c485093e20343fe92a71926204437d880f0fea00eca2493a9020e086c1e941278a4e0eaa03fc3d7192501863aa812700fe018422b812da1923922030c07f047e1d54093849907320184630957680c3388c955880d2032384403091511bc90186708849904da105403192ab101e2764adb8df300ee15c40a380611c36097c16b89e914c9018695588170f5e20543e595b70ae2272412483c9035205c408280c304ce0a6418d812d0f2a1edc110806104020a8a104c25f28d901fe3aa81270bf608fc6b6805b0412204437d8acb1be601fc71187931c9108c61338a4083f74f448a44127847e049c39a823f024e416437b8fb082e7149c2f083aa824f121411f8591024e3aa42ed85af2192455411884dc824f164411f85710bf63aa474291a72b6e4aac03f81fb101e205c3cc89d90fc21ebc96385311cea092419d870f139205cc36a83c9253e0d8a03fd2ab10221bec40687fd101e1fd421f857100b6049c01d936b288e106403f84c32a2d164611f80af0ae212143a1944f0f4e35147bb85911ba6018c8a145919a8634fc23f8571090a1014221805b0412203c4068811102e1ff437d87af288e4a9c5658efb1a6e3e444e48249079216423d3d0c922aa10f425f849a8e8712643a187a5a4961d1a3a1c23f0ae217ec242849917724934407880d10221fd43fe86fb0f4a18847d887431ba51e9682c84990bb309b47d845918fc227643ed852f02ee27542c885d9095e19b4a914799847e12646bf8bb918c11e4e20a95ac8eab08fc2b887550e9b1d34725474389321d0c1364755847e15c43a4874daa4e33e23a4d0591fdd0f5e01d8443090a4ea410083d68e8f41647d84743851e049a3a0c13d1c21055e3ce81568e7f0cec588473b84da3aa21e6c6db1ef60f347a84307860e0c040c895448e6f47e47f347358ae231849a08cf323ee14ba395c6ef0da62d02387c3c903511be62ec87da824f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee41d9818b03e607dc2f8802d2afa1cfc07b8f8d0366143c4aa4549a946176c310805112d625a430e827320d225d40fc81f70be617c482b85490d5a050c3b2c4d101f51526a51819b0c3a250c4bb81990eca47142a9854912c525de139806f2512184c435843b01f613c40e44975805a43524b9cc11242e314438c8c4292e31a6ca5f496d92c63e4a4b5d4cd12dd25a630e862102d60fec55983cd1e1e3c641e58f4891af162446b8b1d052e2bb24b3c273251202fc309947492cb3d0c7ef4963ab26519a4b0cb1d15fa0a4c576484f8ae2213a4aec95d1f252426037890918e5223e4478f8c92bb375c7da8e4d00761ef24acc0bf229525567c78f930ad232c2447ce39111e3e8a39fcac7156e0d4c1ae8b048d0f1cfca2886871f5522167088f5b110a39d24a9c143037d250e4a18f92929b28b40fb494989e2251e28284349287106c5ce8b9b173e042c5cc49419c7e3bc48d28fa8875b0eb471b493f89964e3249ed1bd087a4f9249ad1d308692476a718b8913f62dea487c90f1b5516e602885b900a24ba494b80ff09ee0adc21a4447923a2fc42238c2d06aa30da496c50520b50b0e161876e9247248c8d58faf1db610262438408924b39346eb8a971f69248e7238e291ae600eca3744318862148a48fc563123d24868998308923f15bc77c8e47234a3eba48ec3c5184e2fc248ace0123563c7a487c4451f052426279843a920b13fc21d4903824a01648e14901898a3b1247ec06f18e613e421d48f983161c1c2ae48f38e2a573a477c3c124ed23b60af92a891d74c6473a48e78c264a22471c48728b6127246fc059073d23762aa843a91af162456d48d582be4aea2d2c9a70892005400f85a485730ae487048d180b22682466c17f0ac6446a464cc8f0179231621e943a918355a4a1d48bb8ac6478245cc175092a159ca7a86518f561ea43ce8650916f406413492f29167114421a48af88a24eca455d2151d05229e03493cc914715cc0ba90b0913b0f34559489984d227ba44ac24f1941223e7ef8ca11fa5222e74d8fd302fe555a442d59f1ee5220e8d08edc910305b4446487d890e122c747487b84d20d9619d83648267014416b815f02664b9a437c56525651f7e0a692bc86cb09241b295610fbd21b632a80d490d300fc3de476b8ed6071a42fc43d2201212e12f9478902b171452d443f887e40f2100c2011ca90e86248805f07411f960a185c082b709240ad46cf8ae61b3c29846dfa2da4de22e0c25f081e00b465d44858316285a235c3d10ae6069a1d6c5651c7d0e860ba846a846308c403086211ed908c682c8231117a17021b3c8ff12850a7605187770eea1f2c3d6829c846f097c11b429d87a20a7487781a6846f0b5c5324231890a018430e8fdf1d3634ac11b843d04e610948648367177200fcaaf824b26f21ddc3ba87cb0f5a08c21b3c237087a18742428061084a43245dc8e811f52011c4b08f1d102a087c1e887c504ce1dd44258a40846f18741398485051e018474d8fdf06ce34acadc85a122aa08dc77584bf04be246c1d08f8c86cf018430e85fb084a3e8c01f85931dd60d9c6e2845b00b6092c9bc88d90142465c3b78773097e130c10c859f0ffa1bec65e8ffb0cce1f4ca73842c86cf01847d185931dd6051c1b342319e6e15cc1e88231034d0d9e03180611f46164c775803f0c3a3f7c6958273084a557c42f8f370b3e092c3e283d111b21ddc36f83ad097e1f947c68217263e1b4c163836687431dd43699582846f11f404d85af0bb617e42e291550992015489e823707411d360a1874c90c3195432284d2902b20547d4418d831e06340f691e329fa51e242fd4931f523c7410f88150f8a0f4413387750186212e3d68a34902b355c78e47eb97fe0a5c625925118991b8606885288d77574c1d544858d763aa435d861f09091aee03086e1102a1aec3f58e49009611ec9ee9011259634dc42f48158dc2205431387ea902b1b843f58e4908f620549ec884b20a243e49a4885f8c464fbc3778ff11f223c6c835484b88f64f647c88fb11ba63bec2208892902b52449a7880388f608e23f5c0611fb51e5622d8ae08f2708bc0ec83bc8dbf187412f85db0dbe08242cd895f15d11b8682c86e08f171a042e286e88def00cc371c4bb01a91b8630f85c08d7739249b78fda8b83018471c459d8c321a34620448580c23a6a11bc28d11fe074c2ce85c12a2a07e203fce3b0c3a38fa030c06110c21aec11b843d219201fa11bc237101e4bba11bc061090a10143ce87710fb6027c051823702b3000c0ac407f80fe374a35dc06110c2200c03f8db2881f0b5c0af92e884f30d0436541a9887a10fc37b407f881e09e403f822d008e06a422b84cf028e44043718bbc80ff103c09e807f0f2a018477d8ea9007a027c370876e84f3018403f8279081f01fc3ca8061090a10143f58f7680ff01fc21e90c90f2608b403081a9084a2164880831f047d01fe2d0879304aa01fc3c5840f0f2601840d488591f06489c3b886ba881f08b420747938b421e4a3f5c5d50496462c0514793893210943c9843d087e1fac0238061090a109412588bd287a1bdc11f47938f2a0184242880303063d6a3c5c96900c1060e12588ec80ff1e542fd807f0b4204f403081a910b21e2c860803d013e1dbc80c8183203d1e2e8608ed480ff16843ca8061084a) (ReplayFast.packedGroup 6 0x1c5456242e1820203cc02388870c3a03cc08088810be6223c8e285f100d2011c31082e103c20f6c4bb897ba1ae0fea4bbc36106b90f6e25d86ad242a0f6a4bac047045e0c94046496d80d2011c0ef9130910f435c0b742e18ebe03ce080816d0c420b8447f81011102221c2f791c50c3a17c42e28a5b252e03cc479905706b70d6c4b4cab315821c74562435b9f262acc557835b1555221e080816d110d25767c98199113b2ba4ab58af2812f3e4c04b8c530b9d221e310861d05c223cc82b835d06c2401c44e895286bb3e4c4438ab31586077c1ae8aae92430d8439f8f9291e722a48bf84ff1515221e7c986eb95662b0c1af8aaa85c3188408088810c3a218c1708887102a1bac54381b1292e39a41da83af11e51bae080816d0dd5221e5e985030a2e4c9421a485b96262c741a98b408dd7040437581f317a623f2375c2e10c42040430e8863033617cc37581c50a2a22344a9842b23891bae0d98ab315862aec42d87251f250b86080888705c217c492f42e1820205b444386210202187443186eb03821584440895d03e62abc12385f3238a10ac55882e10e1e24824aecbd306420bac1fb83b511e51bae310861d07660fdc190832d03e64c9437585f3238a448407988f292ab3e4c04b8086910f04040b688869293252456f492192423e3245acae90e462bca443c1010c3a221c4408814910f1884080861d10c607240df88b517a6221c47ecab315522af45618ac115561c8c31e48b58c42040430e8863039206fc0f98887848e15845598ac310b63e349bf892090c70fec0b78ab3111a0f3478c881515860d745578bd315821c8c7a448158be217bc40a81f290b722342ed835306be2ac455591210be64cba3afc069008e44c22e7cf8d0b9e3e3a343c6871f191a8600b802903e919962518f8c8a9312dc259851c859b2fd45a88c09059a2f6a20dc11500650c765db8bb50e2a2eca14ac06f2092184c47e41859f6a11146eb413788362e645cf8353173504064b481430c3a04dc3e982d305ba18840c285f10bde296c35c85c500520404453905711361d7c0cc41858c3a04dc3e982d305ba25a413980510c4232bc2ed854901ce03d418e82950cca17e4239948721da08cc0fa896b0a3a072c0c283f7192232920c2c96b22f2071c0c294170782221a332c051026e1524073831d052a03d44b4861d0fa60b4c13986210bb625ac33291bd24e21f0c1da86a08f8749c40e383c10d4310c430d466583b6007439988b50a56233a18ec069011a075c0ef847300650a564b4857d12d215249c58621037606bc09b80f522aa039c30e87d305a6066c139805101ae176c3e1801f00e608cc662896b048e17cc8de91c50856255414a83610786099c4ae4295885624242fd86150c220a543698b4716922c04332820384063fea14acf7b052a573c58b42958cc6252418e86a110c642cc14a8b1f10b62c8214ac29506a62bda4a4cad502162b5a484cb1516960d4c59147c38c3a1f4c45786110f8600cc0e58887910e0d86a338361196a2c8a443cf7b033224223e1c891119622d4443875f13c5152645386210c3a25a409b82d30f8615244a447c3838246440e4454985a60b741398051195e176c2a48021003e01cc07c8233198a25ac2f991c502e61f0a2a4c61d04e632bc2ed8971030a25c413981bf0a920bac4a6865e929304dc169862112da252403982331989252645785c3046625248bb496d8c3a04dc3e982d304e6014431085db0be625ac4b68021003e46f407c91c5099614a4215870511e525b609b861d0fa625a431088af0c2225b40df82eb11e51ad656f86b515b923ce5588ac1158623cc562496d83360d0c0da895395622b04561810b156522be21d84f920a5223e30888ae830b0d0c0c58185129a0c2432f84e922fd1eee5b88bcb17922f343dd8b8e8f170f04165454989d2149421d86110abd04de453813683333dec1248f92826f25a43108549033223fc9928137036e4c7c6558621033223fc0f989690a9204dc1da861d11ca06b42f8888f09c623e209bc621033223fc992861d12d201442a481f703e617cc2f88029238a10ac4b6813701de071c1e08cab12a504de02881f7005a04da0ccc9690c42187483481990f16415c0a181c712da4a5c4a48a6492db091c2f8873f12ab3e342b091cb1241253629394fe9243243c251880f0ee2028c70d478b833225a42a480510bb618844b5861d04e607cc0fb93250be617c4016802903a24714826931f0f1623941fb832d01e654dc447c1f3048e248404391cb0ade223a490c90d00a207dc0e581f3048e3dec484cead2b9e42b47f5412f96762cfc0978b0a81e71844079843a8f17071c2838335124106664b4854920d218840d781ad03562534146890903321e2c45484e322fd1e2e30e805112aa4a5c0fc8a65005223744a985ef0f15237630888dc92ab18742ed85f30be2254c39f85531f261e5c99749098a9225a40d581ad035e1874310806f209202fc3098615115225544848a6492ab17c44a9c73f12d925360d581ad035e0144834861d03e607dc992931f0be617c401491c50e7e3e4c29e8cab12c51526310805112d2152447f894c92872cbc38a8b3281e303c456145498a92176c310805112d625a430e8273128607dc82b89529287014401681d128b115264b4861d00a218842a488ff0782)) (q (ReplayFast.packedGroup 6 0x4be232917b198a251c25e40d58fa61ab40f9407f830a3f7a01ac12f08d2025c12f8caf0bb609cc31085eb006a0b64167807f12d60da430a8611076a035460d91bd03ae079420d44238fd22b0a1b4c5db0c42025c01a807f06d225ac1bd861d0fa60b3c16c85eb04e6119412f8caf098e1b2c8bd8cc50cbe108c2c481bd07ba06d445784ed27c5108e13984ad17162aa45558ac315822af4556866b084512b61a685fb07ba25642568ac3158a2af4558866b074d12b635a808707b613848bf828305170a2c148893115e501fe01a8097059e0b642f5862104e604bc12f8caf00fe1a5c30a861101aa079447f82330e5e306a0dcc8b515e1056657e80f395da08d458940d58d2e3314837843b09ce138418487050cbd01fe30e80350fa6025c16785eb0c4209cc12f85db098e45ec662897100fe162445785c30c2623f41b781b9035e44cc1e1830880ff17ac04b825f0bb609cc3108035059e131c662861d0fa604bc23e8481066e3dec0ac88d701aa03cc03f4159812e097c310861d006a1f4c2ed8273059e131c2f58cc512e204bc23e848102b110de1dc94f0866f2ffc4b98baf07b61fac14b92170e42313a0acc27322f2258c17f858b030a10dc407877102b2531c87085631c8d056656d8b1d15da2d0431e8b3e806b17ac310861d04e604bc240809704be0d3494b81f312e2085c47f88f302b20ca4119893d03a245fc545820703f213e401a904906a20cdc2c594c7086e4eac40791db1bd50cde1ed856f075a103444541598bd6025c12f81f30c3a0e3c19b83bb02b2176c13986210bd6025c12f81f30c3a0e3c1dd84c7072e04bc24084ad02cd01fe21e8185086a01fc79e8fd92b8a3a82263c8ff051a08cc80582070c35056630e862111e604bc23e84810ac20a541b0858b030a128c407879d02b2131a2c5cef11b923f648098ea0895b025c12f861d0c4217ac0f988f3252e04bc8d490490c2631cc21e848108fa097c1c783bb03e623fc1a586af066e12b42c58b1d161603945a0458b9ef6162c03f8ef1081a2fda2c5d4c7086e203c3b884c721c200ec7144437886e127c2438ef90b26391a263c7710f3a027c5368df8895b2ffc4b983db086315bc206c24b07590f6e2b2856f1ed50d660b38392832f15c40cb4357955e41ec560435587d651da0ccd1bd126904be23e8481012e097c2ed80d705ae06640af82730c3a18842f585ef0b12082465d929712d623cc14688ff03a223241848329071e0eec4b1812f1e860eb47ec8fa92b3e3a821a8cb3f0faa2c2a0ccc09705ae097c0cc8395072e0ebc31085eb041232ec1a5828d065207446944199812e0b5c12f85f50b71025e82c809682131854667908c81ab3d0c79e8ef118b23ea204bc62101aa025c023819909721d2c2f485ed0c3a0fec75991eb02110ba60348971008e442c019840d23890b8e03484510a4610d4258911483bb47c40348971008e024c21a81d9023653f20ccc8a7012d042630e888f12b9025e06a85ad0c4218742f685eb0bd2025c0b681090cea415c8528881238a10ac48e8f511f262d745618ac10c2a0f6a084c09701aa17a42f6861d02122f4c375410b813601bc37b86188213025c06a85e90bd617b430e86211102471421584471ea23e4c5598aab07a20a5c4a994691551025e30e8621012e0424310861d012e0fec82b80d50cea17a42f585ed04e6176c08588e506b606dc0cc82d301ea0fdca9883b50c360b7c21881dc85bf226c17188970522227a0ccc05103e203f4014893f238a1b240b986c312aa0d5c0cc82e906aa0d64586410ba0ae039c16982eb2a622f045ae8f5081cf006449140978c42176c4b5862101aa250406b85e90bda18740b5809705a603b407380f50fa6042c456889b119e232c391819882171884139861d0fa603540cd85eb0bd217b42d7859f0462176c8e281dd085646f416f87050e0e1f0c3788611271a158425684b7086610f426389090216162c5928351162d162e1ac835f161d131e7c68f8f0b9e1a1c47192790cda217440e858b098e46ac2db8d62812f03542f582730c4217a42f6861d012e009c06891c5271a1b0c4b6409781aa17ac2f485ed0bb6025c223889d08564cbc83e88ac812f035402885e90bda18747c98097005242640f88967a8d2232a04bc621128205ac0cd80d500a217a42f585ed0c3a09cc2d68caf238a025c01181f111fe51a421582df02ca423204bc0d50bd647144a0816b033618842f485ed0c3a16b4657842b012e23a465589fe812f09cc16f861102ca414c21d84f9012d250606a85e90c3a250434a869706c2354a4a0c0d50bd217ac2f6861d04e618844b3802701a247149c686c3128225b600c946912b9259e06a85e90bda1874310892312831f4c375c6eb15862acc5d48ac09247014407f82b725d22a2c83181f100464422443c923128113b6276811c86af2bcc572835715cd0d6e073801885ff25040c2892285c306144a04019803253ca080cab115560d4455940f3817a32a44b340d581e6011c30e81010c420b844b6888701a90b7e1b08f9303322424085cae915e6042c57340d580d225d416f86491a4e2f4c44080470ebe075c01980d5022a2aac17f843b03320fdc308836085c3040407980470c3a188417084b9110e0d6a4aec36112b90d6e023888f12f60d6a25cc06908a2023c28184b887b7) (q (ReplayFast.packedGroup 6 0x17bc271917f046607cc66282d912e2197c4a6836f11f904be12f84e922fe08cc09741918902025c00b810b0c4200d412f82f110960b3c83192970bde061449682372125005e0858621006a025c2f5861d1722005c2f481910afa0f541fe83010766138c14a855e8323097c30e85db05ea0f9c1948295265e21fc16f4017812e00d431085eb06ce2e4412f861d0b5a16bc08585db002e23a42f48191087a15f4271917f04660b848e28669052a0d8466b8c951a6a1d9c68542e1913622b444b8337052e3dea0c8c5db012e097c01a86210b5a17ac30e83671722005c47485e90b5e167c5458c1504660a549978029119622c49cb909905c1005e17f825f0c3a176c17a82f105de0b3c14a932f002e00a444d88ad050607c447088a91ef6232c2f49098830b042c2be80348217188401a809704be32bc2ed810b030a17e413986e50dba06441acc96b0cbd064627485250ab24cbc2ab801f11b9061604b810b0c3a188401a8b91030a06441ac83fd06020ecc14a8a1686b3025c01a862102162e440c281910bb60d620c8c5e905fe097c2ed82f507ce0ca448b82950ab64cbc30a82de830b0da401a810b012e097c30e86211722064417f83070bd20bfc2ed8295265e061425e889b115a0bf450b8f7b0c7623821b4c09704be042c30e8621006a176c5c8819106b325ac14a848503090bfea66859c8323176c17a82f105de16742f48191052b149461e4191a65e12f444d88ad050623847bd410b8c4200d404b84650bd61874085819105160ff41d98a1685170ca44254191821617ac04b862109022e4401a89ad08ca097c2f78191030a23fc50b820907720d620c8c2f305de0b3c94b95030c2618449448191159d042e04b85eb172200d44d68465090a042c0c2d1bd09c6156446e85568217097c42582cf209e4a5c46e899481cf1f4c47981f281072c7c5a28b3a806b025c12f861d01061884085858907ba0f9c5c881e509f245fc119803506fa17a40f940358c42020c04b825f006a1874085858907ce0f7482c8b9103ca13e48bf82330e1e06d40dd81bd0bb617e42cf867501ce0bfc0c282cb16dd087e01d8041007e35720f2ca8b182a06620c2c027003e060445791332015042e04b83670c42020c04b825f006a18742ed8b91021617e436e837d1186087c0f9410b8bd2025c3108b9101061874085806f030a137c4644185a99a0f9c8bc410b806a187404185ad17de042c0c98185111a47145f681e51575087e19484c683cb03c4b008f431fb106160858621012e097c01a861d010616b45f785af0b3e0d342fd836d06f6059c06b8185238a2fb40f2896507b6087c42783ad292644ec21e84bf1516148c195906317160a2c35a41e596862cfc5898b41010e198c1d341859196042421388a48217188404b825f006a187404185ad17de16bc2cf8b910bb60f741f3810b111a0b2c26380e701e20bfa073c2d701cd042e041809707ba00d430e85ad17de16bc2cf815f05fe04241658087123e0612084c6a7119d020e04b825f006a18742ed8621021215842c490590e1e042c2fc82950d9a1b741cb8529096e45fc1bb838d06d2079403f80830b150da68bf86cd0336158416783890466331445784350c2610f45ae840c83cb4a5c21a843d01060da4219803b03ca14b2219cfa11da2404c740440d810638347b58cdb19ba368c7ab91dd1ce1020e04184a286ef0ddc1b881f311fe0a348318b5e8217042404b825f0c3a1c3c2c490590b3e103408582ff02860e3420786c90dc110362f485ad0b3e042404b825f006a1874387858920b2066c2b08621052a0cdc8e284ed0a5212dc20681e70fa606e41b086f10c2a18441dd8433087a12b416b843705230a5c1488af8895b252456e4437886e3d5c98088e31eb110de8d592b31bd910361c783bb0b9e0d8219bc1812132259a084c0350c42025c12f861d0bb604247bd83370bf21b9436e80d5072e14a425b917f0a92418c0f98cc5071210ec3098b5c872f176c12f85f9265e005c01481f90712223219bc5e9012e0cdc1b3c04d28890cde04b825f0212042c30e85af00fe167c19b82ff05ae0e3c364843706950cde44382d7072e0e3c0af86c90776064c29484b7159a24547ec8e470ece3eba085c09704be00d430e85af00fe167c3108f7b0bb64cbc30c80290132221c456889b272e0d9c47041098c42025c12f80350c3a176c08485f90dca1b7406a810b238a14a425b917f0a92418c662843b0c2207a67e3959319621c9c5a6410b802e00a447881f511fe49da084c5e9095a025c12f80350c3a12f48e2810900a20b5c1c786c9077614a4370863d06c212cc28b80fc821300d404b825f0c3a12f48e284ad0b5a16bc2cf8621081a04242e7833703d20764146810a8b9f1f4c474838f05de1b241a5440d84be173c62b85cf0c7a1a1c62a83db0372247c206468791d2145c3b5463d96622ca43928b1a895b17a421e8c150b5a025c12f80350c3a09cc25e91c5095a0b5c1c786c907764e343708361096627fc47444ad806a025c12f861d097a471425685cfa0b2059c2dccac315761c9455944ad84e610f460a843d0b5a097c276938d096e12cc28d84ad029e23a2276c6c30d920d843e9838e897b005c0148a030f2d12b621e8518806b17bc01a43699b5e370c4378d8683cb00dc9ac41859fa63a6c77590131b89) (ReplayFast.packedGroup 6 0x22c42de42039c323e042c98eca80271874009413782da04da0f3ce2d1c560f4c6f141bd86960e4ca758166830b0534290410b8496522a009d059002502067b08e6f09423c2201acf811f1a386404087671e2d004e01a801302161f8c0c241bb9f1a386473d88990cc90616118801705c100d6009810b008e188400b82310bb611cc0f6803500c6412465480bd213a185468a955f0b12052c7e691f1011a08bc4af94fd077a25cc0c2811303ae035401389bd212506166078bfd0e32303201ac0130bb617e423e810b00ee188400b82310bf600d41dd86150c2206f40dd858902960fec4af818483770eec0de88c30c8a035432a8fcd010a23d441484d301ce06ec1bd81d9957a2ab455f86b7040506ee1a6839503760d420dec0f30fa606f42c4814b18aa3f320dec0f30fa63f340dc80271052039c07187b9049638b4a45886f1bdd02160238362806b08c400b81ed08e6011c01a8085012e1f4c7e68397004e05461bd8b6e806b08c400b80350b12052c7e68b1d16861c645a040358462005c0f6804703363f341b0814d0069042602381f3141633143e9843d22820d841ac40f3888e325c7c340e787b610c42b78e2b1f72220c74640e39ec2382c7aa950f007e4ab204bc5db03f2264426c40858bb645ec662820f0762186a013c385004d00d611880170bb617e423e87d301aa07e433d859b14ca186c31d828301c60edc2238c971f0238649238eca804f3d441258e188027005c11885af05c2042c02380130136018c05f9049195202f4013869723e21e4c04640138b5a16bc2cf810b0c42005c11880270d2e0eec04b808517da0ed400985eb05063f342de82df021220b40f3803511e9004e023830305e2089c9c9801321f9021611880170b3e16bc2d683bb012e3f347b28615037210c41c28c5501e6162464b819b03ce0a4425640278462005c31085ad0b5e169c2cf810b0bb617ac7e68f6502a20d841cb80e703b2079c0138431070a021c0798589006b06ec1ca40279f9a3d940738227045e0d8402383af07fa0fdc1b681bd006a046c18490c5010a0e9c0da84f9023a009c1b483aa874f042434281c0837b011c21e82e9218a021404740e7872e0d840238431070a021c0798589037a0f74073885f006a43f21cbcaf115e61c5457a4151808e51a4474929d02a2463a1c2c249049a382a1bbc65f096e12cc28f436f9ec2382c7aa87671e110da636484bb0cbd0d9e105895e86b33f0471a8f9f0ece3cca040c0811f010ba69888cfa83430b8c3e98bef01c9042e00b85db02161374174845b08fa4554adc85f904be22040d086970c220b2c37f87052279068600b82e908b61c3c0d082311f9a0d0617b808685ff25cc17bc56f1f750ba62ed810b09ba005c11890c905d20eec1708235802e064430a8afb15d608d458842e98342005c0c8823105c7046c7e642e1848e097c166cfcd1c5e3f0c7cc8ca11f0d077619184c68343005c0d0845b0a1645520d0c7d30216005c310823103420eec0ee825f074607fe39f8f86834343240858017032218842fd82cd065a2fbc33086470342097c82b89ed2a621724595879515f607fc16ccffb165906862ed81a0859b1f4c162c017032203965988b0916662c6c358871901c907763e980d503e6191447f870c83431f4c06a81f30d52131a0c8c43d21922ee208dc943166100d663f8cfb1a1e00d4688410b8462005c2cf85af1f7636ec7e185b71f31025e3e98bef012e0e3c079cf8d1c323e3c7c0803f010251ba074c11b09dd025e3e98bef088d00d601f946e802f005c90a80e9012e00d430e801700ee097c2c4814b02160a2c0c2822d070a0ff457e83af01e50616145861d17160a2c30e825f03e608243e9884706f618841ea87ba8217005c2288097006a1874074814b0b12005c085822d00d20684023825f29ae25c465793b3086a06440c2861312c23dea0d0c017008e12e20ccc65f05b21b9434541918dca1b74a3f41858c2225ca074c74b002d038e1ed8431059a1c9438b8c02812701a42289088806b005c90a8093002e16b404b825f0c3a162401a8bef021608b40f3822f03b2137c1fe82f7075e0ed42f483950b5a01a44b880470bb6114421a84e1271a1b2c23884b501c603a4420414b92ca213c2b285731e6904be034897108a22a2ca1f4035812e097c01a861d0126162400b8069008e042c0f381d928d204bc09c82e9004e43743998891115a232c0d087271e863cf209cc6dd06820e3a097c273044e08bc09c410b8ebe005a049c097002e042c09783dd04e6024c113813980d225c4228819881270f74023825f2b4e1144049412f802e011c941812e812701a44b88a8b202e024a097c0970c3a005c2d6810b11d201a44b8804722c6097c6578451029a2104171843505ae057c162881306e5042e023822f2542039e11782cf07ce052c19a4085827202149c99016806b005c04b8035008e01a44a285f508ca25c42ed84511516066421a84e1271a1c1413c4035802e0bbc178804700d22514234897108a2077200bc09704be32bc2ed80350c42005c07385f904e61b9436e810b06b213a4292917f265e08cc350410b8bb6097c2fc86dd0dca09cc65782f50cbe14941cb40e7812e005c30e8621006a039c145818507fa138c5bb40e7812e18845c8825f002e1874073810b006a32bc2ed8191025e)))) (q (q (ReplayFast.packedGroup 6 0x42408580851f9a16240a5836f03d22bb458e861517b9021600b8231004a004c2f880890c420214084410b887a282a084c19108b62b641078b1a81e749dc1e080e5877e2902045cfbb1f863e64717887d203902261188017004a17a4009403582161ee2012c2c11a19004e30e8231002e176c07284dd0112188400980250bf2097c1fd808b048e0f147b28fcd0afa00d410b88f50542021c3e4915b06c500d601280890c42176c07285f904be0fec00980170afa00d41188fcd011627b4023914100ca4c94af8834081cb02243108035004a004c072806323361674a7482f507f903960448621006a009400980170462176c2f682911f9a25bc072887f06ce0b7a072c5ad0b4e005c2ed8181044e082c4c886930c361c1c1414089806a009400985eb0c420224031919b29d20fec14583fc811317ac3108465006a009400985f301ca02241fd828b07fa0ecc5bb84f9142d0226232857d135a121404295cb0111039600b8013004a00d402385eb0be6119431080e5046203cc1fd8fcd0516282c1ea8151012d03ce2f58035002617cc1018a0a81cb011c2ed86950fa62fbc04586490c8a097c9ba8097105a1c1cae5857d0113509ca7e4035802e064401280130462176c01a862101121a3407284dd0bf2097c82b83fb031215f4aa280f308b6455402a95b9227a0dd40e981f681e7097c1fd90c906b251f2072c0170462167c2d781ba811300d43108013002e064401282310bb6022426e85f904be0fec2be808b01ca116cadc818502da21d2072cb3116522cbc3908fcc811727b45f783a3065a191ca988c6e8113005c2d7845b034100d600b847d08b6064401285fb006a0ca431081a111fe0a341198b311656402c0fe866b05b100d600b847d08b6064401282310c4206842f981f30fa60bac11a82e2804b18740098089004a018ca74919b0bb60cdc26e8017046216847e6808b01ca17e4346834b04be077c01a40e58c4211942f980e50d2a1a5c1ae8cd881cb089c117806329d253f41fc91e309ca18542af408b8462005c01280130112466c2ed833709ba18847e68063011617e4123829c811708c400b8025002602242ed833709ba18842d08fcd00c653a42f9808b0d2e0422045c0632336022c013829c811707b48f8917b00c606344259261061102262ed862100260cdc04485f912de04dc0ef825f004a0bfc0458231002e13742d08fcd01a60d243568361200e07fa069c57d068d0226012813705fe02240458227045e08c400b85db066e13743108047002611a423285f306be3f3407981b906c21a5c38386110e060c2437f84e5004e03942ac811d0a0a034c0cc40e58d0a075c07240f38fa6142c27f851101e629942ab9093200d0d7e2be89ad068f572c0e342ff8c42176c19b84dd068e004c17f85f912de04dc0ef825f0462005c8648fcd004a089c117804706921ab41b08707218a2cd21a4c645069200d639f8034868f176c3108013066e0bfc2fc896f026e097c1238231002e13747b280252b96085c00b8231029a15f448984e529fa285c215835f04ce0a6c3e4877113e50a0e141865e85ff17cc0128137044e08bc118801700263f3417f83610d2e1c1c8f8834685ff009409b82270c42176c19b80470026005c11886950fa603cc0fc94130b3656141b4861a840711940a6857d135a1214af484e529f904de19b80250fc604da0c2cfc11d2e38d42458838826f061419b80250462005c2ed84dd0c42004c1b685f91f9a3d9412f82ff03020eac215814d0afa04dc1b081c70e0e14f209bc43d0fa6142c98f813704050db600b85db0c42004c19b8025008e25bc11884dd0be607b4662808d02120da638391f0830b005c01283370bb6137431090c906d225bc1188a0b04be3f347b2818505ff00d40b583cb1565061600990c9066e009400b8231030a15f438382fe86d3011c3e9932501210a767178f651e5a0bdc14e43638ade38aa0c2c0470afa053497287b105a60b543e9875503090cde00b82310bd60a4419b8fcc86bb265c63f430d9a1e128466442918026005c11885db0756345414a4283845e089ca7e95cb218a405c27580d30239009600980170bb60094141845b08fa18848aa85af2b721c3c2fc850b0a1a137412f816d1e16218c43a835c8507005c0c882310bb6432414884dd0c420a0c7e68b1b06de0f44162c23f1e510a0e310828311fe0a440098025061a17cc0ef82c50c32062404d85db0d2e185433485511802304a186c0130312188447f85db290e535418681dd06461854609430da90e4a5c4e3861506190d7e38383c286b3099c7c38e2f10d23e62186c57d13110a468648013004a005c0c882310b3e17ac0ddc59d18c633ec6878d25007615bc39e40e5869603ca012c0170bb6009422d847d22aa16bcadc870f0bf2142c28684dd04be22040b695c915262aec559842b0346254a012c017032208c42ed82830c42068426e8b1b16622cac0128aeb04be3f347b28725079606ea012c01703222cc458d8621219208c42ed829101ca009430a819b15f60a4c1b742918fa6077459786150e462bec1498f7a804b2cc458d835f16120394186861515f60e740124283a192005c0c880130462176c310879516362cc4458820f0be63f341d5863d0e32151c599420f95d60a5c7b241a1802e064400982310b4e16b42f581a102ca) (q (ReplayFast.packedGroup 6 0x45041138362805f190c32784d3005d0d8e48895e519ed0a861a480130c6e161c1af814d0496004c98487770f963f741b1944110be085c15083c52ab2071a1b1d3090eee1f2c3b7919b002620642019495210210f410b904b11b20a6c3a985ff167a2bbc29585f116910d7e71c834900260d7c90a80470126085c125930903ae1dbc74f95d51d31075e98481d70eed0d7e74d801312322fcc7df4349869209b47d143498e9638e47d283491d39093e12790870145075e3e581d686bb122c1acd3452a8d0d460b890b0869324647de434791263e420d4c1a91d210d060308fca867f018473f8e950c7e4c8a19bd2151ecd0c361f383dd06110ba602185e100260ba47c642ff886a4ee420d42e984924b7417442fb8226029a17cce8103823e9a16dc2db0ec90bde2018cbe85d7004c24080430156091c19f81611f1a0ba67dd83f51fb9070613784970baa092c00288790efa0702171c0611f310b8601f8fc30ac64ab216fc15f0fbd02ee3c280ba85b3195c05142cd8a5e50cc41242bd808624ea15ac06911650a7680c88ea8527050c0af81c8852301847b2428d8d3210e2145c445218d0a0e2088884846b533467d42318b6a31e2097d4fd025d083e0bb8d7684170184748407585f60be403a85cc838300048194113829a161c1f881c103920f8c86290fd03c2044ca7e42039dda4d1c44940e98a46148425880e883ff12540fc41fd80c23f220fcc03711a1079e01b88de83c7018471741dda65a4f3c81341d9917a3a720ebc24b27bd045623f94310896222486d80990229074e22b885320a2078c522411580d210d403484f7022a11d491d41bb8d9a52ca0dcc47d21b64494ae341a184d6092c00289dc83333dfc8f49166831b0294aea876e830b5754ada4181abae1c2436183aa82cb100c0acc493057905460028850827f152c94441378ad21bcc2a040d181a24e32085c4450e7104269de932681e7004c7d940e7849e421c98440e3800a203a069c6d326b1025e33b80d48117057c09f957881131a6c1b9401785f2005a042c5a70bb9020e04c847b0b7a188c30a857514810206020881e806b01445de402d8b4a403200dc047003500a6201910e802f0c0c3a240138c3a41641188017005218842d78083004a004c2f887e30b5e0154adc884703e607e419480f3051a23fc8ec40298462005c0128013010600a4310809b0bd204242f7802d102e0ca436b402d8be207cc1be88148053020c1188017004a004c0168621006a011c2f48029044e17c4042837d012e1a5c040882c810b17c491b88f510e2296c04b4081808e1b9436e837d07ba0e9414140298bd2011c2f885ef005100d61188017005a06447e6845b1f323eec71782f70ece2ca42be823e805b08c400b862101c608c400b80250026020c3108085008e022404585f1062217ec1a6838306fa07e44c8802d0b3600d415b808103020d42040c0e71f9900d6ac2814d0b12052c0408aed006a2ca2045c0890462005c0128013010618840428fcd0be2042c0f9837d004e022a041d05901a64554864850b0462005c01280130d02020c04485db1f9a1c3c15a81e92b92059430886fe81a7020c11880170c420424069919b00c63f347b28e2f04960a72069c231002e3f340848231002e009400980890106188402385f10bde00a409b8927056a034c1b7815102b20c3465141598bde176c1d58525024e17c437283990cbe1bfc84e8aab15660a4c55640d381a615f434b81e8826f08c400b80250026022404186210212011c2f885ef00523f3417482b501a6020409b8151804e42ba09bc231002e0ba40128399006a2aaa069c14d01a500a62ed81f303ea1a0c4b7802903a6049c35e41098c4208c400b808583220212079c2f5060a08ca042cfbb1b763f347b28e2f05ee128c01b9482810741640418231002e0422041c231002e0b843108231002e00940098085124e020c7e68137004e05440ac8231002e00942f78817029603cc6054151924e064422d88ff180a2fec93b871d180d04de0418231002e0094009813702a205662c485ef102d054604180850462005c01280131f9a03cc1188017004a004c49381e8826f08c400b802500261b7437286210106021449380890bb6116c47f9277098e077417a832f252e17bc30c9049213a1bfc1bb40838c4208c400b808301c7009c16640838462005c0128013010a249c041837101c616240a58fcd03d218540ac40e38462005c01280130106176c04283890c4217bc09b82271f9a038c15a8150830314140ec4151829a0eac0df863b0e5a186cae9898c81c708c400b80250026021449381e911de0712041c5db0462005c0128013010a18842f78137010616240a680891f9a158402381f903a600a436e86e5124e25bc1d5865f096612dc071851f087a079c125808a8107005c1188025002602143108137008e02240fc859b03a600a449385fb02a2052c7e68aed163a020c5858b3d1ff216343e885ba82a308c400b802500261b7437285ef0c4202144938231002e00942ed896f0756197c0a68548826f249c10b819108b623fc93b8b2f16362ccc38e8fc11f3e370474b811d80762eea042c231002e009400985f1010a41441188017010a0426864843d2b720422042d059010904267dd8fc31c5e10247704085811208c400b8025002617c40f987d30c42) (ReplayFast.packedGroup 6 0x765598ab105e604041a78353155e2b0c16a801d04aa21b4376412da89e04b219ac449134e138c2be9107182a005403991530b8e107c329846511f6155c0c5870b2ade04ec49c412d85c20cd4224812c866b11248648335229e3aa219ad1db0ef90b8657f82e1289e0cfc19a8499039a499c22184050baa4b54720433f867e45647e4433f9c5e0cd60308489066a08fc932843d21923f2219ad26700c243843b78771101e2f3c7e18fcd0baa158c8f68587117d0b8617082ea85f750a440682e9a03204fa170d0e100c21dbc80c914f1d2100b606d802d05d20bec17090e128723fa43b8880f0ede201c11342fb85d20d02175d44f03c50ba60ec802c83bb158c243876f0ee2201c40788c503b90b86a278e4a844f121c2b188c08417121c2b1854283b301840bc8499044d00b606d944f005a07641058e4b00aa00dc030805909163f2c16f84490afa269c883807322a6107c8d784652acd0b7e1cf8fe88417082c016803700b22bfc24c801300c20b7c1cf8fe685bf3f240fcc1f908923052105c4990026513c724420384a255e20fcc449151615f4271910711f216fc09d85df17d500b6a278aff03b2082c16f848b00c20b8410181f924ca10f40168fcf239a3b92016cfef08fa00b2170c05900c238cc727847d239637dc09291c300590b7e02c848b055200dc8d842a989320a960098e48846b11249a6885308fe02648838173206d089e0098fc8844b3a540098e9284173d1c0fac49900263d12016cfef1a9600b47f441d989323aac0098ea883af06f499640db8e8e036a0dec06f09ce138c46440ad84b612048fe80ad009605a2007c4890baa04fc3be879d0fb6003c9ce413f80b209d498340f382f24a24112950907fe411c0fa40db81b62bfc0798e231b66089c0eb813f054a04fc870876f202a1ddc3ac84991f62004c1058f8524ca0934861413f80c23e6409f85fb00c208d47d88f2104aa01bc666914d25120fbc115814105a6411c19a890518e504fe0308037027e05e47cc413f9f3a04fc7c240f39c4603cc11381d71b6503ce0ec8ed481b7036c0de8e2301e60aa40eb8d7b0baa1db20ebc1d721c10aa66d980f30552126404942a9a1c21dbc80c8e89091647ca0dece2315fe036c07981bd1b660a962449265041712645dc806f041506f624c81bd1b6e004c6da41bd81e6018411a8fb31f3209f486890270932004c24190e10eea40ec04d8571033609446aa85311f561b340c791e302e60f940de40f39c4603cc7908db32ada09441f5838d0d7e0d2c1dc815f044e4ef45e78925028643d2113c49901263eca079cf2104a255b41f5838d0d7e0b8ca02928881b7388c07980db1daa12242b8803d0d460aa424c8fb100ff18ac03f420ba90a1e8a06dc49901b6082c76c80131dad082e742820392361dc4aee40db833615c403082510932059c76a891b0ee61dd43c4903b01b6004c13e899902e2409c7cd40db807a36dc09280c90a6229c406d86cd18b903ce7118aff01e507660308f992a9e2432079c0f31f61075e3b79019040503ce0798f210912075c0ec891b0ede40646d98203a29e3a12079c49901e5076672b93f71b09075e1f58251013618ac1058ccd05de0b3ca5685eb0bd2178c64b835500cf1b241d5406580ce1d2c032814d802607f2032c02700ca2dd471c80272aea075c0a6874b1ec1075e0a6802703ae18d48b18fbf03823a320ebc013029a1d2c7de414d804e01945ba8e391eda019c0a6801303b10536aba802680cf18d42d0802680cb009c02490d700ce019401386d503c5019e032802700ce1f8c2f690511c71019e01386d51c760196013834904e6027422b814d0b0e433c3e386a500ce01944a78cd083534b649514129a42a3dd2013c0271eda01843a58f648227122473c40a78eb2405422e4027814e1d1c01340a7804e492c01392dd02260b8c0534113804e41640138113014e33540948041098a4d14952412980c23b82089d05f08ce18d44b78112804f009c43980a705c6009c43981a929160d24013919b04da004c05381291be6457c3fb881128763902094c587029a466c0cd807701ae42048258e451c963904a1d880d0ac61a3c3898403190e47b424d82a50ba2130426188330f222194094869f16ae2d642fe873116b506a60138873004e09b400980a723361fc403082e0804f029c01381d71bc206a4713826f00c2387490a8ff51c41075e053802700c206a41018e891cfe12240eb8e570c12158c45542038352009c101420b80c23b3c9f68f9e840707047d941d780c2436473f41a9804e024e0098fb0804f009c053874b03c5009e0538027044e004c04982030415024e0d480470126085c12581d6844f029c03082270e963a42113c0a7008e435c1ae42039d56396490a84890c12158c75141a980c22fcc7e54027804e0b7c1a440278406029c86c80610026078c013803f035255c419f41a9808a06a40e094ee8407011486b80a719aa0d640f140a79f46089c053826d25ba0baa053c0a705d2089a053c0a71f45044e1a48043013209cc0ae82fa814f18d41a4822704e6029c9cc92dd04063e32053c0430132417c0ae8467014e25bc0894227844e1c4c1a4c63905f3004c31b42a18b3e44ea113c273029a0d2400982a11f5233fc17c8063044d0be670f801305f10a861af8873054238e2113c047293a))) (q (ReplayFast.packedGroup 6 0xbe2069c02d1c2200b40078f7b003a11142c9856f01a63b142be810902be2aea084cf7b0e563d42069c56f003a00b424c801301a6044c08440d3803a11142c9802d0076034c0838ec881a700b400e803b0afa06240698f512a8a018457f81432982057c785830d07ba0f9c6098211020e54247b441078ade0a32069c56f01a5003e00e802d020e003c24c8013088a044470a81311c1d0446016801d001e11149518771101e1642007c00f020e00b408885810312018424c80131c1601bc27192890aba10ec3808936822300b42c0800f0312018424c810700260074222859328a212fc0888489294a3da40a184e3251223ec2ae851d0a4e5412088c11d0039003e083802d003a0a0c2c084990026044c222800f07da0a4c088811d888a4efa007c4450822003c5e28dde801f3d4422294d10932004c0078e14820f00b400e8107093209b41414107803a00b42228581020e0fb4149948d02234c0c6f64107803a1264016826d020e00ec222820102da07644808416820f00b424c801d0336104406b8e130a26339467082b881f309ec94940f38026392a06dc7ff254d00b606d80f9003a00ec2228403093201840168013208205e486f8d171a3605c402b80f31f8a121c2b1943b101e203440887f50df21f6c40386fb082e175c2a1930b0986130432081071042136a079d04102f212640098445082249040df954107e63e42016c06101b603e400e844509322bfc0798277005a08fc40c93ad249a203408891fd00960474aea8ede822301841448fce805b03cc01680f3088a0d4c110811104b50886079809900960572088c221275a49340888ef4851301840988fc484ef036c07c8aff003a03cc01d844520b24f1c9cc83531f224a9424f84c5101a439c780402d890200b2079c061088a499c079823f04ee02b47c88fcf26d2542a13bc23f275a100caa0811d294a555212dcf010f1a3d2a079c04d04a603ca0aec06f121a06f4464843b07fe1a1208ec061047e4eb477240f9893204740098ea9023a036c00e80f902b9088675d8d1d1e8106fe030823f275a3b8a0aec499002600ec222841116d248ba07cc0f9088a31840fa40f9809600ec24c8013088a05749cf81d9082e12fc110814301f21f5c07d8021019e1bbc4b895b10ac222bc88d85c302e20f840df4221888a00ec0ec8417097e018446681431f8a1f5c2be86ef2b610766245803b088a1fdc3fa881129f60a2a08ec0db003a04747558ea904b612040ec8489007611142018e650ae2493440787f50832167c4ec92070fb5076622293c71cb24e04110411d803a036c08e81d9088a31847a341d9803a036c08e844503b20bec2228eb922be0ba43f941d9807611140ec8417083212fc2cf860705f6003c78c41d98fee2044991411d888a41649e38b6922be3bea06dc01d088a036c08e81d900b9047615480db81b6007457f811d04ee0a24222803b013e1dc440788d31e8d0a26222827724ce4ef4a1d8fe884ef122406c411d81b6007413b8e4b00c238bc2448445051250ac08e932685131224201955506b109de72580db003a111457f92670912127c08ed4b51019036e00e844500ba392c00e844500ba036c00e410580b21224222849f023a0a243ad880f101a0c6c3fa9019217e4c1c1d4810504ee50bc3c782e5119a321206dc4890806036c1aed1870ef90d669a98e0286a71224a99428d89124ab209fc69b0519036e725813f1bc9007600e80db1b4d0a4602a8c830b5213cc20f40db803a0a4406d801d1eb5036e00e80db06a60d520ebc44903ad0d5622493c886a712641a7c0131eed0a7688b816881b700747bb80db03f3098482840db81b6384473a8037091601648d781751e1d036e06d81f921c20a743b741f99bbe4c6480c85aa8227122c08940db95fe07e47b9401d803a036c1a0400ba032002a1a0c0611b75082e3b8879d118d036e06d801d04150cd66e688bb1b190b862ea824d0676117c68f42d58026374a12ec4a11b3107e60fc8334844f09742508d90820336042508d9a801705ec080800a841f05fc107420b88921cd2096c5631b9504660ba899882031804979401d81b6513c00e402d921a01bc04d8100803b036c016812d05c22bfc00e82d5023106563b0820a82332bfc11394390bf606541aa90e10ede201c2fd819508924cb426a9439068205c41058f4502323bd21a0c449265a139c6398aff204e09ec1a08b5280cf1b1c033419588924cb42738c732872026c0ca890c868317ec19fd0472959089e224932d09aa31cca1c85fb068224340b882270ac6390c4cc8ef4844f24340b880b109120cfc87083530ede201c11387a686834a2404d87b50c2e0d0216ac4cf0696112463985fb00a6108499684e728720b521a5cccd029e2352080c10111910cfe72191e11be900762fd801d067e24340b8834b069d0d567028df5149a390a1a9c80f101a1dc440390e10416390a1a7ce491df604647a2434b88924cb42738c732872026c0cac19505fa171c2cc8341aba6460a19fc449265a139c63994390bf6014c267842105ab165416a819505fa171a16ac44918e617ec02984cf084216543da9026823315c4092906482030c0c08c843b0b8e166435d401d80de026c2fd9353199a532c94483ef20d21124639810102da0fc400e8f931f1e04dc5e741018892014c26790470841) (q (ReplayFast.packedGroup 6 0x2a044c10100c2044c0448499001e019400580130bf6399c1128ea5089601a421a84d502ee042a082c00f02222b8c082411180c20442089c00f242a0422088c0890932003c00580130bf6379c08a8224821706549c44105801e078c0e980611d2202260078109022a43a410b8105011209a412590448113003c08480690896002c21a84d50202126403280131e220224709921b025102260808499001e019400580131e2200ac084897d0b7e01a42258435015e11fc429934d011212fc0b98197059a3dd200ecacf0039040624c800b0026003c09e8ea9001e0424034844b001610d426a81010932004c079921b021503ce00580f303e9042e90a8fe68213002c24c814c820f05d40d241018202003c09a810589320a940054101801e012486b82ea8017002c2d0800e81e7003c24c80e7970a0192005c1fd001606e400740e3901a05ec45b400b80160422053ccbb1ffe4e5a005c0a701ce038c0058f47001e04f48b1806908963abc7f695c50869002e00791630016039c7a2400b801e458c007813d014e3aa42b8800f00d2112c8df811f1fce002c0bd95ba81c7003c07180e71c06029c00780e3027a39246f2800f2b8e12fc8fd8e4081cf458400740e38896214c892934c814f4854007401d8ab6157429285270521006603c8a92801f018400c8dbb00c200647e490590932004c03080191f96038c864843d001e00740308019014e38ba071c019001e007403084991c3a004c7ce8489051e06444058ab88033039c82c80e300324dfc007801d0932004c6bd8d65038236da071c0e301cf00646e940d38492034a071c0e70932004c0718019001e36ca073c0191ba61264009800f003a03cc24c8013001e00746b28db701b3054406c40198032040408380e7001e007416084491d52122c0828c15046a31f480c880d27123f9a082c00f003a041c0824109893218d2080c00f003a039c0838ea9091631f4080877c820f4dfc00c40e78032112407388e718e5039e073800f003a041624c828f0c69040672487712311038e02780e281e70a3c1aa40e7801e007414780190932004c1aa40e38892472c037809b05fd006600c800f1f61006682c800f003a0a3c00c80e31c4a1d8c7438269058626ea071c00f003a006424c801301c60a3c18582871c461224450918c81c70a3c1858e891c4e016498380371089006600780191f61036624480d903050066007849900263ecc007801d01c6122421e8c730032388a071c00f003a12240c18e22803316d401b8c78801f00646e9800f01c6122c22289c081c700640078499051e1cea03fc3c901cd006603f8061003236ea06cc43d0c0a31ca068d0332aa21e0a00cd059003102b65f98d7c80331264009807f1baa01fc6b6801900fe02b409680e319f102b601f8489014e10f4118910680ff02b482c807f01a1034e1e490f081a3126407940ad888a100c671407f801e018424c801300fe02b47e5407f801e01fc056824b088a00ecab8849900263aaa03fc00f00fe034c125803b088a126400980d081a71114053800e81a353147f440ad888a029e244818280ff1264007828f00de004c9674019803a003c00c807f001e374a03fcd6d1b3212640098dd5007e12243a140198032003c1a04019814e4e64007810b014e034c007801d15fe01fc00c8d6f015a122c6c040ad81b2376200cc09b26a65334037890d199a32a46e68171090e006421e932d09aa02b419a401984a208aca5682cf0032167ca29821f28dd02b60af814105a24adc27880fa80ff029c069800f003a104424c8aff015a0414068821f1baa35b4083807e81a3050c634956d0fca103c36e80d0815b24340b880ad1ada26646c540ad999a0fac149822326e20d2a053c0a7001e0424069801d015a044c08040ad80c211bc056811102f236f2088cd9b1bb215c403084891b7a439c19d85d5121a1ea4412846302e232740d340a7801e0424069801d02d6029c098811104fa1264009811c822302c409b84030222358c6b587e11c8a0cec2ea914482234a8c3b79015022236b47ca8dce82231224a8390e71f1d029e084800f022200740078109014e042e24c82d4814f018409b80a7021612240b695a3254505b621e93511acd029e2b8816d1ae236b401f92a3067609349378777014e1dba0b6c403091230fc24e41379abe36741228d90822712640098dd51b32044c31584a11d5904c60c98aa7041e365c0ba8d7c823b35bc03092a31b9a07746de411388da089a088c25d1afd042e21e93511b7d04260078dd320b2003c6b6800f15fe007406981090822243c24c800f002604446ea41099ada042c0848f8f007e12640098dad2baa1dbca5c80a48213042c084810b007e126400981111b9e1ef419d824d090e0294231876f04762f82088c48905c1042e24c80130216358c6b8862b278635ca085d26700b9042602e8d5b07a635aa082c05d1ad9034e0078da6805b315c7a888931d89003e0168f7720b200b4007801d1c22034c24c826d088a3c3cace8e7481a7126400984451e1e41cc932400f805a003c06981091c2600b47bd819b003a12640098e15088a49ac7078061020a382c09b8dde821300b424c800f1ef6034c1ed801d0822042408584990916121c1b5410b888a104424c810b264e203440890190df6144c6728ce1125504260168499001e) (ReplayFast.packedGroup 6 0x3cba1c6d2011e890e2677d835120263f9a1bbc4411f910dbe22684e306ed007e226905b00e2007c88385bf182a138c2bc817304e61844305855d0a9e245c32f81530a3619ec2904353864e4c9211ec23d0ea10d466e98fb106a23f241a9836f070b189c3cc4371822e3d121b7c27706a60d441b7810512361dbc80c901f04d204da1b7c353016201741a8934686a73bec12883511c92189c08b95cd0c463d142628f7706de3f147e8817b06a653721b7c05f0e6d0dae355852286a3374c7d8836f06a20dac1b88117242a00fc13493790ede40647f3923d1e890dc690a836dab3e3dd21a8c36f06e236d42268d6d06ea188c6cd8d8d1bb615cc1b68dcd09c615e4883861106a215721bbd107215249d21bac47b06e716149b2437186e24d6c7124371889e48549ad81171bea390c1b68e0486df0dac098806508a248540fe8231044e08ec1b6d43321fd0dae12894631ba50da6a47842b07550d9e00a802111da46f21b1c15f04050d7e34e83aa86b31e248dc435582d62aca1a9c82708d50a6e3e4829a869f0cec1d0434b806e46ca083c17504161eac08343198632382a1a0c8bd03e90cd610b8bbe863711dc2a783de86271f6c3be924e815b02b46d2425782c2095ca35430d8382367a148c69b0521005e178801685ff18b400942d585aa186217dc61f00250206262808085f3496404f42eb8b8a1b9a174c28715f90b8e2028497013e44b43b790190ea617fc81542d588f2004a168c28715910b36122864b044d002e00594b68587002c69642c180163f8215ec00b1fb90ae60058c648567002c69742a980163e32151c00b19010a360058e3c8517002c79d4289801634c2141c00b1ad109ee0058dfe84f3002c71f427780163baa12ec00b1a65096e005857684a3002c7ed42458016371a11fc00b1f7908ee0058fd4846b002c7f1423180163ce2113c00b1dd908960058f6e8447002c7ab422180163dc210fc00b1c6d083e0058f34840b002c6e14201801636ba0fec00b1f4907d60058f9683c7002c7d041dd80163e8a0ecc00b1e3906fe0058ed08373002c774419780163bba0cac00b1b0d060e0058df082db002c75b415180163b020a6c00b1f4d05060058fd6827f002c7f2413780163db2098c00b1b8904be0058fd2825b002c79b412980163f7a08ec00b1f7d04460058fb88217002c76e4109801636e2082c00b1f7504060058e2a81e7002c7b040e38016343a06cc00b1f81034e0058d948117002c6d140898016387a030c00b1c19009e0058e388037002c74d400f9c5238241e58e168017022424c801b0026022c725800f004e3aac09e80651e8e01847e5800b1f66034c984876f242a11444038fe9265a121c2b5810081a7022424c801b0026022c72580271d56003c09e824b1ef1022e04484990036004c00780271d56018415e8fca8113022c06980e301b2022c044803f01a61264007828f00ca12243a1823e81c7022c044803f01a6018424c800f051e019424480271cca3a4490a83131d450226069808b004e002c74280d90111034e0458499001e03cc069813d00ca3c3c0308f65242a541c7b940d381e6022c04e80270016003c73a8bc510b210f47489573004e003c90a8ea30116541c732408b8932003c04580d32496126400780e3051e01940458489004e39949ed8061101a3a4490a95d51d45034e24c800f01c60a3c032848901a6380c2b8806127b638bc406921508a2201c720932d02031354a7040e38116126400781012496038a080c00f0e82034a071c01b004e003c06992c71ce9034e0138de48117003c04580e301a503ce007808b027a0402071c2bd0111022e08280278942003c013823f00d2022c22891bf028e48540718f3f2bc63ae2071c02700163c82013c08b01c6006c0058499001e009c12a822d00c2011c160957321ae10f48a08cfb25e2015c865880d16d60aca071c03f0036002c24c800f004e09541168047091655cc21e91412b2e5192045c00f0932022c032801b20b2380a045c01b20b2003c023822d04aa319c11f84152281006e08581fd0116003c90a801b1fce038c9c3408b80361264007828f0221006e7bb801b0212003c24c884d1d520424007808b242a567c7f3408b8212003c24c884d268a017200dc01b00c2022c7e480f3001d022e045810b8212003c24c82a28117042400793ad087a3924021808b00d248540478fe7023e05ec10240f3914e3bea045d3450211006e7a28109001e1264426801b0216017421e82c104524d1c7f388a72bc63bea00dc10b001e006c045939901e5022e128800f045a042470283eb011637d40208c67087e38c200dc00f0216392400d811d08a208fa08ec00f003610f47c893c71df6224c08441138afa4ae2085c00f09320194788410980163ec2082c00b1d0904060058f5a81e7319c11f40d38016388a00dd12904a6006a057c3bf159d0226171800b801e04242258089015e1264005810100ca041404e80f326f625f408587c504961dd481d944d253612fc813814702e24ff401a40af820a03cc08580af090e2012057c4990016004c007810100ca0224089810501e615c4084897d00c6112c09f8435021602bc0248ef512364b6c12587770eea12fc81f87cb0f5a50c49c184e709c21b34069846508ce16a4097861104f23e42088c0651e89042e0808499069e))))) (q (q (q (ReplayFast.packedGroup 6 0x17541258241001a475a0bfceb521e63c1a09ac0531d7e242c17340b980a63ae2056c0ad006e0be409a40ad815a081409a817f048a175413a8053032a125c05c87852b7230ac10040ad826a02c4138829d015a0a743168dcc853b567c138c271026a43cc6da862d06190a0e379849702f615b408c854500024882138c0531b15089625f953c826b04d4005803700b20b7a101c037013e1dcc37d876f2032014c2488667063e33c4aad41fb80a63bf208cc1fb013d014e005811900a5040e22684790955014e101810300a608945eb8f20844b014c7a3810300a62fcc3168f0e843f002c798420b803e3c92101c0531e8907fe2cb913c83f71dbc0d2d01904ea48f20abc691085d040e00582bd0206014c096410392361dbc80c849704ea040a029c053001607ec15e40e780160af2029c0530016039c0d2815712361dbc80c81ff23023fa20ffc269034b07fc31681fb034907fe0fd817c81cf039c0fdc05324b2246a073c1a501ce079e23c936c834b002c7f7417d80163de20abc05304960164547903281cf114c00f9549087a014c01e844d1f320b8c7d9405381ce045c0ab80531b65055e0ab8bd701cf04c402980e703b9055e0ab8053048a039c0fe4157822e374a09ac00b1ba9014e0588411003e055c09a828f15fe05f402e824518da10f42c2862f040642a46de80531b9a33d4271905b220e062c2ab88572379014e26280d70a6e014a0bec1350c5a055c098413582ae369c5f9813482af055c16e41738b3e2d9c0f84157816208b45c39100826b04d4208801f022e0af209ac411003e375208ac9ed2a5504262299096820f0b040e6823e819b1de427e400384d64fc400187bc8197092c01b8493231a4de40089020816b12540bd83472465002e00f800b01674d240ad40539b1a376c81c8dcc8017007c0059591025a014c05980130016007c05a8225047e05d427189990416089c3d5911708d611948918234816b02cc45e8053026d02ce005801f2b2204b405982a5003e43e423f8ba5053a0264005801f08fe05cc058804f00ea43e45d282a902d204540fd40b380164854082801f08ae0a94009849100be007c44495bf044d014e313812d016a007c005862700260b0c0ba831f0416266411f877d0f56089c22489a7242a138c8838053099e445c02b82450b6a108423280b321c2167c89187770ede1dd411a8271080e405481d857327424e9c2988107034e033406586d1062e0cf205ac6270816007c05a800b004e026423f817302124794267827f222e0aa423f8c83022b0d3c0714109803e04d400985d30599002e00582fb1e89002e00f800b0c4643cc3138157022a04240be82fb0c963bd20becd891ba236942b983d102ea1e6c46d4109803e002c87981150c46114c08441578016007c87980b1032605d44ce411588ee08e49a74109a69a12fc0bd91df23f22094415805900be50cc3d78dc108d64bb2005c12d025e002c084801303fe0912084c00b00260c7c11f801f08ae571415a400b8026007c005802708fe445c118801f0ba60aa4009834f047d002e0058109025a01dc00982cd003d04260c1827b1206087a005c01f0212112408a828301a608149a684bf23be209480a800a822b007c08a82a48213055c1028195227204220abc01f054a443425f815702da0b1489c820e82af055c8fc800723dd055e0dc8c8b0221024e24a95d91855007e1c2801f06de069200fc39d1f56055c0f3801f012606941c282fb02fa0e746da41a5873a077206ad21500a20bb4271857d0286341c883905b0a4255bc2688a3d06ce1aac13280d481270e141ce809306de0772049c39d1f56055c1c2839d034a024c22695c31e4106960ab8397073a0e1400f80d70402364c6d8844d02f6159c85d921b28661ea441281a7034a0c3eab183170cda0c3a1cec157070a056c1b7803f073a027c3b7901926320bec7f3439d870a056c1b78397073a0bec6e6439dab3e055a1cccaaf0faa2b021cbc385114e007a1c2c38505f63ec21c2c2fb1f92056c0ab82fb07090e368708db286a300dc36f42dd822e0192101c4411ba5055e00f815702b60bec9ee8e488387189c0ad4133851e2bfc0af83eb0266080c0e1818b13ed056e009825082af0bec0ad83511c9202641c6847b02e602c400f815700ee15e40258d3705da188c7c8839705ba0e6443d8f4c85bb15e413f844d09c610d48838c15151618442df855d0cbe245c26882dd04664a2c33c932487333e441a78fc8872f3c441c9c6d90dde0fec7bd83cd1e550e360ab801f2a1a0aa4112823102ea0cec9d387a10f0209a497b4157803e0e34ae6847b1a6e36a46cd8f9102ea09a4124833b0f82055c05c438d8262007c90a950d055208fc1a7823086df15e41b74389828e0144a7e90770a724b921a8c3511c910d4e02c8441143648920adc2fb1e8a39241a98fe706a23e440ad8f7686a739241a8835308f634dc00f4353803e543409782a9117208921a8d36f04a10d1e2b3886683cb163cab1401f85f63ec477d838904a20d4400f81e50b2607947248bc7068d07962bf843d06ee2a2cabf8d451a82138c82d8e4911f2079409d91a5180214842cf8352803f0e241288351071a164c03b80b106ee3d14271801f123611943ba8cf522461eb40b893eb1fe10e361c4825106a201dc0588e4908f6007c1bb838d2406) (ReplayFast.packedGroup 6 0x56fc02c8d9e81bb049406e40df81763dda06ac0590baa0c4a05ac08b1ee5024e13a8b8e811700a404980b902f609bc29b800b033602c4045409380be000404993a5048e02c40058287005205ec2b380b9092e175413a8afd0b063dec962882f106a1efc3c289788127369c058800b050e00a42b380b900be02d4379827501263dea069c47b08a6035205cc0b901a605f206ac04f083e07fc9a640d38016017c06986291fdd034e01486b300163fca016c5270d820eaa014c029005a000405bd0591ba500b601680b701723dda05bd059000100b605b802d21ee1e14137828f092e002c0588287114217543ae402d8002017c1ba802d0016000402f93dd20b23c047e791391fd902e602f936f000102de209800080e70264027916a805300a41b8805e8053000402f82612749000600080b6803f015485340018016000400f8e410172034c014805f0af218a405880011c063844726857304de0ba200fc0b90002384405d801f01720b7406980010baa39346b686f300e502ee314805e803f000400f85671c05007e06980b101720a1c00f80b9000209d424b805f17ae38246fe921902f61e0441892c51c52024e2c18afc803f02e405d8403092e017c0008dfb0baa05ec049801f230a0c646b040bb8806000402f80bb02b218a470340bb892e0d7490c40b98c5a017a051d44f20b207f2045c19305a1017e02f825080e3110420c405fa0b2022a014c02d0052022a016c02d005204dc9e3805f005209da02fc071005a2bfc014857d098a010405182a9112610f4114805f295623ec232884280bf01c4014857d098a010405182a90192017c24b8403033614dc0b890b111b6444c3cf87a1202a1e24230882501be1744299866f0da6096c41b87e70b45028e064816107d607140e48171023e3c1202fc02901cd00b6014800b057a017c03884030059017e014828f05ba04c2016c49706ba43da014c0710016045c05193dd06ea0f5c016957f087a00a48af87f3203243dc3a44029880602e4020915f0fe640540148dbf019229b4248805f047a1d4a014c4970baa00a205cd3dd1b1500b6abf843d27ba02e4316802c81734f7477d889326063e441f682570c6502b641f8a290255028e00580b9014602b43be80bb092e32e403840d38002392a05dc0010016392a05cc62d016f000472440a3822e00046b6407180e2564405140ad8002288a051c071011607e4128408b8002009a039c05904de4eea038c7470002388a029c44d220d00ae0af82d7182e1704093938c800301c400080531b16028c0458073000202b405881e7087a0174000802b17e6369a051c08b21e600046d9408b80a609dc0008071057200ac24b80ad0baa0704170876d01160aa4069857d028604ca039c0710002374a038c03705f200ae005802a80d329fc235402b80563f2c00080e7015a15e4029844d09c6441c60a90a904e633d42ab83c12ade24bc29081491df900ae015834b00d100ae015806980023752015c02b01ce014c0518fb28057039c015862d1fdd00ae0158f4700a63bf400080ad01ce15e40818001015a039c226905b00e6441c2bc84e3028614848a98c150822027449988a909c6050c2908d0720b601c403980d5264a062c07a953b0fa500ae07380b1005618b41bb805c80573f2c01583511f9500ae6a38ceb04050006005802b057a00041168497005617540349457016e1db41ec82c4816f051c116836300ff0b8415440698056014c13b402b822e11640058053005601a490a88a70f663bdcae28ebc80d300ac08b800b1f960c7c7a3402b800256ac01580692b4211e40298efa80d3014c0348ef300d23eac22c863100ae125c951876f203202da034c07f000218bc08b805300d20a0c75c88a71e5901fe000862f022e014c02f806900fe56ac75c407f892e05ec8db93f3258901a67da8f49007e0462015c11700a643cc75c90f32b220b9c25f805321763bca00fc275017613f2000c01f00d211443188000803f00ac000c0010822007c0298efd17e63b12015c02b05ba000405c8bf30822007c48c8f8b123209a403f821e817300ac16e8001007e104400f80b91ed246cc78940b99ea221dc000402b828e0b740158001013a097c16b80b9097e08dc01a859f266e444205cc0b9087a514205cd1bf05424a5a015c2dd00563c44000803f06da46cc19b402b80562fcc000402b8056000401f8411003e3f2c36f8f788057229c00080531d8e2fcc208801f03f5000602980010172045c0a890f324fe0b9c264811d0cba3b0c0bf8cad00560f7c76341959e420f447da41519eb604760e0811c8173014c0a881bf0172088a0a8c053026b1a942d08226823b002c00081350282019490a828b063e047209ac00b00a6028c09a847900160004ad08fac826b002c7db800b00a6028e8798efc8003014c005800100ca028c09a81d902da092c145931d08ae051c02b8335012904d60008053026a06fc85d84bf22aa089a09ac0a300021a9405cc8a70681028e000805302a21a941114001801601dc0298117014605fc0bd813521e63d7c85d85670232069400087a9104a4ebc8e1830f034d028e08b80a30172045c87981c10415028e29b824b015a065400580532176028c25f876f05ce069476c4195832a43cc22c800b049605ec05182d90ede50cc7ce419584de48643be879d0f7e)) (q (ReplayFast.packedGroup 6 0x4f4ca3e40b1816602c4009817a8163030423292410312188c2bf84ab28fa0becaa282732a9a140413380b122f2071c1f380e71f220d947f840c1831205f42bf80c082fb0b540bdd2410bb105de33b86e682e70f9c3f6414b860601ac41d40e58e16063c07240cda1365222000c43d08a60002032c0cd00c904d615e80cb025d0446220859281cf1bbc36c89cd1ea1038e1df82ca81bf49b4072871081ab0984830801a819b04f400d40c9804605cc66240b98d020baa054c65926bd01060b4912880230104154813100360044635884d0151029e9ab91de8023009c00880b90262029c00d884d03ba133c05384bf0336089c05a92da8173009c06481310036004442681dd014e133c90a8227058208fc066891a8023066c09880270b4203540ee80410552097c00d860d014e12fc031945122764a8c21e859f0eea40ec008921519564cb427384f1035214cc05c81bb02950046098819b0b42009c06a801100820aa412f81310b42077406480a7097e44ec2cf81ed0b960214a288259003604f421e92a30c1a018c26584d11252197c36e94870692037c8f186fd2b5d037e3ba903b23be1de427e811081ab077405384bf003653349889450819304c400d8013109a077406481d3004d032606481310036004c426813503b9032609880a712361dcc3c48775207600f425f91b90a5e067c4cc4041808204c2061d4cd01c5010602080a7099e006c09e81dd249604dc061801a808301041a6819b019205bc008801b027a0d342d089a48193006c92580a88083006c09e824700c2010482881dc80c30934124806081870774426801301a902a60e981dc8083066c208801183ba004400d8277098a03248f780410262039c8b3906d00de1e1c80a88db02e2030c054801304fa09b2054c43d01bd0106262884d002602a4020828c81cf04c4a55906c802317ec0ee80e70262006c008884d097e02a40bd856723be05dc41590b10ef24a8c0c1417b81ce04c400d81dd109a02a40bd818303724a8c90a877909fa042a0bdc0e7026207742fd8011097e05ec020c0412546266496d8773033e0d620bdc1dd01ce04c400d884d0152009a073c1dd00ee039c13b92c120da05d621e94ab00364d4409740e781ce0772000c0011789058e0008e8682b3000473341518002396a0a4c0011ca504e60008e5482670004653412b800239aa093c0011cad04760008e588233000472e4113800239f2081c0011d1103de0008e6c81bb000475740d380023aaa068c0011d0903160008eb0814f02ec00d80d30023006c09e813701a2009c06285d50176034406a82a9003604f4032824b01ba03dc3e287770ede1dcc3ba87790eb240543c4903b09fa40c400881cb23da078c0888081109a11440dc825f014e31ca07bc1d9041e00fc0c640dda42a02ec3e2877901ba13f40fa40dd8036213412587c50eee1d6481881cb0f9604f4032826b01a2097c06e81671702039e262827681bb006c426825f0c1a4854a7b82d7028e08dc13f93970b3e085c3ab8299087a4c441e2838902724e32062c0bb01a20354154801b027a0194145814d051a1f14426804704961dbc3b98775202a1e2481d8081032e0b5c0a3823701fa167c062875723ae037206fd3510281037621e814126a2096206ac0d5029a0a343e2803f0ede405400d89510f7a05c41338cf681ab0354097849309f50356124921500060fd408040d3802621340ee40d181761e9400d40bba2aa094205cd4fd03da54840f940b58462159c11d40b18d92501204ccadd052e2bc200dc0010035024e010801501ed022e01089fe807300e406e407580023ab2039c0011bc9017e0008ea880b30004732405380023a8a027c0011ce900a60c4857f279651f4af5954d050a54ac28081128017388c2208e2e8003000402f936f00be0344027800b017200a4137808b0169013e05d805f0af2002c05c802900a63ff43bf88010df61df43fa842500b2066c00080b101260c1c02780d30076110403892c30cce1dec20b859f09aa047c10b826103e612fc911404fab9a11ec04c804f08a601d403940d3817209bc014819b1f6a06542b9939a812702ec02f80012b9a002c05c802904de024c6eb40d18c52016205dc0bb00b1014e02c805f0c52000402f80d12b9a034c0298dba81a702e4005826f005243dc3c1885501a6024c7e640d380be034405c800b092e0352068c0590172002c13780290116017c31480b581263faa029c05f0172002c24b844d00a6416c2da805701a1016605a800b01a602e487b802900b23e441e487830f961bd202cc0d301be016405c84970052000402f81752b7e472477d80c521e6012c0b183531f61037e05c80d321ee1e0c42a849700be3f2406ac60500a5034e000805f2b9a374a05ac08b1fcd024e2b983d12735002e00580d30002017c05a95cd0052037c7bd85730172125c0ba86511b52408c763400b8162002c014819b01be017c05a857901a60e4c000828702c63dec2b980930171034e000805f016a15e401480df1ef615cc0cd847b0132049c069916f1ea20f341fd86d3188a44ac374867725161b147b240d380be02d4000847b0132049c2bc8cdf0052066c058830701aa114c42980d306350356000805f016a573405c84970052039c75f8d8308060352073c00100be02d4ae680df1ef602e424b80291146) (q (ReplayFast.packedGroup 6 0xc7f3805f0c5a189c7f7800100fe100c018813d00ae00dc8ab407f8052017c31693491f61017e05180010052017c1478aff00fe4a24666814f07de021411594ad2a364cd427f8c72810b00041478aff00523334944806f067e10ea03fc0010552017c9448267000204f402b8b7f0061017e1288029000604bc0148003103200c404d807f0002026c02f80c3027a064401480850c5607d4aea80d910de1fcc3a6810a8137000409e81910052000c018805704ba18ac09f809b0aca0aa4042814d10de241c1128196810b0a3c57f80850dba03ca02fc0010baa04f40c8802900062064018862b025250dc1708565104a0aa429784bf22aa54f40ee886f04ed00a6014805f025902161478aff04aa01548aa93b1010a44f202fc029014e004c02f82bc814f00a4128405f80be029c0eb8000814f00a405380c5025d017e000805f0053006c0008031013a04f402b8041016a02dc23b8be908a600a48798627030218b46238167157e2b147f78603155a0a9c00c810f0a12560446440c5800200c409e8057006e175408040599576016454940b7a1a618b405a80410c5e02dc3b787730eea1bec3fb903b1f620314064c5671fcd03167f380010062100c40387fd027a015c01b8fc900b6110424692a70fb2440c15d8ff123564d8c26b84c3236a1b3c3798cc0816f0004018813d25460e3205ad591014f00040e180a70c5a43943178fc9016a434c7f785370002123c09e80570062110402d8037013e514415691ab0ede1dcc3ba86710ffa1bec81d93b72976055c3338ff10b1a12bca9c86cf205902d6053862d1f61029e128812d000200c409e853703ba05d405b8401014e09542cf94b105ae0b1c02b80b50ee61e2450f8276816f1fec3bc80b5a54600c2053c2a9003e00c2051c2ff04a100c6018936f006218b4724405d81f20002020c001037a0afa018c0a7004e028c0209541289e00040ee813d00ae08c4113906d033210f4018935101690106000944f0146077400b804d051e2bfc154804105660cec062805d00de4a2405b81bd24560a9c21d82d3185d031600082a9027a015c312904102f21bbc11a837708b60d0c3698c3a8147000400b8253051e2bfc9cc93c705520acc91f80030476028c11382f7058102de00d800102f201340ae40a7a0b2009a04dc1410da60934a404075921a0002039c037014d017e0e6810480bb041c0004019956a0064554405983462aca029ce411e7e3eac7e1958f1de5013e23d89f10006200a015d0e50001007e000824d0055006e04d8001816e017c00082fb01a500060298075003617ec000811700b2007c731804e803f006c2fd80012b56007a029c01b0c52017a00fc01f0006016402f801b0c5a0bec314804f01a603540738072803f007c17d805e803f014c00f80c5023a034406e80730036000402e843d022e18bc023822d204a025408f80c9048e16c42b28567025503769b7801a818b014c00f80c502a2058c000801b08b2045c07b807308f604cc7bf88252baa037207bd44302b1031606a807300a6007c0628127023204e401f80ba818b035403980c5020603dc48d87770ede1d6418585d5295e092c88240c58002006c08b80d500e600f42628130803f014c089801f0036188c25f80b705f6031481c81508227044c00f41338ac212aa089c113016f02dc03941138036044c08b8000822712fc08981590ace4b6c0a84113803611dc22981130b5e107a098c01b014e052496d85650c5204aa089c0490001007e00d8453003d0406abd91368003017c00d805701a602dc0398001019618b402740f388fa097c2d79155227e17e2000c05f00a6006c00180b700e6034c0f3800100b218a4073ce6300e9036ea64853b256502de06a805e81631dbc3ba90150f5a4842057c17322f1015e6e980b71ada02bc6d380b100ae36640088e630c52375a057c0571b3218b400840578262000c6e582fb0c5218b405793491b66015c6d380db112a36aa06dc03f08063e4cade8ddc80af015c0018dca80af097c0988629269236cc05b82fb0c5a369c02b80db1ae5015e2b28057007e05942c2824b17064d540af8d8e80af02dc02b40db807e377405dc24b031902c617d8dd4815f02dc6b640ad963a4fbc55d405782ca35c2015c03f014a1ef43b78267202a279c52040298b062fa200ec24b04d6015a001c01d0162034401482fb0005009610d93e90159000e00e80d304e602ec00e811d028609fc00e8133015e00a406a8073004a11e4001802b022502ee00e802901aa01cc01284790afe552425540af803a02bc02740b1ab220092057c01d004a18b402f4057800a0a6a014c01d00bd009600d801d8f6e015ca3e857f003a02c40c48025015e00a2059c03b088244d202bc01d0f6e0d2200ec1890b025514059801d04e64d8402b93f50c5e009202bc50121510096a3e81892bd602c4142401d804a015c05980b1099a138c25881890b0255145c8801d0dfa1c0414885a90cbe119c37f92e30b960bc46094057817600963db802520b21762012d19b02624974037805701661354058802524ce077409880f301ce0a34080848f088248b406d40f3844203cc1a2865b2975039e01d93790ede1dcc3fe86fb0fee0414060c03b088252ec424842c804b2bfc144821d05460094201848f231902ce3db925d0b0206242ae87010162) (ReplayFast.packedGroup 6 0x5ec02380e701790246031818102f6011c10e82070121006e00d8204821b04340e181d50119034606881788307004413d404d80062a4c0268ab282330bc417781188303018c06e415383ae026a073c09110d6015a03bc07702a5023e03b80e680af023c02b40918122015a046c08d00ad025604a8056828b051402b417d845e015a0bdc45900ad05b622b8056828f051c02b41578406015a021c04300ad01160228056808f011c02b406380c6015a053c19b014d02be057805482a30654044402d805a06020a6c24b011104fe3948808811f018c047409180c60242046c063011904f60dd8054826f015413b412780aa089a088c0550371042602a8196820b01540b64103a7ba0152079c3b501bf0ca408540d388f6005a067c08b020205e406780d18c26082a067c08b020211340c540b98b2e16ca05bc021019e07da016c02d01c9022e08080b708f6022c9ee8016816f034405b808b8116049a05bc0b70172000c09f40b9820202dc05c8479293604042c286290346159400184790092022401d92b5097e034c0a1815f05260b6c07d8bef06fa03c2069c0d3011102e605b80890172034e00f81a8817304c40a181010b0a000c57f815f052602bc95e930f02a24ac40d140b7828203cc05b808921c21dcc37d955b042e040405c862903450316870877520761dbc0f294368173022422091ab0b3e02e410481a8817343843ba903b1f11029697c940b01c5022e04480a5017203cc220808a8173029407980d702020224088920101a6013c09e40a5800604fc08080a508f6526c0448893260621bc0d483ed0345029604480f302220342045c08922be1fe481d94dd016d022608180290201020e0df821c80ab0154128406185ae0e4202ac055020a01bc0288061002601d40cc81fb030607e4aae817c80cf0044096406180c2009c00980658202019402b80030269018682c818903ba4f9c082805580aa41641284055804e01840ad810100aa04b4008803700b601dc21281dd0882116c04f94510ede1dcc25f87fd0df61fdc33380c1057a047c26a95d51cc6146c097857b02510186adc825080ab015403280570006094463a95b900c204dc0f180cb0111018600995b90299015609c81430822062463a8003084a004c40c806500ae110401d805b0b0e3d8c154805508b6146c26a806108521ffc3b880a507ea0a3202ac06500ae110425f818918ea5144013404d838e069200bc0b90106418483c862302ea01dc82c804d27b2019c045820100aa3d1400b81f510b62c9c5878b250e2e573a02ac0b90106418483c862302ea02fc03b9059009a4f64033808b040201540ef81571241015603380b90af212a483090790c4605d403b9059009a4f64045820101be031428a805481bf05d407680c5818a3d1205cd06120b201349ec817b048e3e447e483f51fdd022e0ae8be30dde17dc37686230d06028c03f80e70116087200bc1f51f262c9c5928717002d019e11c907880ab01244904029a1e604242d7802900aa39241a680b90336479202ac1090b5e11dc02a93d91f21015608485af1c9200a6ac8847700aa114c20e84bf021216bc05c802900ae01cc7f3400181be000200dc01b00cd03960728000815b255c0004017802e02b210ec01710760002105cb03000102be0578000840b52640004061802e0182016c01b0059080e00b82dc822b005c08a420180360da20ffc01b06bd003e00b800e83fb005ca954181803606020fdc017261a0002074c01b01d1020e041800083f3542400041f7919200020fac017079907b615f800083cf005c3b141e1802e0a7a0ecc0170cf9075e00b8a5083a7005c4f641cd80361a220e5c01716a9071e61480008387006c34241c180360ef20dfc2d5000106f6af58000837756cc00041a9802e3d420d2c017140d068e00b8f7a833f45e4000410f821e00020cccca90001064e914800083230abc000418fa65a00020c6d1e70001062e00b93c900010626000801704d9061ea6680008307005c966800082ff452c000417d803643b20bdc54d000105e6944800082eb005c9f74163803617320aec01b0b89056694a8000817f02fc0004157802e22a20a8c0171ef9052e00b86328293005c663406d80da0002035c06b0001050600b8f76827f005c7b9413d802e3c3209cc017069104de00b82228263005c673412b80360eaa075c01b01d5049e00b8ec4823b005c6564119802e0a1208bc2810001044e00b83fa8217005c1fe4107802e0fda081c0171eb5040600b813681f3006c0f040f7802e0992079c0171ec9039e00b823280c7018c0004033803600ca071ca41000102f605e800081bb412400040d9831e000206ac1870001034e00b8dfa81a3005c708406f80de0002062c017079a030e54e8b1b00f22b5a014c455005102e65eb847722d23d1205bc0171e1d02d600d80b8814f005c1fd86db06a9026e00080170135028e000801703ee4c940e8883a81372e8c662883a810b000400b814a80ff000403682072091017e00b82f105fa0ff202ec0731ca1012600d80010f16038c5204031802e092c7bd402980020124031847705ce12ac284808e802f017c3168031002e2fe403f401780be18b46a2800100be18bc01483eb00fe091c00b93490c5a01741478aff229608aca5682cf14be32641099499071d01fe02f80290c5a)))) (q (q (ReplayFast.packedGroup 6 0x12405280bf022e471c38686550082129c30a85210a7e038a030c0050d2e013c04c810304e61c4c2bc8109010e01840ba81c700be0de48e380930a42155405e4061809e1c4c08180050212021c2bc809900d6402403080890aaa14840778518811306f40ec80e2810f03dc04c406b824203944d940058206013c04c8713000a01ac0f48579062a08542f884a7016e02d402880fe80d70e0408940058206013c022809904e61c4c08d8361038e044c02f80b3000a471c03586b4808b05ec022404f812a040c0148713009e021c02480a5022e1c3432a8861094a0344253933e810f013c0448099010e1c4c1b0817516dd01ae03c808f1549013e0448099009e015c043871301b601ac0b3810c80d704ec389808701b61a5404a80890132013c02b8273014a02fc08b830902ce01ac08580dd017a07ac0ed81c082770c9c389808701b602540448099009e015c0b3810b8e260e441dd810c81b70cb400e4095811202640278057010e040c389857901be036c55d801d065a108a044c099009e040c3898381071602242bc8ab315761c7c3938ac51582042409f4089809e02641c58381010e022438981030242025425384a503d203cc00c810f066601da04ac10300c605ec05e819912d2427c0798094811305743898099009e0e0409085f102ee0e2c4b4404f81321c4c4d981030e260224085847b009e0122085c0890e26021c0898099020605bc06d804908f203da06dc1030af216e2044c713010e044c07c816f0219021e04c81030e261614043808901ab26cc05c81108113021c0818585000602643898057028e04841c58089158a1c7c55d4089820609cc2c281c9038a03545d88695027601b406e8267029e00040448157176e036c0854147820600a400080870b0a000c3898111009211e47d84087820600042c28003013209cc3898087028e0f9c1c0814501e21a5403ec19f00f9051600186970289051e04380990e26040c0e38585020e26cc19680f10173000c024847908f603da043c1030006000401480870aca3eaa043c1030b0a000c0d680bd004606dc38981c701320dfc083832d00ea005407482f313660aac01480b90a3a2184461808681731c4c08181c7039600a427784b70c92129409593250bce02e20a2c19f0149029e1e880c2804b040c0148713019e0d54053802503c104de1e880251e4503961c3838b032609cc34b81090d72039437380bf0e0e1a0433f830901f60cbc5f341318c86193437341178782045c0714121a7fe23bc071411182222c9c5928717163904460888b4f0e4a2d0a088c7190e3e2d02086cac515661c64561405784c6034a022c147008a015a085c1030002000c139802918f638840cf86f31c4d03ce1398695066203ac0734099820603cc57a809915d21c6438f871d15e62bb457890030a2a12a4085409981e62bd404c81030e260074002832b065a042c578871b09522bb2079c71301e600b6016804881e702640818713094a043457480f3003a0cac085410d8206129c57684790e4e1c94578813f15e5042e54a8ad315d601e404a402d805a1c1c0e686150aa6038a084c479015f0bec0164099820609cc3898003000202240578af50d2e0eec052804902b2067c23c927715e62f0c1f3838f15d20c8c1938723013102be37880af0b0a040e389813881970444065810881f3416406940df8006059a06dc037208502ce17a8301021502be5768af50e361c7c38b8af115d20c4457940a981a63922050c01b0729023e1a6801d065a0de41c08aa115325654551407d80522b147da8fab0de63eca00fc06d00c64a5c6628323011d00760e3810a80133bfc72691d51f9900160e380de8003066c0ab80cf0b0a000c1398029003a01bc0c3837502f2113410581ed09ce0664004800504ce08445a980d1027601f494d814b003e194c35581730002284c3a7407d878a0f9c1278f90803f4a6c0a580a906d500760ab80030052007417d8fe71f920ddc02d848d003e3bec84580db0165007e17d8d4504e6040c0578009003e3e4200ec157033601f400e8fee80fb055c001807d1a8634fc7f383770926010c3f7800880fb066c00ed059000900260cd80f902ad001607c80cf004a0014004847900760dcc17d8fcb1fd2092c9bc848d11b2465c050876f0ce208643fe8ffb26c50016002800988f2526a002c5d50c52206c01d840304964de4002801d034209ac46c91970eee1da410d82190ce2167c3ac824304820e6c00481cf00fa168c08f883d021a34e47f582e5079604847c785c11de50436249918c81f3009406780f91c82392431481651c9903e672582fb1c91009601280031c05035e10b811f2a390096001802b1e5a110499880d70006033c12588d929121dcc3fb86fb0ede1ff480a85371e5a016c33387d9004a0302075c07f011d034e021825081570044046c125026d010e23d808d20be3bec5e3808d00863e4401483751f620ddc449408d81a6010e5e38f9108f6018c0c08043017a066496580ab02c6043407c804f028a04c410e81d7041a03ac046413184ce188c098818c828b05140be808c826304c41b28d5881f3018c05e847b008602ac08680f920be07da07cc063017a11ec02180ab178e04349658199030205a40d5808d03ae03e430786e3025506261288189048e41820c4ce4904960502073c0630302) (q (ReplayFast.packedGroup 6 0x2c0fa950d00a20b5c01c806f030e07b401584e11fd6003401b801b00ba027c2b384bf0161006e139847900361b94012401b85ae006c64b4039800e005c00581f52a1a00c40028007002e002c0fa82d7034601140148037013e1dcc37d87f7006a00bc7da4035800a3f32017c037002a01c433380d7220500b6002844d1f9900360028007002e002c0fa950d1c99002e00b8007008a18a406783c91f22002ca868e48801700a43148fb1002e001c02292a30ede40543bb8759013a188c0678fef03120614818800b001a06740aa400b805201147f3802b1f623f24724803b22e6199a003c0070b06005c003802f01f200b401480351be60494836843d0016188c0c780750056392c26a817127aa390201ac0f9002e066c003802f019e00b401494890ede1dcc3ba90150df61e2481d80350072014c0408017078a3b84333811f01be016201cd443196e32cc0078ee0806b001c037820b02f20844311821c806709cc014858302f6039c321864f09a60ac2017c0070c460242003c007005e034c018c0051c9900be00290591c99001e002802f002e068c0198feb25461dd481d87730f121dbc80a83c707920f3c01880351dfe00140d192a30ee61e2437d803f289613143e781252b1e00e40708007018e19cc03d82c904321f34172802b1a4500d6040800504e6330c0734033805e005c00294431dfd00be01480170336054200bc017004200bc002800100523ed2017c01700420004016c62900523ec2011c0051f69008601080f9004d00860ad8065002d007e09a8100803b02ec1074017825a001400b8f48803300147a440178c523d1200ac0cd2ab5003e87087730fee01cc01b84c1018a01c2002c005048e040c389800f002a062423c82fb005a007c01180dd017a066403f815303e6011c3e98021003100560178033002a037400b800502061c4c0c4847905f600b408c801d06c100ce0078005048e062417d809b00fe008a017c00f000a091c081871301e61f4c0f94019802e040c4b184a9035e06cc00c4021817a005c0da81ad01e1003e00282470206005c389818908f20bec2d6802d005e003c00a81ef01ba02f410e81190042017c0e981ad0141008638988e9004100be3898103000a062423c802d002e0bec03f86ad043a018c075832906c1003e0818005048e062417d84790e26003c10e80631932033c3e9802f038e0c840fe810706f62d72017c713005a008600b8360801f040c002824703120bec042871308f216b403682f103a2037401988e903e200bc000800f0dc60082007c713020600140c48479005a005c12382fb20c200a416b835b022a0534007831c805f040c0de830508f209cc90e82950043178c0954017800a091c0c4802f017e01fc00b85e90135005e389802f05e223dc00b805f020601fc1818005031211e40168021048e41840238051019e01dc0f484a9014e380a017c103000a062423c815d0e26091c4ad802385f6007c10e4021800a008412580ce804300140a68103000a005c13980210496052407340218206018c05e81710d9a15cc010945f04e640ec29a84c5008a0474073402180d24a8a00bc005048e040c389801700420584a35402182061c4c0028001005200840a781e70b0a000c12384790bd2179409581ff012e1522010c7130206001401085850006048447b81e88043161400b8003024200041398029038e0e0c1be83e7004206c401182db01f6024c265802f060a193409890b5010500be0018273031211e4012d19303fd008e014827300021614001802f00f9008600181bd02fe1a6c5b08d00802f000c4a586ef08f217940ff400582061c4c04c8005002e008c01083811365008e13980b907ce0512010c0170e26040c002804f028600840af82db17de16140784021802e02643898103038e072c0028585009e050c00080030052041c19680f1035a01d405e8021002a008c07e80e909e62b347d54017809e0014081858501321c4c14980d4800b026400285f1004a1c4c002809904be044a002c00501321c4c00b817526fa036c0818713006a2dba00bc0170206001402780990e26009403586ef0716014415b80b70af207a4285851701f5009600281030e26010428880350221005e00280990e261f4c012801728060106081871306c200d6252802c802f1c4c04c8017004b0de408940178206013c022801708f21c4c3e98099004a0e1c0578360804b040c23c871302d600940248968802f040c23c804f002e0112002c04f0132040c389800508f604f49b6905d006a03b407a804105f6179c3e9812b010a147c25b84ee808300140218102806b040c002847b09561c4c9b68049009e02dc04c80571366044c02583610a2a141c07e4005809e0264389800501b600d402080b700c2043c28a850f02220c5410a80ff002a07da030c04f02060114002871301b600d4020809901e6018408885070fa6013c05b8bd480c30c5400c4041809e026408187130af204448548315042a155c27a850301f500d63898103000a036c0278045006a15e408490a9010e03cc02080610a0603642ac406181e61a541398029238e02fc385821305ae014405140418206033c0148137018500d634a8273005202dc02480a508f202fc08b91c70e1a00d428384f51226084c30a819101b90016081804f04e61c4c002869700c2) (ReplayFast.packedGroup 4 0x146a940118af2000a006c003000e02a4008842501160034220805b000200dc7a28d431a7e563c00a9489001e3beca28821904361dbc3b987fd0df61fdc0c48667018200bc091883f058e0b5c4118f910fba0ce4a4f40119f92001400180110c463fc2008c00301520034000840300263fbc00884930282350c69f8f45291233bc0394013800600ac7f340118006001c0f684d5005602a40068001092605047a280c9291229c43bb876f00f21f2c40380ad175500367d8800b8052000e00280550016000c00980210022005c07c800d04f1005e05580208027002c00180670016000c096808d00aa002c001809d027200360b380071566002c0c9800300aa013454983e900ed002e128800b001a07740b690c8801b002c12890590026055c0c18011020a0404145803d0039002e1289059004e0944009801e800f003482c801b0016001c0069059004e001c00b8101001a004c00880cb002e001c008802500e604ba012c007001a12fc262915503b9006e00280070251003600280070252003400b819b000e034c02a8166801b0034003801700222a4c0928126801b005c003801102020f2402a819b021e01dc35583250731002e0028017000e004408083c900aa066c1e281930af6059c02c8077064a1aac1ab4007800a001c00b83c5008a))) (q (ReplayFast.packedGroup 2 0x1104333800f22060014060811f003a12fc01784d50022488a005c00d0046002a013d0590019000e0168002804b011400140238c52000a004c03300050016002800880030004001402184e6039c001401f8266000a00ec0051fd5006e23c8002800f001c0d34017800a353200ac0051aa1002e00580228027) (q (ReplayFast.packedGroup 1 0x6401894890eea1eb40028003006a007c03a8171000d0016013800b0002033c0068023006252243b987f70df61dbc3fe8015002e006401d842500b6) (ReplayFast.packedGroup 0 0x400180250011000e000801300410006013800d0036033c011800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36041 : (runProg 6 (evenMask 217) (s36041,get4 s36041 0) p36041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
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
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h14 h21 h38 h46 h52 h54 h72 h77 h82 h85 h103 h108 h110 h116 h120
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
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s36041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4524,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z5462,Z1659,Z1659⟩,⟨Z2821,Z6941,Z2821,Z2821⟩⟩,⟨⟨(R Z166 u8 8),Z3882,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1194,Z4704,Z1194,Z1194⟩,⟨(R u101 Z1941 101),Z6070,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2978 121),Z7129,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z511,Z4112,Z511,Z511⟩,⟨(R u91 Z1389 91),(R (R Z4824 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z6552,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3247,(R Z7290 u54 54),Z3247,Z3247⟩⟩,⟨⟨Z749,Z4332,Z749,Z749⟩,⟨Z1541,(R Z5093 u14 14),Z1541,Z1541⟩,⟨Z2471,(R Z6745 u54 54),Z2471,Z2471⟩,⟨Z3386,Z7688,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4560,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1762,Z5590,Z1762,Z1762⟩,⟨(R u120 Z2889 120),Z6996,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3995 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4748 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6134,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z3074 u52 52),Z7151,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z567,(R Z4160 u14 14),Z567,Z567⟩,⟨(R u91 Z1421 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),Z6598,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3276,(R (R Z7449 u52 52) u116 116),Z3276,Z3276⟩⟩,⟨⟨Z787,Z4386,Z787,Z787⟩,⟨(R u27 Z1560 27),(R Z5127 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2562 u52 52) u54 54),Z6820,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,⟨Z3446,Z7743,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4598,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R u57 Z2929 57),(R (R Z7027 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4024 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4765 u8 8) u14 14) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2122 46),Z6226,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3142 121),Z7230,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z603,Z4220,Z603,Z603⟩,⟨Z1477,(R (R Z4887 u8 8) u72 72),Z1477,Z1477⟩,⟨(R Z2403 u45 45),(R (R (R Z6690 u52 52) u54 54) u116 116),(R Z2403 u45 45),(R Z2403 u45 45)⟩,⟨(R u120 Z3304 120),(R Z7480 u54 54),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z825 u72 72),Z4430,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),(R Z5163 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2633,Z6855,Z2633,Z2633⟩,⟨Z3522,Z7775,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1140 82),Z4648,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z5994,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨Z2946,Z7072,Z2946,Z2946⟩⟩,⟨⟨(R Z485 u14 14),Z4066,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1365 27),(R (R Z4798 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),(R Z6481 u54 54),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3197,(R (R Z7261 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z711,Z4270,Z711,Z711⟩,⟨Z1518,(R Z5065 u14 14),Z1518,Z1518⟩,⟨Z2435,Z6719,Z2435,Z2435⟩,⟨Z3337,Z7652,Z3337,Z3337⟩⟩,⟨⟨(R u82 Z921 82),Z4476,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1640,Z5370,Z1640,Z1640⟩,⟨(R u101 Z2740 101),Z6891,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3599,(R Z7815 u54 54),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4532,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5479,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2831 u56 56),Z6972,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z177,(R (R Z3975 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1198 u85 85),Z4724,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z6086 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2982 121),Z7135,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4120,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2262 108),Z6566,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3258,Z7425,Z3258,Z3258⟩⟩,⟨⟨Z759,Z4358,Z759,Z759⟩,⟨Z1545,(R Z5100 u14 14),Z1545,Z1545⟩,⟨(R Z2485 u110 110),Z6759,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3415,(R Z7702 u54 54),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z4570,Z1021,Z1021⟩,⟨Z1787,Z5597,Z1787,Z1787⟩,⟨(R u120 Z2899 120),Z7000,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4002 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u120 Z1236 120),(R (R (R Z4752 u8 8) u14 14) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2054 120),Z6162,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u108 Z3094 108),(R (R (R Z7167 u52 52) u54 54) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4170 u14 14),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z6615 u52 52) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,⟨Z3291,Z7453,Z3291,Z3291⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4396,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1570 27),(R Z5132 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2577 82),(R Z6826 u54 54),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3469,Z7747,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1097 21),Z4614,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1846 108),Z5745,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2933 121),(R (R (R Z7031 u52 52) u54 54) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4032 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1329 u18 18),(R (R Z4770 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2145 108),Z6316,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3150 121),Z7236,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4232,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R Z4896 u8 8) u72 72),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2412,(R (R Z6694 u52 52) u116 116),Z2412,Z2412⟩,⟨(R u120 Z3308 120),(R (R Z7485 u52 52) u116 116),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z829 u72 72),Z4442,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,(R Z5175 u14 14),Z1620,Z1620⟩,⟨(R Z2644 u116 116),Z6862,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3546,(R (R (R Z7791 u52 52) u54 54) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1151 21),Z4662,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1893 101),(R (R Z6016 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2950 57),Z7080,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z492,Z4078,Z492,Z492⟩,⟨(R u27 Z1376 27),(R (R Z4802 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨(R Z3207 u110 110),Z7267,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4286,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1527,(R Z5072 u14 14),Z1527,Z1527⟩,⟨Z2443,Z6723,Z2443,Z2443⟩,⟨Z3352,Z7658,Z3352,Z3352⟩⟩,⟨⟨(R u82 Z925 82),Z4486,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1645,Z5417,Z1645,Z1645⟩,⟨(R u120 Z2790 120),Z6899,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3614,(R (R Z7844 u52 52) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),Z4544,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨(R u120 Z2837 120),(R (R Z6978 u52 52) u116 116),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z3982 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1202,Z4732,Z1202,Z1202⟩,⟨(R u37 Z1971 37),Z6094,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7141 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4134 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R (R Z4839 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2266 108),Z6584,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3263,(R Z7431 u54 54),Z3263,Z3263⟩⟩,⟨⟨(R Z771 u77 77),Z4370,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1549,(R Z5110 u14 14),Z1549,Z1549⟩,⟨(R u57 Z2499 57),Z6782,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3433,(R (R (R Z7727 u52 52) u54 54) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4582,Z1032,Z1032⟩,⟨Z1801,Z5655,Z1801,Z1801⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z7006 u54 54),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z300,(R (R Z4010 u8 8) u72 72),Z300,Z300⟩,⟨(R u120 Z1245 120),(R (R (R Z4756 u8 8) u14 14) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u121 Z2093 121),Z6198,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3106 57),(R Z7171 u54 54),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4186 u14 14),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),Z6622,(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46)⟩,⟨(R u120 Z3295 120),Z7459,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z809,Z4412,Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5141 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2587 82),Z6843,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3508,(R (R (R Z7763 u52 52) u54 54) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3820,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1132 82),Z4622,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u108 Z1853 108),Z5850,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2938 121),(R Z7035 u54 54),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4044 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R (R Z4783 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2159 108),(R (R Z6336 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u46 Z3170 46),Z7249,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R u108 Z611 108),Z4250,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1502,Z4964,Z1502,Z1502⟩,⟨Z2420,(R (R Z6699 u52 52) u116 116),Z2420,Z2420⟩,⟨Z3317,(R (R Z7639 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4450,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1626,(R Z5181 u14 14),Z1626,Z1626⟩,⟨(R u37 Z2712 37),Z6877,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3568,(R Z7795 u54 54),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1160 21),Z4670,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1902 101),Z6026,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2954 57),Z7110,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z499,Z4086,Z499,Z499⟩,⟨(R u91 Z1380 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),(R (R Z6517 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3211,Z7271,Z3211,Z3211⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨Z1533,(R Z5081 u14 14),Z1533,Z1533⟩,⟨(R u46 Z2450 46),Z6729,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3373,Z7665,Z3373,Z3373⟩⟩,⟨⟨(R u82 Z930 82),Z4506,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1651,Z5431,Z1651,Z1651⟩,⟨(R u120 Z2794 120),Z6909,(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3620,(R (R (R Z7850 u52 52) u54 54) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,Z4552,Z995,Z995⟩,⟨(R Z1735 u38 38),Z5521,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2850,Z6983,Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3988 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1222 u8 8),(R (R Z4738 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2011,Z6109,Z2011,Z2011⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7147,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4150 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R Z4848 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),(R Z6590 u54 54),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3268,(R (R Z7440 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨(R Z776 u77 77),Z4378,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1553,(R Z5115 u14 14),Z1553,Z1553⟩,⟨(R u121 Z2525 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3439,(R (R Z7737 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1053 21),Z4590,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R Z7012 u52 52) u116 116),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4018 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4760 u8 8) u14 14) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R Z6221 u54 54),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3132 121),(R (R Z7198 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z596,Z4210,Z596,Z596⟩,⟨(R u13 Z1450 13),(R (R Z4882 u8 8) u72 72),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2388,(R (R Z6675 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3300,(R Z7465 u54 54),Z3300,Z3300⟩⟩,⟨⟨Z816,Z4420,Z816,Z816⟩,⟨(R u91 Z1591 91),(R Z5155 u14 14),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,Z6848,Z2613,Z2613⟩,⟨Z3514,Z7771,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,Z4640,Z1136,Z1136⟩,⟨(R u108 Z1862 108),Z5958,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2942 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z475,Z4054,Z475,Z475⟩,⟨(R u82 Z1351 82),(R (R Z4789 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2193 u44 44),Z6460,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3186,Z7255,Z3186,Z3186⟩⟩,⟨⟨(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),Z4260,(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45)⟩,⟨Z1509,Z5039,Z1509,Z1509⟩,⟨(R Z2430 u103 103),(R Z6708 u54 54),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3326,Z7647,Z3326,Z3326⟩⟩,⟨⟨(R u82 Z913 82),Z4466,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1631,(R Z5192 u14 14),Z1631,Z1631⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6881 u54 54),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3574,Z7811,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨Z1180,Z4688,Z1180,Z1180⟩,⟨(R u101 Z1934 101),Z6058,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2974 121),Z7116,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨(R u91 Z1384 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2254 108),Z6534,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3234,Z7286,Z3234,Z3234⟩⟩,⟨⟨Z729,Z4310,Z729,Z729⟩,⟨Z1537,(R Z5089 u14 14),Z1537,Z1537⟩,⟨(R u108 Z2466 108),Z6737,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3380,(R (R Z7683 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u82 Z934 82),Z4516,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1655,Z5452,Z1655,Z1655⟩,⟨Z2804,Z6916,Z2804,Z2804⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4526,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5463,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2824,(R (R Z6942 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R Z167 u8 8),Z3883,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1195 u85 85),Z4706,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1957 u110 110),Z6082,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2979 121),Z7132,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4114,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1390 91),(R (R Z4825 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3251,(R Z7291 u54 54),Z3251,Z3251⟩⟩,⟨⟨Z755,Z4340,Z755,Z755⟩,⟨Z1542,(R Z5095 u14 14),Z1542,Z1542⟩,⟨(R u108 Z2478 108),Z6752,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3388,(R (R Z7693 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),Z4562,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1763,Z5591,Z1763,Z1763⟩,⟨(R u120 Z2893 120),(R (R Z6997 u52 52) u116 116),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R Z3996 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u120 Z1231 120),(R (R Z4749 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6136,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z3075 u44 44),(R (R Z7163 u52 52) u116 116),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z570,(R Z4162 u14 14),Z570,Z570⟩,⟨(R u91 Z1422 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),Z6599,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3277,(R Z7450 u54 54),Z3277,Z3277⟩⟩,⟨⟨Z796,Z4388,Z796,Z796⟩,⟨(R u27 Z1564 27),(R Z5128 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),Z6821,(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩,⟨Z3447,(R (R Z7744 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4600,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1825,Z5735,Z1825,Z1825⟩,⟨(R u121 Z2930 121),(R Z7028 u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4026 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4766 u8 8) u14 14) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2134 46),Z6232,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3143 121),Z7233,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4222,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R Z4888 u8 8) u72 72),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R Z2404 u45 45),(R (R (R Z6691 u52 52) u54 54) u116 116),(R Z2404 u45 45),(R Z2404 u45 45)⟩,⟨(R u120 Z3305 120),Z7482,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z826,Z4432,Z826,Z826⟩,⟨Z1603,(R Z5165 u14 14),Z1603,Z1603⟩,⟨Z2639,Z6858,Z2639,Z2639⟩,⟨Z3524,(R (R Z7787 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z4652,Z1141,Z1141⟩,⟨(R u101 Z1890 101),Z5996,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,⟨(R u27 Z1369 27),(R (R Z4799 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2201 108),(R Z6482 u54 54),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3199,(R Z7262 u54 54),Z3199,Z3199⟩⟩,⟨⟨Z714,Z4272,Z714,Z714⟩,⟨(R Z1521 u14 14),(R Z5066 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u46 Z2437 46),Z6720,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3339,Z7655,Z3339,Z3339⟩⟩,⟨⟨(R u82 Z922 82),Z4478,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1642,Z5372,Z1642,Z1642⟩,⟨(R u120 Z2780 120),Z6892,(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3602,(R Z7816 u54 54),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z4534,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5491,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2833 120),Z6973,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z187,(R (R Z3976 u8 8) u72 72),Z187,Z187⟩,⟨Z1199,Z4726,Z1199,Z1199⟩,⟨(R u37 Z1962 37),(R (R Z6087 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2998,Z7136,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z541 91),(R Z4122 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,(R (R Z4831 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2263 108),Z6568,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3259,Z7426,Z3259,Z3259⟩⟩,⟨⟨Z760,Z4364,Z760,Z760⟩,⟨Z1546,(R Z5101 u14 14),Z1546,Z1546⟩,⟨Z2488,(R (R Z6760 u52 52) u116 116),Z2488,Z2488⟩,⟨Z3417,Z7703,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1026 82),Z4572,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1788,Z5603,Z1788,Z1788⟩,⟨(R u120 Z2900 120),Z7001,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4004 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1238,(R (R (R Z4753 u8 8) u14 14) u72 72),Z1238,Z1238⟩,⟨(R (R Z2059 u72 72) u103 103),Z6186,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u108 Z3097 108),(R (R Z7168 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4178 u14 14),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2341 46),(R (R Z6616 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u120 Z3292 120),Z7456,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z804,Z4400,Z804,Z804⟩,⟨(R u27 Z1571 27),(R Z5135 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2584,(R (R Z6835 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3470,(R (R Z7759 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1098 21),Z4616,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1848,Z5750,Z1848,Z1848⟩,⟨(R u121 Z2934 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4038 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1330,(R (R Z4772 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2147 108),(R (R Z6333 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3155,Z7239,Z3155,Z3155⟩⟩,⟨⟨Z608,Z4234,Z608,Z608⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z4901 u8 8) u72 72),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2414,(R (R Z6696 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3309,(R Z7486 u54 54),Z3309,Z3309⟩⟩,⟨⟨Z830,Z4444,Z830,Z830⟩,⟨Z1621,(R Z5176 u14 14),Z1621,Z1621⟩,⟨(R Z2645 u116 116),(R (R Z6874 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3550,(R (R Z7792 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1152 21),Z4664,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1898 101),(R Z6018 u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2951 57),Z7081,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,⟨(R u27 Z1377 27),(R (R Z4803 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2209,Z6487,Z2209,Z2209⟩,⟨(R Z3208 u110 110),(R (R Z7268 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4288,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1528,(R Z5073 u14 14),Z1528,Z1528⟩,⟨Z2444,Z6726,Z2444,Z2444⟩,⟨Z3353,Z7662,Z3353,Z3353⟩⟩,⟨⟨(R u82 Z926 82),Z4492,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1646,Z5421,Z1646,Z1646⟩,⟨(R u120 Z2791 120),Z6900,(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3615,(R (R Z7845 u52 52) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),Z4546,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z5507,Z1726,Z1726⟩,⟨(R u120 Z2839 120),(R Z6979 u54 54),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z191,(R (R Z3983 u8 8) u72 72),Z191,Z191⟩,⟨Z1203,(R (R (R Z4733 u8 8) u14 14) u72 72),Z1203,Z1203⟩,⟨(R u37 Z1972 37),Z6098,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7142 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4138 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3264,Z7432,Z3264,Z3264⟩⟩,⟨⟨(R Z772 u77 77),Z4372,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1550,(R Z5112 u14 14),Z1550,Z1550⟩,⟨Z2511,Z6783,Z2511,Z2511⟩,⟨Z3434,(R (R Z7729 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u116 116),Z4584,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1812 u103 103),Z5656,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R Z2907 u116 116) 120),Z7007,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4012 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),(R (R (R Z4757 u8 8) u14 14) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2096 121),(R (R Z6217 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3110 57),Z7172,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z592,Z4190,Z592,Z592⟩,⟨(R u91 Z1430 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),Z6624,(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,⟨Z3297,Z7460,Z3297,Z3297⟩⟩,⟨⟨Z810,Z4414,Z810,Z810⟩,⟨(R u91 Z1585 91),(R Z5145 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u116 116),(R (R Z6844 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3509,(R (R Z7764 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1133 82),Z4624,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u108 Z1855 108),Z5851,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2939 121),Z7038,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4046 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1347 82),(R (R Z4784 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2168 u110 110),(R Z6340 u54 54),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u46 Z3174 46),Z7252,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z612,Z4252,Z612,Z612⟩,⟨Z1504,Z4979,Z1504,Z1504⟩,⟨Z2424,(R (R Z6700 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3319,(R Z7640 u54 54),Z3319,Z3319⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4460,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1627,(R Z5182 u14 14),Z1627,Z1627⟩,⟨(R u37 Z2714 37),(R (R (R Z6878 u52 52) u54 54) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3569,(R (R Z7808 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),Z4672,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1903 101),Z6030,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2955 57),Z7113,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,⟨(R u91 Z1381 91),(R (R Z4811 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),(R (R Z6518 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3219,(R (R Z7283 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u13 Z725 13),Z4304,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1534,(R Z5086 u14 14),Z1534,Z1534⟩,⟨(R u46 Z2451 46),Z6730,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3375,(R (R Z7678 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u82 Z931 82),Z4510,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1652,Z5432,Z1652,Z1652⟩,⟨(R u120 Z2795 120),(R (R Z6913 u52 52) u116 116),(R u120 Z2795 120),(R u120 Z2795 120)⟩,⟨Z3632,(R (R Z7851 u52 52) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z4554,Z1006,Z1006⟩,⟨(R Z1737 u38 38),Z5540,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2858 u103 103),(R (R Z6988 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3990 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4739 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6122,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7148 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4154 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2271 108),(R Z6591 u54 54),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3270,(R Z7441 u54 54),Z3270,Z3270⟩⟩,⟨⟨Z777,Z4380,Z777,Z777⟩,⟨(R u27 Z1554 27),(R Z5116 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),(R Z6790 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3441,(R Z7738 u54 54),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1055 21),Z4592,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z1817 u103 103),Z5670,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2917 57),(R Z7013 u54 54),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4020 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4761 u8 8) u14 14) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2109 121),(R Z6222 u54 54),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3136 121),(R Z7199 u54 54),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4214,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z4883 u8 8) u72 72),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2389,(R (R Z6676 u52 52) u116 116),Z2389,Z2389⟩,⟨(R u120 Z3301 120),Z7466,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z819,Z4422,Z819,Z819⟩,⟨(R u91 Z1592 91),(R Z5158 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2615 u52 52),(R (R Z6852 u52 52) u116 116),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3515,(R (R Z7772 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,Z4642,Z1137,Z1137⟩,⟨(R Z1867 u116 116),Z5962,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2943 121),(R Z7050 u54 54),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z480 u14 14),Z4058,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1352,(R (R Z4792 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2194 u44 44),Z6461,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3188,Z7256,Z3188,Z3188⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4262,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨Z1511,Z5041,Z1511,Z1511⟩,⟨(R Z2432 u103 103),Z6713,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3327,(R (R Z7648 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u82 Z914 82),Z4468,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1634,Z5220,Z1634,Z1634⟩,⟨(R u101 Z2729 101),(R Z6882 u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3578,(R (R (R Z7812 u52 52) u54 54) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R u101 Z1935 101),Z6064,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2975 121),Z7119,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z508,Z4098,Z508,Z508⟩,⟨(R u91 Z1385 91),(R (R Z4816 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2255 108),Z6536,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3237,(R (R (R Z7287 u52 52) u54 54) u116 116),Z3237,Z3237⟩⟩,⟨⟨Z733,Z4316,Z733,Z733⟩,⟨Z1538,(R Z5090 u14 14),Z1538,Z1538⟩,⟨(R u108 Z2467 108),Z6738,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3382,(R (R Z7684 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u82 Z935 82),Z4518,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1656,Z5454,Z1656,Z1656⟩,⟨Z2806,Z6934,Z2806,Z2806⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4528,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5470,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2829 u56 56),(R Z6943 u54 54),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨(R Z1196 u85 85),Z4708,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1959 37),Z6083,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2980 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2260 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3252,Z7423,Z3252,Z3252⟩⟩,⟨⟨Z757,Z4342,Z757,Z757⟩,⟨Z1543,(R Z5096 u14 14),Z1543,Z1543⟩,⟨(R u108 Z2479 108),Z6754,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3390,Z7695,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1016 82),Z4564,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R u120 Z2894 120),(R Z6998 u54 54),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R (R Z3998 u8 8) u72 72),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1232,(R (R Z4750 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u120 Z2049 120),(R (R Z6154 u52 52) u116 116),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7164 u54 54),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z576,(R Z4164 u14 14),Z576,Z576⟩,⟨(R u91 Z1423 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z6600,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3280,Z7451,Z3280,Z3280⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4390,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u27 Z1565 27),(R Z5129 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,Z6824,Z2573,Z2573⟩,⟨Z3449,(R Z7745 u54 54),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4602,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨(R u121 Z2931 121),Z7029,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z406,(R (R Z4028 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4767 u8 8) u14 14) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2135 46),Z6301,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z3144 121),(R (R Z7234 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z605,Z4226,Z605,Z605⟩,⟨(R Z1495 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2406 u45 45),(R (R (R Z6692 u52 52) u54 54) u116 116),(R Z2406 u45 45),(R Z2406 u45 45)⟩,⟨Z3306,(R (R (R Z7483 u52 52) u54 54) u116 116),Z3306,Z3306⟩⟩,⟨⟨(R Z827 u72 72),Z4434,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,(R Z5171 u14 14),Z1606,Z1606⟩,⟨(R Z2641 u116 116),(R (R Z6859 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3525,(R Z7788 u54 54),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u85 85),Z4654,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1891 101),Z6000,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,⟨(R u27 Z1372 27),(R (R Z4800 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2203 108),(R Z6483 u54 54),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3202,Z7263,Z3202,Z3202⟩⟩,⟨⟨(R Z718 u77 77),Z4276,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R Z1524 u14 14),(R Z5067 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u46 Z2438 46),Z6721,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3341,(R (R Z7656 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u82 Z923 82),Z4480,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1643,Z5401,Z1643,Z1643⟩,⟨(R u120 Z2781 120),(R (R Z6897 u52 52) u116 116),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3603,Z7817,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z4536,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5492,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2834 120),Z6974,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z3978 u8 8) u14 14) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1200 u85 85),Z4728,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1969 37),(R (R Z6088 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7137,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4130 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),Z6570,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3260,Z7429,Z3260,Z3260⟩⟩,⟨⟨Z768,Z4366,Z768,Z768⟩,⟨Z1547,(R Z5103 u14 14),Z1547,Z1547⟩,⟨(R u57 Z2490 57),(R Z6761 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3420,(R (R Z7708 u52 52) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1027 82),Z4578,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R u120 Z2901 120),Z7004,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4006 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 Z1240 120),(R (R (R Z4754 u8 8) u14 14) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2064,Z6188,Z2064,Z2064⟩,⟨(R Z3100 u116 116),(R (R Z7169 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4180 u14 14),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z6619 u54 54),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,⟨Z3293,(R (R Z7457 u52 52) u116 116),Z3293,Z3293⟩⟩,⟨⟨Z806,Z4402,Z806,Z806⟩,⟨(R u27 Z1572 27),(R Z5136 u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u82 Z2585 82),Z6837,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3472,Z7761,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3789,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1103 21),Z4618,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1849 108),Z5751,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2935 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R (R Z4040 u8 8) u72 72),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R Z1331 u18 18),(R (R Z4776 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2157 108),(R (R Z6334 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3158,(R (R Z7244 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z609 108),Z4244,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1500,(R (R Z4902 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2415,(R (R Z6697 u52 52) u116 116),Z2415,Z2415⟩,⟨(R u120 Z3310 120),(R Z7487 u54 54),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4446,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1622,(R Z5177 u14 14),Z1622,Z1622⟩,⟨Z2646,(R Z6875 u54 54),Z2646,Z2646⟩,⟨Z3563,(R (R Z7793 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1157,Z4666,Z1157,Z1157⟩,⟨(R u101 Z1899 101),(R Z6020 u54 54),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2952 57),Z7108,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z497,Z4082,Z497,Z497⟩,⟨(R u91 Z1378 91),(R (R Z4806 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2211,Z6494,Z2211,Z2211⟩,⟨(R Z3209 u110 110),(R Z7269 u54 54),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4292,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1529,(R Z5074 u14 14),Z1529,Z1529⟩,⟨Z2445,(R (R Z6727 u52 52) u116 116),Z2445,Z2445⟩,⟨Z3359,(R (R Z7663 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u82 Z927 82),Z4494,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1648,Z5422,Z1648,Z1648⟩,⟨(R u120 Z2792 120),Z6905,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3616,(R Z7846 u54 54),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4548,Z985,Z985⟩,⟨(R Z1733 u38 38),Z5508,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u120 Z2841 120),Z6980,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3984 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,(R (R Z4736 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z6100,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7143,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4142 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3265,Z7434,Z3265,Z3265⟩⟩,⟨⟨(R Z773 u77 77),Z4374,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1551,(R Z5113 u14 14),Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z6785,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3436,(R Z7730 u54 54),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R u21 Z1044 21),Z4586,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1813 u103 103),Z5658,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R Z2908 u116 116) 120),Z7008,(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4014 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1254,(R (R (R Z4758 u8 8) u14 14) u72 72),Z1254,Z1254⟩,⟨(R u121 Z2100 121),(R (R Z6218 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3112 57),Z7190,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z593,Z4202,Z593,Z593⟩,⟨Z1446,(R (R Z4869 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z6628,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨(R u120 Z3298 120),Z7463,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z813,Z4416,Z813,Z813⟩,⟨(R u91 Z1586 91),(R Z5146 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R Z6845 u54 54),Z2594,Z2594⟩,⟨Z3510,(R (R Z7765 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3824,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1134 82),Z4628,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1857,Z5852,Z1857,Z1857⟩,⟨(R u121 Z2940 121),Z7041,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4048 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u82 Z1348 82),(R (R Z4787 u8 8) u72 72),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2170,Z6341,Z2170,Z2170⟩,⟨(R u46 Z3177 46),(R (R Z7253 u52 52) u116 116),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),Z4256,(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45)⟩,⟨Z1505,Z5000,Z1505,Z1505⟩,⟨Z2427,(R Z6702 u54 54),Z2427,Z2427⟩,⟨Z3321,Z7643,Z3321,Z3321⟩⟩,⟨⟨(R u82 Z910 82),Z4462,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1628,(R Z5190 u14 14),Z1628,Z1628⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6879 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3570,(R Z7809 u54 54),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R u21 Z1164 21),Z4676,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6034,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2956 57),(R (R Z7114 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,⟨(R u91 Z1382 91),(R (R Z4812 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2252 108),(R (R Z6519 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3225,(R Z7284 u54 54),Z3225,Z3225⟩⟩,⟨⟨(R u13 Z726 13),Z4306,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1535,(R Z5087 u14 14),Z1535,Z1535⟩,⟨Z2455,Z6731,Z2455,Z2455⟩,⟨Z3376,(R Z7679 u54 54),Z3376,Z3376⟩⟩,⟨⟨(R u82 Z932 82),Z4512,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1653,Z5441,Z1653,Z1653⟩,⟨Z2796,(R Z6914 u54 54),Z2796,Z2796⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1010 u18 18),Z4556,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨(R u120 Z2887 120),Z6992,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z247,(R (R Z3992 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4740 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6126,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z3052,(R Z7149 u54 54),Z3052,Z3052⟩⟩,⟨⟨Z560,(R Z4156 u14 14),Z560,Z560⟩,⟨(R u27 Z1403 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2272 108),(R Z6592 u54 54),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3271,Z7445,Z3271,Z3271⟩⟩,⟨⟨Z783,Z4382,Z783,Z783⟩,⟨(R u27 Z1558 27),(R Z5124 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,Z6791,Z2537,Z2537⟩,⟨Z3443,Z7739,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1060 21),Z4594,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨(R u57 Z2923 57),Z7014,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4022 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4762 u8 8) u14 14) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,(R Z6223 u54 54),Z2112,Z2112⟩,⟨(R u121 Z3137 121),Z7200,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4216,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 (R u13 Z1461 13) 21),(R (R Z4884 u8 8) u72 72),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2392,Z6688,Z2392,Z2392⟩,⟨Z3302,Z7467,Z3302,Z3302⟩⟩,⟨⟨Z822,Z4426,Z822,Z822⟩,⟨(R u91 Z1596 91),(R Z5159 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2616 u52 52),(R Z6853 u54 54),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3517,(R Z7773 u54 54),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3839,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1138 82),Z4644,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1880 37),Z5964,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2944 121),Z7051,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z481 u14 14),Z4060,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u82 Z1353 82),(R (R Z4796 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2195 u44 44),Z6463,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3193,Z7257,Z3193,Z3193⟩⟩,⟨⟨Z708,Z4264,Z708,Z708⟩,⟨Z1513,(R Z5058 u14 14),Z1513,Z1513⟩,⟨(R Z2433 u103 103),Z6714,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3331,(R Z7649 u54 54),Z3331,Z3331⟩⟩,⟨⟨(R u82 Z918 82),Z4470,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1635,Z5333,Z1635,Z1635⟩,⟨(R u101 Z2732 101),Z6883,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3579,(R (R Z7813 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3880,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,Z4700,Z1184,Z1184⟩,⟨(R u101 Z1937 101),Z6066,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2976 121),(R (R Z7124 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨(R u91 Z1387 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2256 108),Z6538,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3240,(R (R Z7288 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨(R u13 Z735 13),Z4326,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1539,(R Z5091 u14 14),Z1539,Z1539⟩,⟨(R u108 Z2468 108),Z6743,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3384,(R Z7685 u54 54),Z3384,Z3384⟩⟩,⟨⟨Z936,Z4520,Z936,Z936⟩,⟨Z1657,Z5457,Z1657,Z1657⟩,⟨Z2817,Z6936,Z2817,Z2817⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4530,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5472,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2830 u56 56),Z6945,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z176,(R (R Z3974 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1197 u85 85),Z4722,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6085 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2981 121),(R Z7134 u54 54),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4118,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2261 108),(R Z6558 u54 54),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3257,Z7424,Z3257,Z3257⟩⟩,⟨⟨Z758,Z4352,Z758,Z758⟩,⟨Z1544,(R Z5099 u14 14),Z1544,Z1544⟩,⟨(R u108 Z2480 108),Z6756,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3412,(R (R Z7701 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1018 82),Z4568,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1773,Z5596,Z1773,Z1773⟩,⟨(R u120 Z2895 120),Z6999,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4000 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1234 120),(R (R (R Z4751 u8 8) u14 14) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 Z2051 120),(R (R Z6156 u52 52) u116 116),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7166,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z582,(R Z4166 u14 14),Z582,Z582⟩,⟨(R u91 Z1424 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R (R Z6614 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3283,Z7452,Z3283,Z3283⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4394,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u27 Z1566 27),(R Z5131 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2574 82),(R (R Z6825 u52 52) u116 116),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3460,Z7746,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3784,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨(R Z1840 u44 44),Z5737,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2932 121),Z7030,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4030 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z4769 u8 8) u72 72),Z1307,Z1307⟩,⟨(R Z2141 u44 44),Z6304,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3149 121),(R Z7235 u54 54),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4228,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1496 u77 77),(R (R Z4892 u8 8) u72 72),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2411,(R (R Z6693 u52 52) u116 116),Z2411,Z2411⟩,⟨(R u120 Z3307 120),(R (R Z7484 u52 52) u116 116),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z828 u72 72),Z4438,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1614,(R Z5172 u14 14),Z1614,Z1614⟩,⟨(R Z2642 u116 116),(R Z6860 u54 54),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3545,Z7789,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z4656,Z1148,Z1148⟩,⟨(R u101 Z1892 101),(R (R Z6014 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2949 57),(R Z7079 u54 54),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z491,Z4074,Z491,Z491⟩,⟨(R u27 Z1374 27),(R (R Z4801 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2205 108),(R Z6484 u54 54),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3205 u110 110),Z7264,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4280,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R Z1526 u14 14),(R Z5071 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u46 Z2439 46),Z6722,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3351,(R Z7657 u54 54),Z3351,Z3351⟩⟩,⟨⟨(R u82 Z924 82),Z4482,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1644,Z5415,Z1644,Z1644⟩,⟨(R u120 Z2783 120),(R Z6898 u54 54),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3613,(R (R (R Z7843 u52 52) u54 54) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),Z4542,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5493,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2836 120),Z6977,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (R Z3980 u8 8) u14 14) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,Z4730,Z1201,Z1201⟩,⟨(R u37 Z1970 37),(R Z6090 u54 54),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7140,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4132 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z6572,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3262,(R (R Z7430 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z770,Z4368,Z770,Z770⟩,⟨Z1548,(R Z5108 u14 14),Z1548,Z1548⟩,⟨(R u57 Z2493 57),Z6762,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3432,(R (R Z7723 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1029 82),Z4580,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1791,Z5607,Z1791,Z1791⟩,⟨(R u120 Z2905 120),(R (R Z7005 u52 52) u116 116),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z298,(R (R Z4008 u8 8) u72 72),Z298,Z298⟩,⟨(R u120 Z1242 120),(R (R (R Z4755 u8 8) u14 14) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u57 Z2067 57),Z6194,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3105,(R Z7170 u54 54),Z3105,Z3105⟩⟩,⟨⟨(R Z590 u44 44),(R Z4182 u14 14),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1428 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R Z6620 u54 54),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46)⟩,⟨Z3294,(R Z7458 u54 54),Z3294,Z3294⟩⟩,⟨⟨Z807,Z4404,Z807,Z807⟩,⟨(R u91 Z1580 91),(R Z5137 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2586 82),Z6840,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3475,Z7762,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3791,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,Z4620,Z1109,Z1109⟩,⟨Z1851,Z5752,Z1851,Z1851⟩,⟨(R u121 Z2937 121),(R Z7034 u54 54),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4042 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1344 82),(R (R Z4777 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2158 108),(R (R Z6335 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u46 Z3161 46),Z7248,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u108 Z610 108),Z4246,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1501,(R (R Z4903 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2418,(R (R Z6698 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3313,Z7633,Z3313,Z3313⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4448,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1623,(R Z5180 u14 14),Z1623,Z1623⟩,⟨Z2700,Z6876,Z2700,Z2700⟩,⟨Z3564,(R Z7794 u54 54),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z4668,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z6022,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2953 57),Z7109,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z498,Z4084,Z498,Z498⟩,⟨(R u91 Z1379 91),(R (R Z4808 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R Z3210 u110 110),Z7270,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z723 u110 110),Z4294,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1532,(R Z5076 u14 14),Z1532,Z1532⟩,⟨(R u46 Z2449 46),(R Z6728 u54 54),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3372,(R Z7664 u54 54),Z3372,Z3372⟩⟩,⟨⟨(R u82 Z929 82),Z4502,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1649,Z5425,Z1649,Z1649⟩,⟨(R u120 Z2793 120),Z6908,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3619,(R (R (R Z7849 u52 52) u54 54) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4550,Z989,Z989⟩,⟨(R Z1734 u38 38),Z5510,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2845,Z6982,Z2845,Z2845⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3986 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1212,(R (R Z4737 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1974 37),Z6102,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7144,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4146 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),(R Z6589 u54 54),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3267,Z7435,Z3267,Z3267⟩⟩,⟨⟨(R Z774 u77 77),Z4376,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1552,(R Z5114 u14 14),Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z6788,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3437,Z7733,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1051 21),Z4588,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1814 u103 103),Z5661,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R Z2910 u116 116) 120),Z7011,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4016 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4759 u8 8) u14 14) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6219 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3118 57),Z7194,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4206,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,(R (R Z4876 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2382,(R (R Z6674 u52 52) u116 116),Z2382,Z2382⟩,⟨(R u120 Z3299 120),(R (R Z7464 u52 52) u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z815,Z4418,Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z5147 u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z6846,Z2606,Z2606⟩,⟨Z3512,(R Z7766 u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1135,Z4630,Z1135,Z1135⟩,⟨(R u108 Z1859 108),Z5954,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2941 121),Z7043,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z459,(R Z4052 u14 14),Z459,Z459⟩,⟨(R u82 Z1350 82),(R (R Z4788 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2181,Z6348,Z2181,Z2181⟩,⟨(R Z3180 u54 54),(R Z7254 u54 54),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),Z4258,(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45)⟩,⟨Z1507,Z5037,Z1507,Z1507⟩,⟨(R Z2429 u103 103),(R Z6704 u54 54),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3322,Z7644,Z3322,Z3322⟩⟩,⟨⟨(R u82 Z911 82),Z4464,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1629,(R Z5191 u14 14),Z1629,Z1629⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6880 u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3572,Z7810,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨(R u101 Z1932 101),Z6044,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2973 121),(R Z7115 u54 54),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,⟨(R u91 Z1383 91),(R (R Z4814 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),(R Z6522 u54 54),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3233,Z7285,Z3233,Z3233⟩⟩,⟨⟨(R u13 Z728 13),Z4308,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1536,(R Z5088 u14 14),Z1536,Z1536⟩,⟨(R Z2460 u44 44),Z6733,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3378,(R (R (R Z7682 u52 52) u54 54) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u82 Z933 82),Z4514,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1654,Z5443,Z1654,Z1654⟩,⟨Z2797,Z6915,Z2797,Z2797⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4558,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1761,Z5588,Z1761,Z1761⟩,⟨(R u120 Z2888 120),Z6993,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R Z3994 u8 8) u72 72),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4741 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6130,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7150,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z565,(R Z4158 u14 14),Z565,Z565⟩,⟨(R u27 Z1404 27),(R (R Z4853 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2273 108),Z6594,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3274,Z7448,Z3274,Z3274⟩⟩,⟨⟨Z784,Z4384,Z784,Z784⟩,⟨(R u27 Z1559 27),(R Z5125 u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6819,Z2541,Z2541⟩,⟨Z3445,Z7740,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4596,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1819,Z5691,Z1819,Z1819⟩,⟨(R u57 Z2926 57),Z7015,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4023 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4763 u8 8) u14 14) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,(R Z6224 u54 54),Z2117,Z2117⟩,⟨(R u121 Z3138 121),Z7228,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z602,Z4218,Z602,Z602⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨Z2401,(R (R (R Z6689 u52 52) u54 54) u116 116),Z2401,Z2401⟩,⟨Z3303,(R (R Z7479 u52 52) u116 116),Z3303,Z3303⟩⟩,⟨⟨(R Z824 u72 72),Z4428,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R Z5162 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,Z6854,Z2632,Z2632⟩,⟨Z3519,Z7774,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1139 82),Z4646,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1883 37),Z5990,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2945 121),Z7070,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z484 u14 14),Z4064,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1356,(R (R Z4797 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2197 108),(R (R Z6478 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3195,Z7260,Z3195,Z3195⟩⟩,⟨⟨Z709,Z4266,Z709,Z709⟩,⟨Z1515,(R Z5061 u14 14),Z1515,Z1515⟩,⟨(R Z2434 u103 103),Z6716,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3333,Z7650,Z3333,Z3333⟩⟩,⟨⟨(R u82 Z920 82),Z4474,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1636,Z5366,Z1636,Z1636⟩,⟨(R u101 Z2734 101),Z6889,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3598,(R (R Z7814 u52 52) u116 116),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1193,Z4702,Z1193,Z1193⟩,⟨(R u101 Z1938 101),Z6068,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2977 121),Z7128,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,⟨(R u91 Z1388 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),Z6540,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3245,(R (R Z7289 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u13 Z739 13),Z4328,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1540,(R Z5092 u14 14),Z1540,Z1540⟩,⟨Z2470,(R (R Z6744 u52 52) u116 116),Z2470,Z2470⟩,⟨Z3385,(R Z7686 u54 54),Z3385,Z3385⟩⟩,⟨⟨(R u27 Z941 27),Z4522,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,Z5461,Z1658,Z1658⟩,⟨Z2819,Z6938,Z2819,Z2819⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36041 ok36041)
