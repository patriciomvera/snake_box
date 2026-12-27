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
private def s27294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 1035945571368353878) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 882803942382665736) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 8707800029585975410702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9740205143286557491204) (lf 756690508633669660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974445) (lf 8265006119719660945432) (lf 1974445) (lf 1974445)) (node (lf 46734814781461) (lf 891811142845382682) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623476) (lf 129752707727386) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 83418980840616371454885892) (lf 1026927928699289640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 9150666010240467468316) (lf 12416622745) (lf 12416622745)) (node (lf 1794203) (lf 639585922467348488) (lf 1794203) (lf 1794203)) (node (lf 70926620958785) (lf 13959692368) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 86322065875085) (lf 954870335869190202) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 1135024765385277526) (lf 8523341871) (lf 8523341871)) (node (lf 15369789637) (lf 7231862344203410636812) (lf 15369789637) (lf 15369789637)) (lf 3506485))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1135030260728823904) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 806229005090111500) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 6936714443421567451156) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 1008892087766876188) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 9297915703657241051164) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295802005) (lf 891820490371940420) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 891802894763343908) (lf 17114816747) (lf 17114816747))) (node (node (lf 5838725143) (lf 116561320181844) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 8855446048566051340318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266031079580) (lf 90169080578056) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3178765)) (node (node (lf 4228112399) (lf 1008911878976176192) (lf 4228112399) (lf 4228112399)) (node (lf 12953559225) (lf 8265006135112823734324) (lf 12953559225) (lf 12953559225)) (node (lf 13208400238163494748198) (lf 891789700623810572) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 1384585) (lf 1135033563021803622) (lf 1384585) (lf 1384585)) (node (lf 1679501) (lf 806225706689396750) (lf 1679501) (lf 1679501)) (node (lf 1728691) (lf 8707754996888236507156) (lf 1728691) (lf 1728691))) (node (node (lf 9597722761) (lf 810734803673841694) (lf 9597722761) (lf 9597722761)) (node (lf 466983) (lf 7895990175650529263644) (lf 466983) (lf 466983)) (node (lf 16711868629) (lf 16577511494) (lf 16711868629) (lf 16711868629)) (node (lf 139104664527037) (lf 114361826410556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893333) (lf 878307492130979886) (lf 10268893333) (lf 10268893333)) (node (lf 11658900736126696718364) (lf 1008901985586118702) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8265145767599913156766) (lf 8707800026287440527368) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227927)) (node (node (lf 6510092319) (lf 963880284506996808) (lf 6510092319) (lf 6510092319)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175112393) (lf 81373390077966) (lf 16175112393) (lf 16175112393)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 963853892469833752) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 6198808653873847435288) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 882803943187972116) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 7231970438291049119770) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 2023575) (lf 9371846795140289593372) (lf 2023575) (lf 2023575)) (node (lf 16711950489) (lf 129750962987116) (lf 16711950489) (lf 16711950489)) (node (lf 70927023841377) (lf 1062957272789778500) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6862900449933387776138) (lf 963869285632622644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 1135009372222488634) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 6936642381429482881036) (lf 7181475939) (lf 7181475939)) (lf 3326245)) (node (node (lf 15235063971) (lf 1026937272601968724) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 8855446078252865290324) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 90169483231246) (lf 893035) (lf 893035)) (lf 3408215)))) (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 1135024763170685014) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646729) (lf 1062947927477813256) (lf 1646729) (lf 1646729)) (node (lf 9298240007368015970476) (lf 122055320911886) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13490004103) (lf 783712106397941788) (lf 13490004103) (lf 13490004103)) (node (lf 1974465) (lf 6420178592157042720796) (lf 1974465) (lf 1974465)) (node (lf 1531287650685304852) (lf 12013748250) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2040053) (lf 7305757420083579682852) (lf 2040053) (lf 2040053))) (node (node (lf 99516071190661) (lf 1116999921246863400) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711688377) (lf 774711505487986718) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 8707529810309797806088) (lf 16846119067) (lf 16846119067)) (node (lf 3227907) (lf 15838740588) (lf 3227907) (lf 3227907))) (node (node (lf 10537361549) (lf 1080966174479351866) (lf 10537361549) (lf 10537361549)) (node (lf 17114341567) (lf 1135033561478299750) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 90169349013516) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1333088032240467976) (lf 1035953267949748324) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1925315) (lf 891789696731340812) (lf 1925315) (lf 1925315)) (node (lf 111830139851395718072385586) (lf 90169885884436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 147336437276676) (lf 1035913685531148316) (lf 147336437276676) (lf 147336437276676)) (node (lf 93091568025198314593337364) (lf 837764099160358940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 13153894451) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 8707863092075386617892) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671562903) (lf 125357413204068) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 1008900885806055464) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 8707709954294892953608) (lf 53332690034775) (lf 53332690034775)) (lf 3293453)) (node (node (lf 105014032031887) (lf 1035933476740448320) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 9371810779537410097204) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 122055186694156) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 163834346553378) (lf 1117024662070427760) (lf 163834346553378) (lf 163834346553378)) (node (lf 6376005711) (lf 846775145766289422) (lf 6376005711) (lf 6376005711)) (node (lf 8121131093) (lf 8707800032884510294036) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026924169) (lf 878307491057238046) (lf 14026924169) (lf 14026924169)) (node (lf 1515699) (lf 9150395794262824747036) (lf 1515699) (lf 1515699)) (node (lf 15101255833) (lf 13960110160) (lf 15101255833) (lf 15101255833)) (node (lf 2089087) (lf 12617515068) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1080971124630487086) (lf 12416393365) (lf 12416393365)) (node (lf 103916399665309) (lf 900818893063913524) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 122054918258696) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162395)) (node (node (lf 6510092313) (lf 1035937878545055816) (lf 6510092313) (lf 6510092313)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081609) (lf 7305604285601620901902) (lf 16712081609) (lf 16712081609)) (lf 3211601))) (node (node (node (lf 2617368583) (lf 1026927927625547800) (lf 2617368583) (lf 2617368583)) (node (lf 12819226767) (lf 7379400274593406222360) (lf 12819226767) (lf 12819226767)) (node (lf 1513271053890756680) (lf 1062930883168067604) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443547829) (lf 8191237158922709663770) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 107213927809064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 9371900838335818137628) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227672) (lf 5460866824533992112136) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023808577) (lf 936857582734803014) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618172539877081226) (lf 1026927929504596020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401697948) (lf 1116998272247857216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 8707529812508821061644) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457321)) (node (node (lf 55528894308389) (lf 1080980468130512980) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 9372063005305799114848) (lf 13490512069) (lf 13490512069)) (node (lf 137454793089250) (lf 8191201123528620867598) (lf 137454793089250) (lf 137454793089250)) (lf 3539287)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 1026943869671735392) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 16577003528) (lf 876635) (lf 876635)) (node (lf 70926084186193) (lf 9530507278) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13490004101) (lf 878304192388087836) (lf 13490004101) (lf 13490004101)) (node (lf 483379) (lf 8264852999531353325596) (lf 483379) (lf 483379)) (node (lf 1745107) (lf 999897534573559844) (lf 1745107) (lf 1745107)) (node (lf 8389615675) (lf 7674728330355460833316) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822122132367603810436) (lf 1144021519011135528) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 954857689606422558) (lf 1531963) (lf 1531963)) (node (lf 15101239453) (lf 7674539163777948139528) (lf 15101239453) (lf 15101239453)) (lf 3514795)) (node (node (lf 12684861589) (lf 1144016569262653498) (lf 12684861589) (lf 12684861589)) (node (lf 17114325167) (lf 1135043457082949752) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 103363488743436) (lf 16443547813) (lf 16443547813)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1117018061242564708) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226382986) (lf 1112511163147206668) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2007219) (lf 8707709960891962720276) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 1116978478823964700) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 963864888726962204) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 135802840416324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889492541) (lf 1062939680603734052) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1253401) (lf 136350985707640) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 1144008874627416104) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 8707745983091911983112) (lf 69825364418591) (lf 69825364418591)) (lf 3244303)) (node (node (lf 999903581552459926) (lf 1116998270033264704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1859779) (lf 8855301948771138011194) (lf 1859779) (lf 1859779)) (node (lf 15504023753) (lf 9396289548) (lf 15504023753) (lf 15504023753)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 810731505138958360) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 1144046259834699888) (lf 15906218149) (lf 15906218149)) (node (lf 6375989263) (lf 9529876494) (lf 6375989263) (lf 6375989263)) (node (lf 8389566517) (lf 122055723565076) (lf 8389566517) (lf 8389566517))) (node (node (lf 1712269) (lf 963857191004717086) (lf 1712269) (lf 1712269)) (node (lf 2023609) (lf 7896071240443822080028) (lf 2023609) (lf 2023609)) (node (lf 15101239497) (lf 135803645722704) (lf 15101239497) (lf 15101239497)) (node (lf 14093889002893308837950) (lf 891820486949388356) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 32437673631771) (lf 1135014320159031342) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138605) (lf 1116991675178090548) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838175) (lf 9127854088) (lf 8657838175) (lf 8657838175)) (lf 3178785)) (node (node (lf 1297089473536049176) (lf 1117002671837872200) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8486466157489772093634) (lf 9150666030031676768320) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664420122824) (lf 84671925010446) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3342673))) (node (node (node (lf 13355835527) (lf 1116976279800709144) (lf 13355835527) (lf 13355835527)) (node (lf 1581231) (lf 9371648634557661675544) (lf 1581231) (lf 1581231)) (node (lf 8855446076609906966728) (lf 12013699092) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1040503) (lf 8707755000186771390490) (lf 1040503) (lf 1040503))) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 9371909845535072895004) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 8707493781512778776584) (lf 1794139) (lf 1794139)) (node (lf 70926889590897) (lf 129755660517446) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 4093878299) (lf 1116991672963498036) (lf 4093878299) (lf 4093878299)) (node (lf 1564735) (lf 1008916279237279816) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 7231817308207136849932) (lf 55531981545509) (lf 55531981545509)) (lf 3195179)) (node (node (lf 99517145063587) (lf 1135023663659057236) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912455614601) (lf 9372081032898448162936) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639371844329750628) (lf 8191237152325639897102) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 1080987065200279648) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 135798813884424) (lf 1794253) (lf 1794253)) (node (lf 1974509) (lf 8191048004439824875540) (lf 1974509) (lf 1974509))) (node (node (lf 7379454317793297612932) (lf 954848892238331932) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1532083) (lf 774711505353768988) (lf 1532083) (lf 1532083)) (node (lf 1745093) (lf 882808889044140092) (lf 1745093) (lf 1745093)) (node (lf 17114833147) (lf 882795695508586532) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230220957885309060) (lf 105564660129856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105016045559963) (lf 1116987276192055326) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980222109) (lf 7305649318299359805448) (lf 16980222109) (lf 16980222109)) (lf 3211529)) (node (node (lf 2080595983) (lf 954868683447631936) (lf 2080595983) (lf 2080595983)) (node (lf 8657575997) (lf 8855446057362144362542) (lf 8657575997) (lf 8657575997)) (node (lf 130307497435301) (lf 107761535320076) (lf 130307497435301) (lf 130307497435301)) (lf 3195197))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 1384613) (lf 1144039662764933220) (lf 1384613) (lf 1384613)) (node (lf 1679557) (lf 9396215820) (lf 1679557) (lf 1679557)) (node (lf 2056419) (lf 8707745989688981749780) (lf 2056419) (lf 2056419))) (node (node (lf 10671480967) (lf 1144021518205829148) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 1116987276057837596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 1062958375723958342) (lf 14967038151) (lf 14967038151)) (node (lf 16980599021) (lf 107764756545596) (lf 16980599021) (lf 16980599021))) (node (node (lf 3825410069) (lf 139649520590974) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 8265042157312772997160) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025097375) (lf 8707754990291166740488) (lf 123710025097375) (lf 123710025097375)) (lf 3178773)) (node (node (lf 4362330141) (lf 1144019867797536832) (lf 4362330141) (lf 4362330141)) (node (lf 11953940559313576148996) (lf 7896107289032050409536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999689) (lf 7231790287708884205582) (lf 16711999689) (lf 16711999689)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1144050657881211000) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 806229005626982420) (lf 14966972615) (lf 14966972615)) (node (lf 16980582645) (lf 9933160468) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 1080950781316562974) (lf 1543675923) (lf 1543675923)) (node (lf 1564839) (lf 9150449837458353291292) (lf 1564839) (lf 1564839)) (node (lf 14295834777) (lf 16577708126) (lf 14295834777) (lf 14295834777)) (node (lf 1148555360443547838) (lf 8707863109667572662340) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10404224882845128286226) (lf 900818890849321012) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472877) (lf 963872586382098490) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321425) (lf 8190993956846249820172) (lf 15101321425) (lf 15101321425)) (lf 3326241)) (node (node (lf 6644080675) (lf 1144024269602144328) (lf 6644080675) (lf 6644080675)) (node (lf 8486466157489704943750) (lf 9372062987713613070400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664419893416) (lf 7305649321597894688782) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3473749))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 1417385) (lf 900814493675225112) (lf 1417385) (lf 1417385)) (node (lf 5839151123) (lf 846761396367941658) (lf 5839151123) (lf 5839151123)) (node (lf 2089207) (lf 936833393478991898) (lf 2089207) (lf 2089207))) (node (node (lf 83417800140907063963435012) (lf 963862688562855976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 9298167905236374257692) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844703002650) (lf 6936615357632695353352) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70926889525313) (lf 122059750096976) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1946329101) (lf 1144013270727770164) (lf 1946329101) (lf 1946329101)) (node (lf 4228341807) (lf 1117009267364134996) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 8707556834106585333772) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440943)) (node (node (lf 125906229469349) (lf 1008923973604081750) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 806225706286743560) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091627) (lf 8191246159524894654478) (lf 139104396091627) (lf 139104396091627)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1080981567642140758) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 891787497708085256) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 114358739402766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9740205152082650513412) (lf 878294296783290396) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581225) (lf 9150593950447406153752) (lf 1581225) (lf 1581225)) (node (lf 64327135043605) (lf 999897533902471194) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 1062934183045595162) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980840616371656237060) (lf 1080956278874701864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622837) (lf 9298239962830412316700) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 5682263782215928414216) (lf 14967070931) (lf 14967070931)) (node (lf 70926084087873) (lf 129757271130206) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 103914386186389) (lf 1008908580441292858) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575611) (lf 1026943871886327904) (lf 12953575611) (lf 12953575611)) (node (lf 15369789605) (lf 7305649320498383061004) (lf 15369789605) (lf 15369789605)) (lf 3522869))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925327) (lf 1112473779751305228) (lf 1925327) (lf 1925327)) (node (lf 958515) (lf 7231862348601457147924) (lf 958515) (lf 958515))) (node (node (lf 147336437276676) (lf 1008913529384468508) (lf 147336437276676) (lf 147336437276676)) (node (lf 33538930286613) (lf 9371702679952213475356) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443416773) (lf 936856486645727300) (lf 16443416773) (lf 16443416773)) (node (lf 17114816699) (lf 8707800041680603316260) (lf 17114816699) (lf 17114816699))) (node (node (lf 5838659591) (lf 117659288035414) (lf 5838659591) (lf 5838659591)) (node (lf 1126003273486450842) (lf 837764099965665320) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135026967093543068) (lf 738665114269679624) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3195149)) (node (node (lf 6375596047) (lf 1008913531800387648) (lf 6375596047) (lf 6375596047)) (node (lf 106115624304824) (lf 8412580087702768582708) (lf 106115624304824) (lf 106115624304824)) (node (lf 1612353544697462822) (lf 8707800028486463782924) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 163831125229602) (lf 1144040758518464614) (lf 163831125229602) (lf 163831125229602)) (node (lf 15906480269) (lf 693632411363393550) (lf 15906480269) (lf 15906480269)) (node (lf 9224480056518695862450) (lf 108861583835156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171597) (lf 878300893987373086) (lf 1171597) (lf 1171597)) (node (lf 516147) (lf 7084360458003596869660) (lf 516147) (lf 516147)) (node (lf 14430150809) (lf 108863664685126) (lf 14430150809) (lf 14430150809)) (node (lf 16980549821) (lf 8707863105269526151228) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268893321) (lf 900827139535339566) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187765) (lf 1135002775152721966) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 114358336749576) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3375385)) (node (node (lf 4362313753) (lf 1008916277022687304) (lf 4362313753) (lf 4362313753)) (node (lf 8412670170696942895236) (lf 8855392024062220468288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112361) (lf 666610818766503950) (lf 16175112361) (lf 16175112361)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 1008889888743620632) (lf 2617319431) (lf 2617319431)) (node (lf 3154436111) (lf 6420169582758764707864) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256791076936) (lf 1112496870032703508) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549845) (lf 7305757414586021543962) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 1144001176099864606) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361316282518) (lf 8265096193911231774748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711753881) (lf 1048627) (lf 16711753881) (lf 16711753881)) (node (lf 70927023841345) (lf 13154385988) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8043492070650799079562) (lf 1008905281906409524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905906333) (lf 1144016571477246010) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778806307) (lf 7231790286609372577804) (lf 6778806307) (lf 6778806307)) (lf 3375401)) (node (node (lf 1017911383462019235) (lf 1026937276360065108) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 44535120437257) (lf 9150593984532266614870) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007723) (lf 738668412804562958) (lf 1007723) (lf 1007723)) (lf 3424599)))) (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1112518859460280328) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 999877191192526862) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92919001325703) (lf 878297595318222876) (lf 92919001325703) (lf 92919001325703)) (node (lf 1080969475363537064) (lf 6862900449926877265948) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12544308434414017740820) (lf 16577151002) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039993) (lf 8707709969688055742500) (lf 2039993) (lf 2039993))) (node (node (lf 117110136316053) (lf 1134999474403246120) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 810742501530304542) (lf 12416524441) (lf 12416524441)) (node (lf 16980386011) (lf 81372987424776) (lf 16980386011) (lf 16980386011)) (lf 3252619)) (node (node (lf 12684861595) (lf 1080971125435793466) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 1117024660526923888) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 738667313292935180) (lf 15906676933) (lf 15906676933)) (lf 3506487))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 1035953271707844708) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 891811141905858572) (lf 1925339) (lf 1925339)) (node (lf 2023669) (lf 7231970434992514236436) (lf 2023669) (lf 2023669))) (node (node (lf 10537246853) (lf 1035935127148740636) (lf 10537246853) (lf 10537246853)) (node (lf 93091568007182266614972436) (lf 864785696924631068) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641372183) (lf 13154803780) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 122056797306916) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 126456924831846) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 1080958479844114472) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 103363220307976) (lf 69825498701911) (lf 69825498701911)) (lf 3326221)) (node (node (lf 122606218076303) (lf 1035935129564659776) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 8265042163909842763828) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 999876091680899084) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370914) (lf 1135039056821846128) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436465167) (lf 882803942785318926) (lf 5436465167) (lf 5436465167)) (node (lf 8121131061) (lf 114359142055956) (lf 8121131061) (lf 8121131061))) (node (node (lf 1712271) (lf 900806796221415454) (lf 1712271) (lf 1712271)) (node (lf 1564857) (lf 9371756723147742019612) (lf 1564857) (lf 1564857)) (node (lf 16711868617) (lf 13959618640) (lf 16711868617) (lf 16711868617)) (node (lf 70927023595583) (lf 8191246189211708604484) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 12416393353) (lf 1116988374428614702) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 954862088592457780) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 999873892657643528) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 1297071879068287000) (lf 1080973871060746312) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 98531217785703672605851654) (lf 8855446067257749012544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081577) (lf 7674539167076483022862) (lf 16712081577) (lf 16712081577)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 1035911486507892760) (lf 4764852231) (lf 4764852231)) (node (lf 104465350049934) (lf 7822122132363240767512) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448521) (lf 1062947928283119636) (lf 14027448521) (lf 14027448521)) (node (lf 16443416757) (lf 8707745992987516633114) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 810740301231980584) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 8265105201110486532124) (lf 3825639449) (lf 3825639449)) (node (lf 1117010369560772760) (lf 7231754255613330292744) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023743073) (lf 8707863110767084290118) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1286173) (lf 1035926879670681652) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 1135012670757371968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (lf 3506473)) (node (node (lf 10773132748219717271556) (lf 1080980471888609364) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 9298276037806919712880) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 8707709957593427836942) (lf 1941613) (lf 1941613)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 74775381041160) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 202318730371180) (lf 6936669407425293664276) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 11342651529) (lf 864776899690758172) (lf 11342651529) (lf 11342651529)) (node (lf 417827) (lf 8855148809891132719132) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 11006271524) (lf 14295916741) (lf 14295916741)) (node (lf 8523833403) (lf 8191237164420267802660) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822230220957885309074) (lf 95669055479854) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124059) (lf 1008900885134966814) (lf 4094124059) (lf 4094124059)) (node (lf 16980385997) (lf 8707556831907562078216) (lf 16980385997) (lf 16980385997)) (lf 3547567)) (node (node (lf 12684861581) (lf 1144021520219095098) (lf 12684861581) (lf 12684861581)) (node (lf 17114325151) (lf 1144050656337707128) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 7674728317161321299980) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 1117018065000661092) (lf 11342766245) (lf 11342766245)) (node (lf 14027432133) (lf 1062947927746248716) (lf 14027432133) (lf 14027432133)) (node (lf 2056439) (lf 103364025614356) (lf 2056439) (lf 2056439))) (node (node (lf 1216014782356905990) (lf 1116999920441557020) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702859460773) (lf 1008900885000749084) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248573974) (lf 999907980940656710) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619436) (lf 11006902308) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677910037) (lf 136352529481848) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860061) (lf 7896044225443127574568) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 107761266884616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260687)) (node (node (lf 999903581552459918) (lf 1116999922857476160) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 5682263785514463297550) (lf 16712081639) (lf 16712081639)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 878300893584719896) (lf 13221601413) (lf 13221601413)) (node (lf 12684992653) (lf 1135043454868357240) (lf 12684992653) (lf 12684992653)) (node (lf 14027448519) (lf 12013649934) (lf 14027448519) (lf 14027448519)) (node (lf 7852564565) (lf 999880489727410196) (lf 7852564565) (lf 7852564565))) (node (node (lf 1712265) (lf 963877533244899358) (lf 1712265) (lf 1712265)) (node (lf 1564851) (lf 8265006121918684200988) (lf 1564851) (lf 1564851)) (node (lf 16711950549) (lf 1062971569863491678) (lf 16711950549) (lf 16711950549)) (node (lf 14093884496544902398014) (lf 8707800059272789360708) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029859676187) (lf 878304193998700596) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557138589) (lf 864793394579767354) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838161) (lf 5682236762817187397644) (lf 8657838161) (lf 8657838161)) (lf 3211553)) (node (node (lf 1297089473536032792) (lf 1135017066589290568) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 7896134315035445444742) (lf 9298239982621621616704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664420122792) (lf 693632416530776078) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3375445))) (node (node (node (lf 13355901063) (lf 1116999920173121560) (lf 13355901063) (lf 13355901063)) (node (lf 16174817455) (lf 8855148807692109463576) (lf 16174817455) (lf 16174817455)) (node (lf 5839167571) (lf 98416223846420) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 108861986488346) (lf 974951) (lf 974951))) (node (node (lf 46731190542357) (lf 900827139132686376) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 8412724189696705167388) (lf 8120705081) (lf 8120705081)) (node (lf 6376087635) (lf 76974940848136) (lf 6376087635) (lf 6376087635)) (node (lf 70926889590881) (lf 1062958372301406278) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15944730714125) (lf 1116999922052169780) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 1135017068803883080) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 7305604284502109274124) (lf 64328745918533) (lf 64328745918533)) (lf 3244331)) (node (node (lf 99517413499043) (lf 1135023667417153620) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646791) (lf 2023475) (lf 1646791) (lf 1646791)) (node (lf 1639378441600868458) (lf 8707745986390446866446) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1080987068958376032) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 806222408020246540) (lf 1925325) (lf 1925325)) (node (lf 16175177937) (lf 8707556838504631844884) (lf 16175177937) (lf 16175177937))) (node (node (lf 1155211) (lf 954870333855924252) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 2007253) (lf 891816092325429308) (lf 2007253) (lf 2007253)) (node (lf 16980599019) (lf 8191246171619522560036) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 107215270019136) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 7084360459103108497438) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266031145164) (lf 7674584199774221926408) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 3227913)) (node (node (lf 6375596059) (lf 954870336271843392) (lf 6375596059) (lf 6375596059)) (node (lf 8657575993) (lf 8855274923874838855732) (lf 8657575993) (lf 8657575993)) (node (lf 9003074083391570215076) (lf 882782501369053196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1080990363735162982) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 16577036300) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 107762072190996) (lf 2056403) (lf 2056403))) (node (node (lf 11745353871) (lf 756691608145297438) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 1135001674567352348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 1062958371697426502) (lf 14430036119) (lf 14430036119)) (node (lf 139105067180221) (lf 8707755018878469062716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759285257) (lf 139651064365182) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658630518499585720348) (lf 8486466136592473571368) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202833862815) (lf 108860778528776) (lf 140202833862815) (lf 140202833862815)) (lf 3195157)) (node (node (lf 6509813789) (lf 1144021520621748288) (lf 6509813789) (lf 6509813789)) (node (lf 11953940565910645915652) (lf 8265042170506912530496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999657) (lf 7674512145478718750734) (lf 16711999657) (lf 16711999657)) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 900803497686532120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1144052853146370172) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165199) (lf 1112473780288176148) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 7231862351899992031258) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 1080971123556745246) (lf 1812111379) (lf 1812111379)) (node (lf 1564823) (lf 7822320292945868685340) (lf 1564823) (lf 1564823)) (node (lf 16711852185) (lf 15838576691) (lf 16711852185) (lf 16711852185)) (node (lf 140204243140798) (lf 122058944790596) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10404368998033204142098) (lf 900827139937992756) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472861) (lf 1008908582655885370) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843409) (lf 8707502790911056789516) (lf 1843409) (lf 1843409)) (lf 3195173)) (node (node (lf 319523) (lf 963886877818667092) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9372081002112122585152) (lf 1646665) (lf 1646665)) (node (lf 1117024664285675688) (lf 7674584203072756809742) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3490133))) (node (node (node (lf 22541666164743) (lf 711654512359882780) (lf 22541666164743) (lf 22541666164743)) (node (lf 16174653609) (lf 1008900884732313624) (lf 16174653609) (lf 16174653609)) (node (lf 14430150867) (lf 846775146571595802) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 8707863086577828479002) (lf 2023655) (lf 2023655))) (node (node (lf 83418980732527781374738436) (lf 963877533915988008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94300641436780481642561560) (lf 9371954881531346681884) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1827035) (lf 8190993954647226564616) (lf 1827035) (lf 1827035)) (node (lf 70926889394241) (lf 999913475076243536) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4093878293) (lf 1144021519816441908) (lf 4093878293) (lf 4093878293)) (node (lf 4228341791) (lf 1135023665873649748) (lf 4228341791) (lf 4228341791)) (node (lf 13134604253569890156580) (lf 84671790792716) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457327)) (node (node (lf 125906229502117) (lf 1008923977362178134) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 806229004821676040) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091621) (lf 8707754993589701623822) (lf 139104396091621) (lf 139104396091621)) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3506535) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 1080981571400237142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712329) (lf 891811141637423112) (lf 1712329) (lf 1712329)) (node (lf 9298240007368016167084) (lf 936826796409225230) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9740205152083657170950) (lf 94568470110236) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174817449) (lf 6198817663272125448220) (lf 16174817449) (lf 16174817449)) (node (lf 1531287650685304900) (lf 1062947928685772826) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1693419988264583224) (lf 10335813658) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 99516071190675) (lf 1080971124227833896) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526441) (lf 9298275991627431346204) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 6051198663690790535176) (lf 14967070875) (lf 14967070875)) (node (lf 3162371) (lf 1062971566440939614) (lf 3162371) (lf 3162371))) (node (node (lf 10537361557) (lf 1008913531397734458) (lf 10537361557) (lf 10537361557)) (node (lf 12953575599) (lf 1080987067414872160) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 7674584201973245181964) (lf 130307497681093) (lf 130307497681093)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1144037459983581280) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 882803942651101196) (lf 1695883) (lf 1695883)) (node (lf 1007667) (lf 8191093040436098662420) (lf 1007667) (lf 1007667))) (node (node (lf 17985282052) (lf 1026906486276390940) (lf 17985282052) (lf 17985282052)) (node (lf 33538661720085) (lf 783720903631814684) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 999906881429028932) (lf 14295802005) (lf 14295802005)) (node (lf 16846250171) (lf 114360215797796) (lf 16846250171) (lf 16846250171))) (node (node (lf 84023517438318590189256710) (lf 123156846174304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004372998078618) (lf 900814494748966952) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030265628426396) (lf 7231970428395444469768) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 3244301)) (node (node (lf 52228882915343) (lf 1026926277485690944) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 114358605185036) (lf 15504007367) (lf 15504007367)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 163834346455074) (lf 1144040762276560998) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695823) (lf 806229005224329230) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 891794098670321684) (lf 2007157) (lf 2007157))) (node (node (lf 14026924173) (lf 837756396606275614) (lf 14026924173) (lf 14026924173)) (node (lf 417831) (lf 8264952078723155656732) (lf 417831) (lf 417831)) (node (lf 15101255881) (lf 135802974634054) (lf 15101255881) (lf 15101255881)) (node (lf 16980484285) (lf 122058407919676) (lf 16980484285) (lf 16980484285))) (node (node (lf 101715094446217) (lf 1008913530592428078) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472891) (lf 837768498280611892) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 936823497874341896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408153)) (node (node (lf 6509797401) (lf 1008916280780783688) (lf 6509797401) (lf 6509797401)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 6051225688587089690638) (lf 16711983305) (lf 16711983305)) (lf 3342667))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 4228243471) (lf 6641530511643681980440) (lf 4228243471) (lf 4228243471)) (node (lf 1513271052884099144) (lf 891811142442729492) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980549813) (lf 8707709964190497603610) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 1144021518340046878) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 8855392004271011168284) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227720) (lf 1048695) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023808625) (lf 8707800060372300988486) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8043618172539944263818) (lf 1008913530995081268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084401006900703232156) (lf 900825490133680192) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 7674512144379207122956) (lf 15504023779) (lf 15504023779)) (lf 3408169)) (node (node (lf 1351717) (lf 1035944471856726100) (lf 1351717) (lf 1351717)) (node (lf 1477224663142154248) (lf 9150666047623862812768) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15906726115) (lf 7231970431693979353102) (lf 15906726115) (lf 15906726115)) (lf 3473751)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 1144031962425442390) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 9127223304) (lf 876623) (lf 876623)) (node (lf 9298240007367613317292) (lf 129751902421006) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268778629) (lf 810733704162213916) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 7379409283991684235292) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 882803944261713956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056315) (lf 103365099356196) (lf 2056315) (lf 2056315))) (node (node (lf 117110136348821) (lf 1135014319756378152) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 837764099294576670) (lf 16711622809) (lf 16711622809)) (node (lf 16980336797) (lf 666607520231620616) (lf 16980336797) (lf 16980336797)) (lf 3318163)) (node (node (lf 103914386137229) (lf 1116999922454822970) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325179) (lf 1135039059036438640) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 7231970430594467725324) (lf 15906676901) (lf 15906676901)) (lf 3522871))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1333096278779019272) (lf 1080989264223535204) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1794187) (lf 891789700019830796) (lf 1794187) (lf 1794187)) (node (lf 2056437) (lf 7305757411287486660628) (lf 2056437) (lf 2056437))) (node (node (lf 11611119757) (lf 1080949681804935196) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447589) (lf 900814493943660572) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672326) (lf 16577495108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70926889607277) (lf 999889285820432420) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10671546503) (lf 131952939196528) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 1116987276863143976) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 7305793433487435923464) (lf 53332690001951) (lf 53332690001951)) (lf 3162383)) (node (node (lf 855771350710796430) (lf 1080969473014235200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 9372026952319524274228) (lf 1630403) (lf 1630403)) (node (lf 16175128805) (lf 129751768203276) (lf 16175128805) (lf 16175128805)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 878287699444989976) (lf 13221568645) (lf 13221568645)) (node (lf 12684992677) (lf 1135039060579942512) (lf 12684992677) (lf 12684992677)) (node (lf 6375989319) (lf 999877188910473230) (lf 6375989319) (lf 6375989319)) (node (lf 8389566565) (lf 936830094944108564) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155209) (lf 954849991749959710) (lf 1155209) (lf 1155209)) (node (lf 1515687) (lf 7379562406379015110684) (lf 1515687) (lf 1515687)) (node (lf 14430052505) (lf 16577593424) (lf 14430052505) (lf 14430052505)) (node (lf 14093889002893577470014) (lf 8707755023276515573828) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 828746454143238280) (lf 1116999921649516590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399599773) (lf 1008905284121002036) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 129751499767816) (lf 70925010329681) (lf 70925010329681)) (lf 3277083)) (node (node (lf 1297089471254331416) (lf 1080973874818842696) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 98531217821732469624815622) (lf 9150593972437638709312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16174882985) (lf 8191048001141289992206) (lf 16174882985) (lf 16174882985)) (lf 3260753))) (node (node (node (lf 4764917767) (lf 1080947482781679640) (lf 4764917767) (lf 4764917767)) (node (lf 1433773) (lf 8412417942723020161048) (lf 1433773) (lf 1433773)) (node (lf 15101206729) (lf 1112518860265586708) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040562678857908) (lf 107762474844186) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46730922074131) (lf 878300894658461736) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639541) (lf 8855401011470265925660) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253129368) (lf 7305541231908302716936) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023743041) (lf 122059079008326) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1946378261) (lf 1080962875944468532) (lf 1946378261) (lf 1946378261)) (node (lf 9298010295745849426076) (lf 1144019870012129344) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 666609719254876172) (lf 59930162520133) (lf 59930162520133)) (lf 3522857)) (node (node (lf 10773348921001831055364) (lf 1117009265149542484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 9372063014101892137072) (lf 14027399367) (lf 14027399367)) (node (lf 62129722712165) (lf 103363622961166) (lf 62129722712165) (lf 62129722712165)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 1035951068926492768) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 98415418540040) (lf 1695949) (lf 1695949)) (node (lf 202318730371152) (lf 7231817312605183361044) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 13490135177) (lf 878307490923020316) (lf 13490135177) (lf 13490135177)) (node (lf 417811) (lf 9150296715071022415900) (lf 417811) (lf 417811)) (node (lf 14295916693) (lf 16577232932) (lf 14295916693) (lf 14295916693)) (node (lf 8255266875) (lf 8707745998485074772004) (lf 8255266875) (lf 8255266875))) (node (node (lf 7822230218758660702340) (lf 107214464712756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8254873627) (lf 1026915283644481566) (lf 8254873627) (lf 8254873627)) (node (lf 16980385949) (lf 84671522357256) (lf 16980385949) (lf 16980385949)) (lf 3383707)) (node (node (lf 846763051944411276) (lf 900825487919087680) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1144052855360962684) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 8191237151226128269324) (lf 134706081079493) (lf 134706081079493)) (lf 3440955))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1384615) (lf 1135032463510175844) (lf 1384615) (lf 1384615)) (node (lf 1712333) (lf 9395658764) (lf 1712333) (lf 1712333)) (node (lf 2023651) (lf 7305793440084505690132) (lf 2023651) (lf 2023651))) (node (node (lf 1216014783430647814) (lf 1135014318951071772) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 134702859460757) (lf 1026915283510263836) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038163) (lf 1112511167039520838) (lf 14967038163) (lf 14967038163)) (node (lf 14020102025499227619388) (lf 7305793462074738245692) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1677910025) (lf 138550008963196) (lf 1677910025) (lf 1677910025)) (node (lf 35738221977629) (lf 8264979106917989695528) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 882780302345797640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293455)) (node (node (lf 999903581552427150) (lf 1135012668542779456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55531042054213) (lf 9372026955618059157562) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128777) (lf 6051198666989325418510) (lf 16175128777) (lf 16175128777)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 878304192119652376) (lf 11074183301) (lf 11074183301)) (node (lf 15906349229) (lf 1135043458626453624) (lf 15906349229) (lf 15906349229)) (node (lf 14966989007) (lf 9530433550) (lf 14966989007) (lf 14966989007)) (node (lf 7852564533) (lf 129752305074196) (lf 7852564533) (lf 7852564533))) (node (node (lf 114358739894408) (lf 1008913529518686238) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466535) (lf 8412580074508629049372) (lf 1466535) (lf 1466535)) (node (lf 15101239449) (lf 14898937907) (lf 15101239449) (lf 15101239449)) (node (lf 140204511772894) (lf 114362363281476) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 50031738724379) (lf 864790093830291508) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472885) (lf 900822191598796858) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843423) (lf 6051171644292049518604) (lf 1843423) (lf 1843423)) (lf 3244321)) (node (node (lf 1335331) (lf 1135017070347386952) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 9372026958916594040896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080990369708572840) (lf 6936714440123032567822) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 1974447) (lf 810742501127651352) (lf 1974447) (lf 1974447)) (node (lf 6107603027) (lf 738675004706947098) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 8707800036183045177370) (lf 974935) (lf 974935))) (node (node (lf 46732801155093) (lf 954855489308098600) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 8855446047466539712540) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 630578723212591112) (lf 8255168603) (lf 8255168603)) (node (lf 70926889590849) (lf 13288603718) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 33537051025429) (lf 1135006071473012788) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592303) (lf 1144024268058640456) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 7674539165976971395084) (lf 59930162274341) (lf 59930162274341)) (lf 3309867)) (node (node (lf 125906229436579) (lf 1144030862913814612) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 806221308240166920) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399517284) (lf 107761669537806) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 1117015862219309152) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 1112467182681440268) (lf 1679499) (lf 1679499)) (node (lf 1974481) (lf 84672327663636) (lf 1974481) (lf 1974481))) (node (node (lf 1171595) (lf 963856091493089308) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 7084306414808068325404) (lf 1466515) (lf 1466515)) (node (lf 1745045) (lf 999902483382517820) (lf 1745045) (lf 1745045)) (node (lf 16980599003) (lf 8707755005684329529380) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080579607) (lf 109964250415176) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 8265006123018195828766) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008926177527169180) (lf 8191093033839028895752) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3260681)) (node (node (lf 2080563215) (lf 963875882702389312) (lf 2080563215) (lf 2080563215)) (node (lf 11806492703664705601592) (lf 7379562419573154644020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 8707754992490189996044) (lf 1892455) (lf 1892455)) (lf 3309885))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 1080990367493259366) (lf 11342749833) (lf 11342749833)) (node (lf 13758931085) (lf 98415686975500) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 882786899415564308) (lf 2056371) (lf 2056371))) (node (node (lf 13892837519) (lf 94568604327966) (lf 13892837519) (lf 13892837519)) (node (lf 9002839869819446395028) (lf 1144008873822109724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 13288128563) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 108864268189756) (lf 16980598973) (lf 16980598973))) (node (node (lf 3825410057) (lf 810743599766863918) (lf 3825410057) (lf 3825410057)) (node (lf 11658900736126696767516) (lf 8855446054063609479208) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202699579551) (lf 891787501600555016) (lf 140202699579551) (lf 140202699579551)) (lf 3227925)) (node (node (lf 4362330137) (lf 954873081494143048) (lf 4362330137) (lf 4362330137)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503794345) (lf 8191020979543525720078) (lf 15503794345) (lf 15503794345)) (lf 3195211))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 806234503185203220) (lf 14966972559) (lf 14966972559)) (node (lf 16712114389) (lf 8191093043734633545754) (lf 16712114389) (lf 16712114389))) (node (node (lf 1812127763) (lf 1116979578335592478) (lf 1812127763) (lf 1812127763)) (node (lf 2023615) (lf 8265042150715703230492) (lf 2023615) (lf 2023615)) (node (lf 16711950537) (lf 15838666860) (lf 16711950537) (lf 16711950537)) (node (lf 70927023841401) (lf 999906878006476868) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10404369013426501156891) (lf 954862086377865268) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103915996946589) (lf 1080966176693944378) (lf 103915996946589) (lf 103915996946589)) (node (lf 1859683) (lf 78074720927756) (lf 1859683) (lf 1859683)) (lf 3227941)) (node (node (lf 811043) (lf 963886881576763476) (lf 811043) (lf 811043)) (node (lf 44535120453701) (lf 8412724213885960978504) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 8191093037137563779086) (lf 1925227) (lf 1925227)) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 711654507528044572) (lf 40134926082057) (lf 40134926082057)) (node (lf 1581229) (lf 7084360455804573614104) (lf 1581229) (lf 1581229)) (node (lf 8043744303020015894674) (lf 882803943590625306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 122056126218266) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371656237074) (lf 1008898684836642856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953526453) (lf 8855464061865049227292) (lf 12953526453) (lf 12953526453)) (node (lf 1794259) (lf 8707502788712033533960) (lf 1794259) (lf 1794259)) (node (lf 70926621089889) (lf 129756331606096) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 4093878285) (lf 878307492936286266) (lf 4093878285) (lf 4093878285)) (node (lf 8523341883) (lf 1144030865128407124) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382180388) (lf 693631317019148300) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391797)) (node (node (lf 125906229436549) (lf 1026938372113596502) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 806234502379896840) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 108861181181966) (lf 132507057823917) (lf 132507057823917)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 1117010364661170262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 999897532694511624) (lf 14027399305) (lf 14027399305)) (node (lf 8855504637150434525356) (lf 8707863079980758712334) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9740205152083657170948) (lf 107213927710748) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1974441) (lf 774706007795548188) (lf 1974441) (lf 1974441)) (node (lf 1531270608053633044) (lf 10335182874) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1693423836756623416) (lf 7231970443788607258660) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 99516339658901) (lf 1116985075893731368) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 9372062967922403770396) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 7305577260705321746440) (lf 14698569883) (lf 14698569883)) (node (lf 3195139) (lf 14899216478) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1026927929907249210) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 1117015864433901664) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 8707601870102859120652) (lf 130307497681061) (lf 130307497681061)) (lf 3408183))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 1333096278779019300) (lf 1144037463741677664) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794243) (lf 1112496869495832588) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 8707601874500905631764) (lf 811091) (lf 811091))) (node (node (lf 17985404941) (lf 1026927927893983260) (lf 17985404941) (lf 17985404941)) (node (lf 93091568025198314593337380) (lf 810742501396086812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 1062957276212330564) (lf 16443416725) (lf 16443416725)) (node (lf 16846119099) (lf 936838891037130788) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 123158389948512) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 954857690277511208) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7305757404690416893960) (lf 1826911) (lf 1826911)) (lf 3260685)) (node (node (lf 87421577519247) (lf 1026927930309902400) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 9150449850652492824628) (lf 565315) (lf 565315)) (node (lf 15504007335) (lf 8707863078881247084556) (lf 15504007335) (lf 15504007335)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 163834346553390) (lf 1117024658312331376) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465223) (lf 693632415926796302) (lf 5436465223) (lf 5436465223)) (node (lf 8389599349) (lf 8191291198819703324692) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171593) (lf 864777999202385950) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123072213014) (lf 8855247889082935050268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950551) (lf 13959299123) (lf 16711950551) (lf 16711950551)) (node (lf 1139548161054703804) (lf 129754989428796) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268876937) (lf 1080959577409585198) (lf 10268876937) (lf 10268876937)) (node (lf 103916399665325) (lf 864790096044884020) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 8707863076682223829000) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490073)) (node (node (lf 6510092317) (lf 1026930679290298440) (lf 6510092317) (lf 6510092317)) (node (lf 56630687899719) (lf 8855401031261475225664) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711983273) (lf 6936669404126758780942) (lf 16711983273) (lf 16711983273)) (lf 3178833))) (node (node (node (lf 1543626759) (lf 1026904287253135384) (lf 1543626759) (lf 1543626759)) (node (lf 1360121175480778766) (lf 7084252369413516525592) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1513271053890756686) (lf 999897533499818004) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443547861) (lf 103364428267546) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 94569275416616) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 9150539909450900865052) (lf 4362543157) (lf 4362543157)) (node (lf 1008923978503880856) (lf 2023552) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023808609) (lf 114362497499206) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8043618171440365453450) (lf 1026919680415924276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697964) (lf 1008911881190768704) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (lf 3424553)) (node (node (lf 29139809902627) (lf 1035944475614822484) (lf 29139809902627) (lf 29139809902627)) (node (lf 1477224663142137864) (lf 9372026976508780085344) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16846266603) (lf 7305757407988951777294) (lf 16846266603) (lf 16846266603)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 12013600776) (lf 876611) (lf 876611)) (node (lf 1974385) (lf 1062927585975828494) (lf 1974385) (lf 1974385))) (node (node (lf 11342520453) (lf 878300893853155356) (lf 11342520453) (lf 11342520453)) (node (lf 434227) (lf 7895918118056491204636) (lf 434227) (lf 434227)) (node (lf 1531287650685190164) (lf 891811143516471332) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8523849851) (lf 7305793448880598712356) (lf 8523849851) (lf 8523849851))) (node (node (lf 6641530511650192507012) (lf 1144006673658003496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9150449853405299277976) (lf 900814494077878302) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16980386005) (lf 7305604282303086018568) (lf 16980386005) (lf 16980386005)) (lf 3416479)) (node (node (lf 10537312397) (lf 1135014320964337722) (lf 10537312397) (lf 10537312397)) (node (lf 12819226783) (lf 1144046258291196016) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8707709956493916209164) (lf 16443547845) (lf 16443547845)) (lf 3227961))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 1333096278779002888) (lf 1080989267981631588) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1925259) (lf 999897532962947084) (lf 1925259) (lf 1925259)) (node (lf 2007251) (lf 8191201126827155750932) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 1080971123422527516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 954857689472204828) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 107764153057348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 129753378816036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429708439) (lf 131954482970736) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504349) (lf 1135001675372658728) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 8191237149027105013768) (lf 69825498701855) (lf 69825498701855)) (lf 3211535)) (node (node (lf 999886538786652302) (lf 1080971125838446656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 8265006138411358617658) (lf 1728707) (lf 1728707)) (node (lf 16711999717) (lf 1062926486464200716) (lf 16711999717) (lf 16711999717)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 94568201674776) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 1144046256076603504) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 999877190588547086) (lf 5302181903) (lf 5302181903)) (node (lf 8389566549) (lf 8707863083279293595668) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026907785) (lf 954870333990141982) (lf 14026907785) (lf 14026907785)) (node (lf 1515671) (lf 7822284264148849655836) (lf 1515671) (lf 1515671)) (node (lf 16711868569) (lf 114361222824016) (lf 16711868569) (lf 16711868569)) (node (lf 115457138711704186634616894) (lf 108864805060676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1269787) (lf 1135002772938129454) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 1026919682630516788) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 1062924287440945160) (lf 6510338129) (lf 6510338129)) (lf 3293467)) (node (node (lf 1297089473536049180) (lf 1117002668079775816) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 127008023060679) (lf 9371954901322555981888) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711753897) (lf 8707556835206096961550) (lf 16711753897) (lf 16711753897)) (lf 3293521))) (node (node (node (lf 13355786375) (lf 1080971123154092056) (lf 13355786375) (lf 13355786375)) (node (lf 1433769) (lf 9150287705672744402968) (lf 1433769) (lf 1433769)) (node (lf 16174948553) (lf 9932529684) (lf 16174948553) (lf 16174948553)) (node (lf 991351) (lf 882790197950447642) (lf 991351) (lf 991351))) (node (node (lf 46732801122323) (lf 864783496760524840) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362543145) (lf 9150548916650155622428) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867118911640) (lf 7674476113383164837896) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023611969) (lf 999907977518104646) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1946378253) (lf 1080971125033140276) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808193998979228) (lf 963880282963492936) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520101) (lf 6051225687487578062860) (lf 59930162520101) (lf 59930162520101)) (lf 3162411)) (node (node (lf 10773348927598900822020) (lf 1117009268907638868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399367) (lf 9372081028500401651824) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930661) (lf 7305793436785970806798) (lf 68727060930661) (lf 68727060930661)) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1035951072684589152) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 74775381598216) (lf 1679555) (lf 1679555)) (node (lf 16175177937) (lf 7674539170375017906196) (lf 16175177937) (lf 16175177937))) (node (node (lf 13490266249) (lf 900805696709787676) (lf 13490266249) (lf 13490266249)) (node (lf 1482931) (lf 9371657643955939688476) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 882808893070671932) (lf 14295916693) (lf 14295916693)) (node (lf 8255135803) (lf 107763145932836) (lf 8255135803) (lf 8255135803))) (node (node (lf 7822230220957683957892) (lf 107214867365946) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665754) (lf 1080958479173025822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980287645) (lf 693629117995892744) (lf 16980287645) (lf 16980287645)) (lf 3178761)) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 8265006131814288850990) (lf 4362575929) (lf 4362575929)) (node (lf 134706081079461) (lf 8707745985290935238668) (lf 134706081079461) (lf 134706081079461)) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 1144039659006836836) (lf 11342749833) (lf 11342749833)) (node (lf 15906513101) (lf 12013633548) (lf 15906513101) (lf 15906513101)) (node (lf 2023603) (lf 8191237155624174780436) (lf 2023603) (lf 2023603))) (node (node (lf 1216014783430770703) (lf 1144000076588236828) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 6936804533563976614036) (lf 1080958479038808092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134471) (lf 1062958370958917683) (lf 14430134471) (lf 14430134471)) (node (lf 14020088513050675347516) (lf 8707746011679214305340) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677893641) (lf 138551552737404) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311925) (lf 8265006128515753967656) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 8191246156226359771144) (lf 140202833862871) (lf 140202833862871)) (lf 3326223)) (node (node (lf 2080612377) (lf 1135014321366990912) (lf 2080612377) (lf 2080612377)) (node (lf 11953868501719538221060) (lf 7822320312737077985344) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128745) (lf 6936642382528994508814) (lf 16175128745) (lf 16175128745)) (lf 3375433))) (node (node (node (lf 13221666949) (lf 864774700667502616) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 1144050654123114616) (lf 15906218125) (lf 15906218125)) (node (lf 14027448463) (lf 16577052686) (lf 14027448463) (lf 14027448463)) (node (lf 7852433461) (lf 1062930884510711828) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1026927928028200990) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 8855301932278463594524) (lf 1466519) (lf 1466519)) (node (lf 16711852233) (lf 14899634270) (lf 16711852233) (lf 16711852233)) (node (lf 140204511772862) (lf 936856483223175236) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 50031738707987) (lf 878307492533633076) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557073053) (lf 954865387127341114) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321425) (lf 7305550241306580729868) (lf 15101321425) (lf 15101321425)) (lf 3277089)) (node (node (lf 303139) (lf 1144024265844047944) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 9298276011418640646208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117019166727536808) (lf 7231862345302922264590) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 1143997877564981272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953428137) (lf 837764098891923480) (lf 12953428137) (lf 12953428137)) (node (lf 6107619411) (lf 806234503587856410) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 114359544709146) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 954870334661230632) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 9150593952646429409308) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 6051171642093026263048) (lf 6376087579) (lf 6376087579)) (node (lf 70926889525345) (lf 8707863116264642429008) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 33537051025421) (lf 1135014320561684532) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592287) (lf 963886880033259604) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 8191048000041778364428) (lf 64328208785445) (lf 64328208785445)) (lf 3408175)) (node (node (lf 99517413531813) (lf 1144030866671910996) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 806222407751811080) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441600868452) (lf 882783600880680974) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1117015865977405536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 806225706555179020) (lf 1695939) (lf 1695939)) (node (lf 958563) (lf 693635715065659412) (lf 958563) (lf 958563))) (node (node (lf 1269899) (lf 963877533110681628) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 7895963154052764991516) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 12616958003) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 108862657576996) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 116559776407636) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 9150449838557864919070) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266031145116) (lf 8707601867903835865096) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3326217)) (node (node (lf 6375596055) (lf 963877535526600768) (lf 6375596055) (lf 6375596055)) (node (lf 12953575613) (lf 7822284277342989189172) (lf 12953575613) (lf 12953575613)) (node (lf 1612353544697692198) (lf 108861046964236) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 1515689) (lf 1117019164512288870) (lf 1515689) (lf 1515689)) (node (lf 1941709) (lf 135799082319884) (lf 1941709) (lf 1941709)) (node (lf 1859763) (lf 8191246162823429537812) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574514024582) (lf 107213927727134) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857884217955877012) (lf 6641611578635998052380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255893) (lf 13289021510) (lf 15101255893) (lf 15101255893)) (node (lf 16980549869) (lf 8707800054874742849596) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330428896601853558792) (lf 864786795295408174) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11658900734477227950108) (lf 9371954888128416448552) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9371954918371161194702) (lf 8191291192222633558024) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277077)) (node (node (lf 6509813785) (lf 954873085252239432) (lf 6509813785) (lf 6509813785)) (node (lf 7822338331541218279556) (lf 9371846814931498893376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081637) (lf 8707529813608332689422) (lf 16712081637) (lf 16712081637)) (lf 3244363))) (node (node (node (lf 1006706695) (lf 954870333587488792) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 5829873772398985314328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 846775146168942612) (lf 1712209) (lf 1712209)) (node (lf 16712114357) (lf 90170288537626) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570256915) (lf 1116999920575774750) (lf 5570256915) (lf 5570256915)) (node (lf 1368215) (lf 9150485866255372320796) (lf 1368215) (lf 1368215)) (node (lf 15101141145) (lf 129750962896947) (lf 15101141145) (lf 15101141145)) (node (lf 70927023841393) (lf 129755526299716) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10404369013426366930962) (lf 954870335466537012) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971885) (lf 1116994973712973882) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 639588121490604044) (lf 6913040483) (lf 6913040483)) (lf 3309861)) (node (node (lf 11208532131) (lf 1008922877850550356) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742819) (lf 8707601871202370748430) (lf 7315742819) (lf 7315742819)) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 878288799225069596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817453) (lf 7822284261949826400280) (lf 16174817453) (lf 16174817453)) (node (lf 1744981) (lf 1112496870435356698) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 999883788262293530) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 1008913530189774888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 9150611967044938924060) (lf 12416622761) (lf 12416622761)) (node (lf 2056411) (lf 78074452492296) (lf 2056411) (lf 2056411)) (node (lf 70926621089857) (lf 1062963869859545168) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 33537050976269) (lf 900827140340645946) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228243487) (lf 1117010366875762774) (lf 4228243487) (lf 4228243487)) (node (lf 15906676963) (lf 6936714439023520940044) (lf 15906676963) (lf 15906676963)) (lf 3473717)) (node (node (lf 6641602578041397330052) (lf 1026938375871692886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 846775145363636232) (lf 1646789) (lf 1646789)) (node (lf 139104396091565) (lf 891790800135438350) (lf 139104396091565) (lf 139104396091565)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p27294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e5e3be870f104e1a127cac7011f2a0d6444281c5109d3e5642b81c511253e4e1aa835f1f23246438089249f0f10b420e85211f1a0d5c7c34f8f8d0a0a9c48788269f1b3e2c51086f513413e2e379870113693e1e49286f312693e161c981ac9ed3127408b41b3870e06b20d7c1af05b606ca093c679024d3d9e23987110fb612227b2c1cd1ec31c8c41a87529e2f156c28e4d2f885a107404f809d0136065406a836113f3156c28d494b8fca200e40b88028e8b20ec3a248198e2a2064314474399de1d0a3d0c7a1121f20ec3be49078d461b623c2c7150f0a0b1a3b3c82b0ecd1ff642187fc871f0e3c4a58907121e34bc4fc4815902e2052697c67709c2133c47e87030dee23bc485812787121a6409386d893f3183c7b08d2e921f027404d890f0dd623f427089f914a7156c06a494b871e183c7b4894b1eca295c37586ed0dbe28744d88a53085a109420e809d013600a4012801d002a035420489f90bb2176c18384d509920efc23e83d31e2d3d9604e809b1ece3e047c286ed1eca26827c2c09d013628947b2c4e11ec93e0638186eb13713d9e69784e109c6136c3078a3b04e23d9a7b2c9f901a93d6613e89249a5f27e451d4a1587123dfa4fcc01d002a34ba4a5c94b1eca0e247c2827d13863e0449849c38cf21b6a4b8c9f9142a0f1c4e14127885a109404f809d0052009c00e80150a82049c0d6494b9eca0e247b4838f0c1e109404e809b005200747c384df060e138426a84c90bb2176c1e98a0713da1594788894b041a035433a8679013e027403c8f59028606b446e812112e21d8c38a87df1e3a149c36d4971845a08a417481e512e23e2633482bc9f0f007400a8d2f1f0b3da451d4f838d323dfe33c86d69efb0f746024f658cf23da41c78f6507223dfc7bd8f7d0d321b6451d8f81885a109404f809d003a005420480990286133c0d685409eff3d942aa8a118cf228427bcc5550db13d967b4838f0c1e027404d801d002a035420480991eb20a2c7bc8f7b09b63d927becf7d0e061bdc4da4f7d93421be45104f7b93621c0c50e4f79871e183c20e8029002a138426a85d90bb626c41df85650df2294c34c86610c021b1c126859a9ed30e3c3078f61884a107420283e69e2f19842b2867b004e005413e85ab05aa0b6432183a30d760d54681c1ff0b3528461c886da8b73027c04d85b91a0528061e38e42922719d41e385a28b7305bc674438f884a10741c784050c3a0f9e2ad8470871f0e3c1f389470502244a1f3c3e70b72291a4e9c2991e2d1ee624c83be8ed70a6433c86a30c8516e6140893087cf0e3c2dc83e70502239a1f3c01d071e16e42e480151ec23da4106801d084a17242d983d5083a005401485bf07821a242168025099e136c270847d13a60a247b982ef045a1d8c3b2876b0e2a1c3c38887df0ffa1f543dc83e7140228a44f089fd142219cc23983c70a9a12b2500cf7513ca280432983b51eef11cc2424f758ce63c2a7b9c9a9134a26747b6899893a700a421780270b6616fc2b485c90cee270c4e982891329274e37d86ef13a6275c34c8f718dae3dbe16986429edb0f1c1da8ece9ed70a5c15c45b98b723da604d809d1ec701e406a42bd852e0af22dcc903041a007400a85b91ec613847b04f639ec6136c51d8f679eb23d96216841d013e026c28d851d032a0d8c1ad828a9ec7007400a8f61813228ee04e809b01a916e626e85b909c6135c2658a19147621b44f48a030ce60bd4239811f045a1d8c38a87df0aa212ba7afc4c30a390f9e1f283e71eba0f1c51483b513c93d764fe83b513b53d6e216841d0a453d6600e80151eaf051c04c4f178d463c5a697c409013133b63fe88430ec528b637789ac8be717842f9438f885a109420e809d0052007400a8f5907b63d5c33d821b04d60e141c8838f04ea240c52389ad149e23642d78ced078228b450c84e109a6131c04c886d13d2280c2a4807d076a14c46974f5984ea291c4e5867709ba2864676827113593d5e13a8903148e28ec10786770ce609c44d682ef19da286427084d3098e21b44f48a0300fa047c1e38473045a12c43b18cef90861f7a676c6fb0dde292c52783910d321b5a675ccef19d60f746764f5583be087a7a9c7ab0e7f204439f4f518a02058a15bc297056d3d3e14c869f06453d3614c831c97cf2f3c5f386ff17d12fae5e88beb0dc62fb27a5c3890db13d262248e089e8f12e41e9480b90161ea641187a8896719d42594f1380a63c4a3bcc267058e1de4415878887ab0eb41ea477b94ae287437789b08da319c41c086d104ce212440b877a824f04a40938541085a00c27a2c30b1e313d0e419876e8e170294392870b0f520ee27a0c3a70aea0ee279fc3a70aea011c1dc47758cc2190a386c70d0ee93cf602383a7077207bc79dc7ad0ebf1fc43af4771906a1dc2793cf270ee13c8e01f8f2301493ce641d881a8f6320cc3d84f378bc217c279ac13703993cce3b788330e413cc603580b49e5f0e4c34c8f1a9e5b1c84795c8330e593ca641987489e4f20d43974f25901a1fc43944f2383da3c86392875d90461d7278fc64f0d693c7623984ae9e3719e429d86d89e3319ec10982e29e2f0e341924f15871a1a8c1904f13887a0f02788c6791e1f086c2d54f0d897a04ac277423f847e08d4171439d85ce0ca41ce4f0b8abe167a340c66f0d01) (q (ReplayFast.packedGroup 6 0x218c37e89a090db1dec49889250dfa24b2431c6ff0e0228623bdc11b050a09ec7c889308e2b198447e45b9850a1c543bd41278a2e049a13fc1b3134209fc51241b39f0228b452741278cc6027c7a7811b085e00a4013812703661a643638491071e16e42ff89308b73291c1418f7a871f19e42dd85c70ad23dc20d9c11b085a1094012801503661dec26b84db0982043c29f85cb0b7616e41c789a104ff1bb450c41b3823610b42128029003a09fc0d984d709b613041e9853f0b9616ec2dc838f1306258c450886312e20cbc0788e2c8b73109400e802907a626444bc88b7141a275c43b8a43065e03c41e38e2c871f1bac4368a0312da22b44c480f10a560cbc717427f8236009400a810f09b606ce50e8a570dd60a1452341278236198c0d981270d3209fc51286e5050a2862093c6630366046c3638a15024e09fe37e86e7050a293a093ca250dca049a0d9c7150d321b1c47389a10dfe049e50c85ff1249046e1c7811b04fe1c0437e89ad0502246208dc38f04fe16e40d9811b024e1b9c43d83591271221633786491e3a1a143efcfa70fbd049e1838389024e0d6c1d14127885a1074093487b860e0e8c1c48fa084ff16e40d9811b071e21ec4428a250dca286413f8924910b0c1c1c483a306b2249243dc38f0366268437f8a190502249238acf951f2517f64bc80f713e9049e7af81268b730e3c0d98f8d14420e2408d83071f0e0e8a0d9c11b071e13540d985fd0ab6145438a85b91f5221ec697807904ea2214709820d127e1bd44a748858c8e19244f847158e2a28ea43dc90b0dea23ba38ac0790e2a192c43d89031f5209c4709820d128d21ee1448fa48e2b25d47ce86f5051225522fec09f013a15540d784c909be135407581070bfa1924325895c8bfb21ec33785fd11ea221447c45fd90f6109400e802907a619bc2fe88c112ba25644b0812108e61a1441288270e2a1c3c3ef87d51e3a12c4245853107be0f1c1da897912d6259c2b28f11127a1e0e1068e128bfb19bc14787830bfa0c9c7cc45fd851e19bc28a85fd1f2e0aaa2fec66f03ca07a4442809b1412248c4fe86f104be17f45014783851e19bc04d8685104e1c3c3be82a905560c9c0f281e9123e278428a825f0bfa3e8a389c7130f0521ee17b82ed11d512b614782a883670e3c08d84d50366226432484c9113a11cc256888105ee19bc43d41b3895a046c26484d5071e06cc44948578cf2215a449c66f013e02742aa81af111a22ec46688d105ee1924442488d813e026c4468d6702de3862446c09f013a068c0cd8db28367051c0d9488588e621ee342884f89121d1e41386db90761f52256c11b095a1d1c44044ad8236132426f84d5071e19bc17b86db0e8e226444b889d0c921a1441287150fbe11cc33784ad078e22a433d884f10f6048478e85270a6222dc42bc6990da9213e04f809d035e04a429d81ad116e0e1c3748892895b027c04e84b1095a048429381af10f51d1e0b6809f013a15540d7855b09aa005420e802909be0efc2648425003a0f4c04d81791aee354c6b98d751ae2068c1ee88ca8db7046c26a8f5a8b73027c04d83530329046e1c786db023616e452d86f50de23e7c4dc45b9871e046c37286e90dba292c14489b482371b6c1c78857023621dc372884e8237046c03c88850367027404d8a5282370e3c17c8857110a009400a87470a2a046c075810f022204fc1aa82fd097e0e8c1c38f9a8237221442b838f05f21d1c28a809f013a3ebc446813f023604742dc81b310f516e604f809d003a00542dc8555013206bc2628f9a911b221428a809f013a22344e5c555035d22364e5888d01ea143c44c49cb81e206dc4604747871e0be433787470e2220bc4e586490d09272e42b86db071e272c4fa86e5051227a27d7c29706aa0bf433282ba9397143c44248e393ae1b944e548578db622141c7809f013a155428a81af10ae1ba443b81bd11c5215e04f809d035e224c42b81b7118d1b6e44286db1f5b1a6433c85550da93eae34c86790aaa3d2a7d3c84310491b6e33c88851f4e0e242aa86da9f4f0e3c7d38fa99f521bd437889ac9f53292c37f89b49f4f0e3c7d2c2811f49384e17b866f1c251da640b87689f4b246437a89349207242c37889029f4727c437889e89f3b25d4378896c9f37047c08e88d0928f251c378894e9f2726e43808a24905320ac4144f59872612d42a04a219eb2289436e8a209eb31bcc3738a5a910b0e3c216841d004a0054442851d1f36064408a841d085a146c3328f591f2a3e7449289a1144a1bfc34c8f9314313d6617e83a307123d647d0c6fd0dce3e7e527827f12713e6e1c78885083a10b428d851d013e026c7cd81949f3b026c01380150e02239c48c86650cc21afc102825e9f370d6c1b18f90857f0a5c15f4885871e127424d88849f2b1b9c37489a09f171a643634e13845a1a146b0c769102e20b2473cf951f152216216841d013e026c47381950a423d3c7cd8d610dfa3e5442781c5115a09fc442484f909e09fc4364d61813e026c0ca896310c622844c180f1065e35840b78e129f37027c04d8195052e0aec17e8f9510c622840e189a09f2b1bf43738701137224644d686991f2717fc36348fd8bf61b1a473cf870a2e3e4c47e870111de0d644734f93864e19bc17b8f931f2a258c43188a1051e192c0788f998552) (ReplayFast.packedGroup 6 0x1641df420980ca23aa100c2c70c523ce43c340198412006410049ad834e0b8a4d4c4fd0c85057e006815e927324e42268ef892c305f44b0474f8e1a1d3a3c6c2c70f461e323a5c8350e9526960158114934313bc2ed8f450ba126762ed85d90aca16aa4ccc6590d8d1ee61d58439080601343dc4995875610cc1df49918e32262641a872293070ebc2184979875601641e048f9813e23e24bac2991e29251e4d189bb0dce26ca3b7c9470edd0c8614c838b064125c614c8320900320ac400447b88f6190a2dec5550b79206e40d862892db057c006824892d7013c0c0896781c2045a4b1c021040525860b88d7492bb0eac20188d092b305c40bd8e169013202441a87c88e7711fc2914087906a1cea042c087000202124aac40509dd253e393875703a51cf6411873c928f20cc3d247e390561f8a18fc299063d1d263a488330ea124fe0e987d10eb31e7c3ac493d8756013420083c0855f0abc17149399dce1f562248eec8e8b1d143ea493181b603e2496c02d0861249634f831e924710c4428c3b10c851e6641a87989023102c42843fd87560ff4468479b90221e6a395c79f0e55247e0bb80a69233126428e475790221d5a485c4fb0a89241e04f80e11ea1240e0be80a691f30384282816291eb00d405248ef8cfa19e429f423b84760262475c03501051a1e0b788cd01b61a1a3a6c8110e99239e026809891c7128408848dd853a0a6c018430580820c12012c025002e110c05748d180ae10e425283be919b00f40bc80a29197083c78548c7807a02a479285f0901b1fc440648c1887a02ba2a3c0590785150e2a384210a8522ee211842b0a811b6633c838d120d0d1e33c86d8863b1a7c36342b985320d1c15d82b9063a01540f980e1006122de0268401078522b634786710dbe1b32454c297020e0c0415d48a583ae3c8a396c72d10661c5a44ec42d083a127429147c58f8a104a44bc77d0f9122360208877814a21c6231886b8e561e7c3e8471b90461c6a433c83510111e863d084ac862f0a440a8831690c30a4418b48419086210242dc4f7034a056a428c0db02b51e9e15480a48f231cbc3bec8350f4d1c3e39080a28d0f056c2fecf290e410c1618280a28b7b127428e4305876e0aa6395879f0f5d09fe79680b284ef03d425641b390861e42093c66f0d0d046e09382870235049e0d9811b024e0a0c4d6809f013a155428a81af115a06e446c41b3824e143c13f81271f56049c13f85150236009400a81b30b8e0aa408b8305013e027408d81270a2a15540d7827712721b9443088dc860b046c13f830506b224c43728938860b0c141d18241071f0b6c0a642a98cc20c1414b835503f20ae20d9c11b04fe0c140938515083a00a40128015078a0e3c37288b713ea28dc15484df11c60ed42de8117052e19941aa81b28b7b027c04d8faf0bfa15266b1816f1c290aa64fa8649116e19bc04f8025002a044443b8faf05f203cc4bc8685051e209c387877d05520c9c1978f4f13210e3e28a842d084a009400a885b032e16f445481111f5e21842e784c70a92219c42889e1137a0e3c4ed48678a2a229444b838f1139214644680f301ee2142430c025002a044404f809d13da22c4438855501e638746e081a51ca116f6014841d002a0f1428a809f013a00942dd85bd13da28c445889cf076a218408888710aaa03cc71b8e15034a36e2430ca57032e10b4212809f0136132450385490a6239a40b78d9490b7027c04e885b0b7621aa42dc515004a005445481111f5e109400e885b07b60f542e884c710c20e3c4b38a2913c2219c07a8a0090c3009400a8111005210741e28861113a276c7ae80f31c7522a627084df0ba1216e28a809f013a009400a81111f5e216c26e886b9396237242dc025002a044404f809b12b226f444b885b01ea35ac0b78e1c871f1094014801d09520f6420e8015078a145401283db0ba213840888faf10d60f1c1c7486b92d6279443580f5076a38ea1c7c09f0136367c7678e731c860ed40b9889884ff09fc093811b084a1074014801d002a0e3c4638f2f13721b944d885cf0b76134c26385c7132a0f4c1df8f72871f09fc093811b085e10b4212841d0052009c012801d002a065c45489b10b9e16ec26984c70b8e26541e983bf135226644ce838f134a0f1c4dc8549076a14c476548a984fe049c3728fad137122862bf86429127048423984b084ff049c7d6827e90f719e429b86d905b612f2431c7810e231c443ed8484871f1a6433c85690ba2196426984c708fa190c1698f7884ff1bb437f81270236109420e8029003a005452b85cf0b76134c26385c70782275c1ea8a4313ea28347b68a36824f049c43d827f0236049c43d88630cee19642dd8029085e009c2e3838e90f70a0c08d486d851e1b5e32586d68ef712e42a045b98922190a093c1270d8616e236bc66f05da3e3a2dcc11b0b961b5c33c85b88daf046c2e585b9005210bc013811b0b8616dc1c7c5690d321b5c7b78699085a109442b8f590dad049e08d8127052e0bfc33281b384720ae2093c11b085e10b40148027004a049c3bd86590b96171c1c7886d143206cc13b892c90db21b413b81b313421bb4512438f8cb21a641c7847d096a215a436c41d085e181c36389250d321bac49c477b82361dec431827710d9218e4318a19148e1c044d648639ef6))) (q (q (ReplayFast.packedGroup 6 0x7b27f4c7b50f953f9e22e8540847721ac05241e3888e3af20a2c12f0062059c2b382170716078c171814504753f9622881a3016d3f8e0058fd08edf011c3b78f409fc3007c04c4fdf8a0a06d23e2c7370f891e4601d844f07be20e43c883b891f306ac47c40bd884202f442d4fd58cd23f527eec3b90f5a1ebc3af871f03da002c0414f3b9e7607b23bcc3790ef13f6e023857507753f66035844f01653f5e25d83d28b7b13ec0c785bc9fab07ec7b54f9b87fe3e6a7e9c3ff11a13f462f082449f9f059c7b781629f9b01bc1d683f50fe13f2e17686829f931d9c1164fc783ae00427e2c07114a70eb45294fc381b63e927e0c6a3071a3dfa7dfc60f0bb53ef61c581669023017c4084fbb806e017c7ac87190e2e1d2c79588109f73066441c4fb789320fa41df4fb580a610f424c83ff077d052e2aa851a8287052c0a182e292471ae478e89229f670c0415d4fb1876a269a24bc4971e393eb60c28fab81c2059a7d4c43102ce1a9418f45819312210a249c3bf078216042494fa785c61a2c2ed41f583ea00c22a3c5930a8d1a1e0cd84f70d0d3e960cd84f702b5079e0f387049f4705e46bb8f58935b06a44d647bf8fb61efa3ecc7ef0fb13e8610789bd0fe53e7e23984af09121b6c3f04a078876281a7cec65f0d163daa7cdc4a1077d1d263a481cc9f331e143b1822c829305240a082e29e6717841248f33014d3e5e7c78f95839a1cce3ab87329eaf01247ab4833830a20ca7c9c04b10553e4603a82e29f1f11447c74811833220440594f8f834602ca7c6c0e11f0f012424e814702213e0630c86069ef712d423e4f7980d6113c0cc816f14b7296c0594f73887e1afc25385229ee3148c0b38f6f87161f52734ce690c853db60b580a69ebb017c04042a98552028a7adc04101493d6609b80809413162c5044f518886096c02880ae9e971cfc3934f47895211fc2754f45834a1a1a0f8c1f100613ce6087866b02213cc605282a985520ee278ec5e71e2b17943214f13821e04443358f6a9e1f065c50a40ff8056035c0ff829f01fd3c3607a8ac89e1726a432185e708613b2e110808291c7015c4714e6981c611f24f0c02b040504664f082ba8227046400b81129b2b10fc2cb85871b2938de2af820f0b3e194c3ff87c30af138be21f86031c331afc4c1c6b91352260c3214d959352148428e86b90b71354e6a980a29aef26440514d678e5e262447a4d538e4a1c6c04049e980b227a2697c9cf0e5d28b62c58a2c99db01642cc83c494b73cb405448a18b12228252bc3911efd294e1f987f0949f1054211860694973ccc12249e9887616644f444138e9a104a523c60f0c0d127e2f385e50927124c24f864294871ebc39580a2947718642c68606940f01342508a06946f013c08b43218d4e0c82518cf2b016528b6029844113d128a60eb8244944b0fac5044a0788020efa4edc5e10f1526d650383b892731ec41e44925881213ba465c1df0061224e1ff83bc90b703840b14843806a028a41dc43900ae12941e2483980be02ca41ac45b00e202fa419c0e1022120ae11e809890471a8c1c6831e9043069442d881f801202ca40ec3f307a91c2e020870a903719f47864817888e26d23fbc3a713b51fd633a88928fe719cc46547f188b23d1a2d0c6730b41168e33985a28b3f19cc2cf43b7874e0eda1ddc3a707750ee61d383b8895f19d425747d78cea3c72341c66f0d051a163378684896319d425846cf8ce21b3a369c6710da51b3633886cc879b0ea41e643cb87520f2a153c28f054d0aae14782aa87930ea41e4439d86e60e723eac29912491e8e49c84470fa91e5e3d187968edb1e8c3b647bd90561ef23a0c82b0e811e7e41587d68ec31e7c3b047378f3e1cda3c5c8350f15004641a80108eb720d43ad47e78fe61f9a3edc7f30fb51fbe40b87f68fdb20ec40d47eb907620e23e1c83b0fe91e4e41d87928f77210c3dd479d8fe21e7217dc82305f5049641181248e13208c38447b590461ed23c3c8330f0d1c1641987048f8320cc3f74629904218a23dfc81f0c511ef640e862889f31fb427c47bb8fd613e2209c7c108251e3e3df84128f171ef420947898f86104a3c3c7bb08250bee3c782fa858f1e2c16347418f120b1a383c787058d04963a0812480231c1c00847098e120042382c7050021288604f809d035d28762278f30918301341e048b7875622da456c09b11810e061c088ac8a8f0eac2a34a198cf23d2a50ac09f1ea1059604f816482c3027c0b04167813e059a0b4c09f02d10f661d683d887a30eb41e840bf813a02fa36ac6790da90c9614c832486470a641914163813e058a23ec3af08f902be04d80ae877f0eac1df40e9853a03a215dc2970575283633d8f0e8b5719ec2d543d7875a0f5a1e9c3ad07a515a61d88568877b0eac1de43c587560f121e1c3ab07850f061d583c083c70a6c0f144bd8cfa12f2468c3ab11a128261d58f12940f1df438c4a038b4a190a500c56b0472080a4d4c4ff135127f61d683e911a127d6391872e923310e448c49f188b21dea4f6c415084214722c7c5810b1e190a4f4c3ab09320f120f3c1e701f127962f088c68e4720d439149e180aa080a4edc0410aea1c2a391c7230149275e2ce85d4939f20d439180a6937b33b4113471f8f3e1c7a4dcc4a90262139a4dac3e108c926c61d584390932) (ReplayFast.packedGroup 6 0x4236231846707b6183c5dc90909d171f243e889890e961d648188fc3039e33c46898197015e005c50a4ab58a9638c471c8d090732156c2aa8e491c9e0f8c22484630f921f443cc8759039e065c0cd8e1b02ca0c4419e4a7f8226152c4608a7f1c6234240be8d691d1603440618e49156a36fa745c17d1ad2152c0db855b0aaa392472783e30892118c3e38f2b1072030c6df4ab587c62ad253fc54b02f205ec6c78d29026e29fc1ed846d1d82030c6f58ab580be112c7fe9054837306e40618deb0e5b017c22588390e5a415253fc17b1a5204dc0bc8d8f008a428453e81b901a2030c7608deb1d160f8c225822120b529f653e80f714fd230675b817b1c711d1e289851520d2199435f86630cc21b0c32c8645156a230475b839909be42843a3817b213e38e23a3c74715862b6456a82a5054640a4846857ca1430a0c845474795862b6456782ed20521d1c247509f82fa05c46cb896b1cd5230626f88c0a12f157c1004bb782de40c2460c6590d86198435f866520d2145428986450d56198c46081310a96156c2aa84c9176e0e647608d291d863a2c1f184490442118c7f68084976f04c45db8ebf1a823bdc01d9097213a1d443aa8f2b0e363e3c0408e0107be3b9484ac071212942760e881d3033605ec0be8e751c9225ac6d1509780ba017c0328e01212a3b925dbc131176e34a476183e30892118c3e5871b20aa017402f80651bd63aec84ac45b07a52ede5db9095212d426e298909982423e7a84bc28905022d925dbc645176e42561f18d4c976f2edc5dcc2830bb52ede8488bb9177a2e745db817b08e60bb4427c84f20513a2e1cc8d290bb60f8c01d860f050211a400c87c90f963a2c3be871b07720214849c1e9169142465668acf076a2b52847c30707452ad626f83bc92cf13241e948c1811a230455a817d02e205ec0668d6912ce35e255acab5153b05e40b78e3112ce3992460c0951182023404981310a962a7475b908f039a031c6f581a30aaa3b0a847c753131240c455ac0cd1b1d2a761cc81d30ea626243cc8ab5153a422e14485da956b422c56a827d1569422e843834105d2422c13e8acd15b22b3c1da857d0d0a42363e18826a11702bc00c8d8720623a52844c0191d29421e0f48340925b24b40b3508587d20ef2841c3e308c5420630e85da871f0c1c1c783a297470a941da8ba2a0ff10e41e2507d904a1a0a83dc055022a41e60158204a0ef01341e25075889e40e2839ca67158641c607a8acea0df0194382506d8896118a835c00b03d541a635f8f08a0cf069441c506582fe02a2831c439077941860c88112a0bf14ec1c989c2a0bb11040c980aea0af01641e24aaba0ae417455383291555417682b832b065e2d1a82dc05f1462020a82cc297053a3da240ec0711039415e5548b45066a2d4a4dac03b136a4152811c10b20452cee1068211167541561f1803b010128de14b829d146d20867948f2b08a220823a6c74d0f990aa602082a8a0a71d3439380a8a04719ac15e48458d1e408c35a87eb1089414622580b6a09f112c232504d912e1192825c045076d3f2e3258fcaa09306cc41b504780821e9c1db5045888e1192821c05f0105410602a810e8e170e9c38543cf897a0f3c277427f80be09fa81fc33f067a0b9c155503d832e1502292c06b0795147e28f84190a493eee0b68fbaa0773ca40ac503980d60f22435c86b08cd1cd63948735014a000405950378bc2092281ac065079140ce44b83b6a06301040514811826e05b406d80fb0e723cac7948810a05f004c00f85010312059c50a80af0a420e2c1a787d494330fd404c84cf07a518362df82028c0b181420d860c8d3b14dc50c42158062237410a82e28d371a6c34e8430a05b0f74231502b875610e421850298c961a12813c69310c125c61c18970a04b0d4c1d150238d1e1b32810c64f05e20cdc13b501f87223e0a80ec361115102d622584650e6e02d280dc699068d406630b9017886e11c23e2c1a509ee1f1405947b38e4a26243d48f410f660ee280ac03f0149404e20685f09fe73fa440b41d99d823fcc0ec8d2a9f93093c05748019f9220f20f1c47d1e2907660f18ebd07b6404c032803b0f4a1ebc3d487b10e3e1f2c1e583c9200602040418463102e04d409e820f0a9e154c0ec861f8c26204c40087e308ef167c31384ae83b3083c1d385e10f1e11dc25787e50fc2200c3b4890f0fe6167c113861f03b212b479e501380ca00ec1dc83b70ca6404c3e387cb0f621c6c1e583c92006403c041501388c640462a98ec8917722ec29f83931efd076e0ed821104893e860eb81dd83ba076c3b247b380ca1c643d9808101060f2c17a8fa0a01f11cc24487d30ffa1fca806c7690efd3ef67de885a8ecb089c3b28578838b01947d1803b074e1c643d987c901020f2423181350a9e071405183050e4a3e7c3d4865307713f9e27d8fe6a01710ac30350098a0214723b2c7c30ec9401e215851ca00b135c28e5003806e3d62800c49109363c727ffc18110b53ff67f684629ff714040b34a3194621c5a002c771131217843c580a7014a055400282489e2b1834303869b1e293fe62c9883a9fef162c41d4ff58e121c927f9c3ff1d713fc651887c68e6f1cdc3e84fef833202ca3b0c761101d3fb638f87d09fd701947d1c0351f4516662cc8251078a127c30341ed83ae)) (q (ReplayFast.packedGroup 6 0x1b0c33086630d7e199483486d701561aac0b58ec712aa40c4392871b0e521e7402084ef038e13a41ed83990aa2154c77b8e49097203142048ee51d4635040329087010503164d2827920f502ae0d785190dae41a435f86630cc21b0c32c80ab018a38c441d818f1d6e363c0b5903113121f2427783db080a0fcc7608ebb088e118a062c6590d86198433186bf0cca41a436b81af0a3202ac1cc8645018a273c13e827904da2e845e68bc9166e2e5c175884e939f196436186610cc61afc33290690dae06bc28c80ab073219144e780c494c308e400c49a580aa269410349cf96ce2d345c38b8304e20a0c1758b411652213e10681e90e8f089c1e2cd610d09071e1ed82a8818b03141cc8a80818b09f453d40ab82d604c476380ab031206146b4839903a61d4c4c490311c720f1401980a8815704c4763816b0156071c3a380a1031e386c727839903a61d4c3a887550e96208438d8fa51b7e002406280c10542415468447478156071c0988ec7073205ac3a3894f20611d1e0b58da71af2074c3a987510eaa1d2c410871b1f4a356c00480cb018e0a8482a8cf0815704c405581951076365c0b58ec70732074c4e78752815702ac0c7907f1c71071e0988ec702d60e640e987530ea21d543ab89891e561c6c3e69031038e0a8406880d3019635e46788d5b0076066402f88390102113c1ed8d9d064312e427241c7838e0f6c1f183dd0642367467883ad00de1fc2190c18f019a3422150ce49031e368a0e3c4630896111c0e38dbf031e356a0e3c0c31f8a36720dcc61d08e106be36b90690cca1afc33186610d8629fc09887470a3a13ec2808a67107629840e38ec31cca15440cd884f02de363c02780af04fa06e458e81d117822f240d78757076a03143e68a6f1d8106e606680d11a5206e476041c78cca198c33082a1038e0c841cc8971974209f45a643218c5a191419a832f12e22f045e48baf076a0c8436c8bbb163a2f3c266909b178925c613e897116b5071e33286590c5a2a7c55a8ac7038e2e9a563c27d16a12ad619a832f156a09f44b88b5e956b2ecc19081bb163d2a7e332862d0e021b9c37e8a9f065e2ad456386d917620a045a94ac797aa0a045b64ab5a11e25c4144838917692a7e54f908f05120e245d64a9f9752406c1c981bb16350a863328659109e0a8456487010dfa2b0c1448ac68543198c330865905420e6432c8645153e2b6413e8ab8953f0bb4155890f15690a8654f82a1159e0f6c1da87011596424254fcaff0e021bf456a828915f90a86150864503d22b3c3808acd099a2a7a566cacd04fa2ab2567cab904fa0e6456c4a9f8e021bf434288270db62a7c55f8acf159709f45574abf88e6122254fca9f15a20a14576484f8cca198c33086590c8a2bdc5798ae3158a0bb41da8add099a2bac239884e956b209c8144a619d6e3b64735909f073215440cd8ad315221e0e1c3908e8e8f1b0c33186bf0cca41a436b843508721e0c5308eb71da6427c1cc85530e8d298636186610cc61afc33290690dae196453f8783088210d420c8415026218b4322814701aa298455f8ab50ea61d544c4871b206233c46d190550aa60f8c0318af31596021255ac3990262074c0e585510aa6065c77b8fe710b615142668ab50712423a565caf7158a0bb40f48227201a0aaa55fc0d5073205c40be8cf11b4635e42a983e310b623e40cb8da703a2112454ec7570f9a118a530c0d51a523b046c783e314c205bc54e8e65002e216c0b381a9063d29862a9903115ee1c9c4c487570f9229840e94ab5873242440b8817d1af129fe0898a670f061472533ce31073213ec2808e4f1c3615440b8819b15a62a441c381b1059e0e8a3c1ce31073210d42208e491ad2154c0be874795a609f455946d7a0d2199435f86630cc21b0c32c86450a961454289874702261b5c83b87831c6238e41cc80cd01a6031c6b48e491b7e05f4818844b14ce262414182891569299e20490908f071e0c53f4a63a0e6298c0798a668f0701e42a580cd01a6031c3c18a6d018e034c0669073048201141cc8a9a956b1f242ed83db08c52a6e7608d8f1bd6028c22589890f92118c23383db1f7d1e0e022854b072a09f4138828300321e0c7608d8f1bd642840bc80a308960f6c438478382f601142a58783054a361c6ef90650e4e1d5c0e7855503463aa23c1cac915361e0c55f4a7f82263adc460839920e609f414180191d2a0a9455346d78cc619943a390690d7e198436186590dad29f62248f0294e321c40514a6f8892118a533c0f1173d298e53e8a668daf1454089850b0a26152c35586d720ae0ef41e283db08da004c019805314c638c47248d6902fa028c4c487c908c615542248e4e94c703545318a6d82f205ec6c74a6394e2298c5378f0d15cd298e2a58a6d14c529c675f8d411d4604dc532c2a514c929b63e487d113121d640518d8f19e20e64535c13703a5298e2a5846908c61bfc372844514c629ac79780bf04d23e0a535ca7101ea2ba2531cac3159609c479780be94c31bfc23446d7822629fc55a854b1d1629945358a6d14de0a3c5308eb71a520ed42ad85551d823b0c22484630f961c6c04281e90dad298653282ed07320a9453382710506298c530820d205235841134e8b8a9604dc6948d310732156c2aa8d411a8e112484687c91d161e6413e90710681) (ReplayFast.packedGroup 6 0x54579c23704052ba634886510d692b66225827f84fe210a0afcf431e52091c121841102bd2b5e34186b515ab1fac4134ad39e4207ba568cff501492b3e2b5847f07751b3e34986ce959b0bfc33481f905791d0603380690e812b2e1c383a295930c0c15d4ac786be148a3cdc79b0e4d2ad604f809b03292a7e3628608953b12742734a9b83260962119c2330b523d52541c6c30c852a0603e81bf177529fe0c480ae94f71144833425980a20962537c1a901c23ea212cc259015d25e603283e112f2205a536c4b90a31299e033819d016528c632f88a8939f28c404047f180261fc24b1c01312c5268603783d492f33fb4041493985fe0ada496c2b103fd249611881df03fd224e2248466838b111c0e2484f8832402a1e1c04d078520c6148837b0f19206e10785a18abe16823d5c1a110711e6604f8509063624b2286c44f0a191de621989788567080c00c81e10566190a38ec0471e821eb4386880d0aea075c2f08f3d206e17d414f83110d560db236bc17d015118be40485f08c4300ec1f183b68bf301041db454187fe1264831450d8f623cac0359039016612a481e41db83b63dd21f3c43507cd13be21f842b0bf2148a274c0650795123e2c68604890f0eb41f487f088d701c421ec3ad0fe1101e3bc8248877f123c3108486861704843eb42a180e63e42095c43d077d048e0c490088127024c185814c815706ac0b440978d7e198c330809705423b7a04bc81b01561b5c83486650d7e198c33086c30cb218bc091812b1a9a025c06380cd124a04c420384490896111c7038fcd1bf5101e2a98a6d07322a740e9409788be011469480cd018e213c6c784ef02f2154c04b8a9a825704ac69480d31d8104ae022812b080e11ac6a080cd018e02546d18e0109ca419425487211e561ec47c78799106111ae098817b0732011421a80d101a6032c6788cfd20ca1c843938f2b0eae3e3c0e58d4708d6065c27d89ce880f04c40bd8399008a101c06880d3019633c467e906500d61c9c69c87570642072c0d18d46880f04c41cc80451a82033406380951b463804272906500d61c9c41887570aa24272095c12b080e350406384ef1c020fd40358ee4880f034c0658cfd09de01ac1f6c3ed1a7104ae022812b01a2034c0658cf119fa419427484ef0e4212a41f687b10f3234e2095c0451a82033406384e909de368c70084a907ea41947728721089e24e2091c71d1126206c05586d720d21afc33186c30cb20e640bd81370f56074c0e58551032e048c095805f00ca101c0658e07064237ea203cef710623f9c700412b888a01147ac8fa30e3214344c4844f080e04ac77b883109f61502095c0d10642369a091c6590cc61afc36b80ab1036224c38e817b026e41a41cc87ab03a601e407586650cc21b0c316812b09d20e3c09147ab808a1d4c3aa89890e364194801805f0a19048e272817b073201e4075855102461bf45d38ad9054a101477b8ea304720064056819501aa11be0d58fe682471394237817b174a2f0c56b82a3054a2f442028bc71d4608e400c80ad110a368c0918fa288df11bc140828700323a8c1528b4682570e6403c80eb0f5613bc1c7812b17762ef40a686e705963dfc5df47ab826e05ec1cc80450f5614348328fa30e4e01943ab81d30aa220c406583ed1bf520c677b84b91dc914362868da3018638023d5c4a9008a017c7ac87190e2e262479587b11f1e0f2420383ed09723bda3ccc44f07911c7644980ab10361b5c83486590d5601141cc817b026e154c0e987570ea61f343d5871d010e1e6423183b9076e400c0428449090200240308063210e03e415182270ec61db46778831095e40a45f18bdf099a2a0a4aac8310d09224e35f86c31d8d206e05580eb0dae41a433286bf0cc6198436186590c620f6c8318893103613bc4278d2907c63b0430e8954909f011406680d3018e024c75f855314da2a6a40dd069073218bc32c86630dae206c32c86c30cc2198c35f866520d21b5c05583db20c6224c318884e91830b642d5484f87b603ac4aa8281050e0a2400c88c10aa6213c5d18ea292ab13bc272812b1342176c1658093029923065e483b51781206e1ed84350c3a206c238489387b613bc272812b0262224c75b83db01d60e3c0a6830b1182420476948c187320f6c2a98ba10bb60a94140908891273adc07580cd01a6365c76988c10732154c0e98f611199213e00c8ea3054a2d2a28cc4fb08b214fa286c0d10196356a203c0451dca3aec06890651b390a8621c8892835f017c22580c59ffa0202055d0690d7e06bc05580c5080e35a42a980d10541101e0c78dac818b196433086630d7e41a436b81af0a3202ac31780c50aa2154c286846b080e38e41fc83bc880f146441d8ed90642101c0988954880f101c698803502d635dc4274407880e051c277484f9d9a34c401a806501020f6c0dc432187da0c82286ced310763922062c0a10d861afc83486d7035e02ac763816b008240c439287270e361d5c06281310a1a0e642a8855303963bdc7248197028e350406a8fe70972071c772450d818a06bc32c86c30cc61afc83486d701563b1c31780cb026205ac81887270eae146428683990aa2072c0cb846b109e273e2a084cd0371213e7278e07030a066473d446b88d6206e2298455103613920e3c06507be0202062c1af0cb2)))) (q (q (ReplayFast.packedGroup 6 0x294394879d0e1a051431282c50586188c148828f0bd609541218c9f04ce1ddc3f5833e8d670f74822433f82fa0cfc19d83990d651e6e054879b067538c63628437031614042ad85209c3708ec449c54f1125338e20c842b0c15324e1ed843c94df0274483818514dd092e1258a9e98f318643b9486b90d6028a63ac01b005e07fa125c619049528960708168940f1054211860a8e7719a47b543f18922148a125c73b07e2163411c884f0c0a006421f8a3b08461774503824b12c602fa125c2910526010413082690faa092c0b5816f02fa059463c4a0781760a2c17e8aca87e31cec64f817d07e2324a39dc73b140e163411c860500320d541454a078e76289421f86c5125a1814211842b0ad602fc02e8a06944b065c21f86c5125a1814215856b19c60a54148804102d6062c05187290e421d7c7948159144a31d2671c0410a4611fc3d3c7a707751cee130843f125a1774215873a8497028c394870d04951cee14882930d8a18142b5873b04950fc602080a30e521e74148828f07e20cfc2b586ab0c09336e1588018974f011c5d34a81837a2a023e2c4510f89124e1ff849299ab110481749b587c626d265ec4f71e89216e128885a9747113c5d146838de21a0a654c04520c90c862ac83208daf00d436b4811806e2042643c2fd204928ee1288a3a92270844489464b85da192a492c04b1249149622785248d9f0df43674c5180ae3e6a606c2ed20512fce1be90269683140c7bd45bd888216f254dc44115352c761aa8b1c8257014c0954af38602408a568c66520392a7e0a28c509433108c30447738d8a181239dc0410ee61c343d48729077640c40b5873a940f01041d3829505261c1414687a502d61cec1dd49a184aa24b24aec89708c924b621f8a9e8233046400c4897912e0ee242dc43f048218640258a3b0b1a080c0ef81e10846102401087f18baa176c50c85aa87e301041f84789870a423a39fc1851f191ce62b58f808e131b146d145478e1a40da1f8c0a50e521d7c512428d852a0a4c0208ff52061054e0258af2828b054c663854719520e9c39c8c3500820a54149814520621c84382805f01a630320a2c739186a151c6548041074e054c663829505261c246378ad102d61ce461a8bf3051a0174035805f197a303422983f1134205140b78c86828b0f4c02483ad013e0384280814514291c2639c81791869151e2a387b91819151e0a98cc70a8e2e7c63745478e7230d401a81790e121cfc39388cc87fb015449641538e7230d40a98989119a029447a8c6f008230344ae8ca882a7112c3e4815319b61e242a38ca907c60f746068cbd1f9a33541fe854f08cd151e3c483db0e7230d43f88cbd1c3600f401f8c6f192612842a347f187561e241ed87c902a6336c2258ce30c22119c2a68cd50fe22ea23c4c7c902a6336c225846507fb184467141538e7230d4225829105260ff42ee842b04921c343948735119a0294053819718de001c0b5885b0f12054c64343fd8c321ce461a83fd140e10fc394875f0c0e15ac5128a3b19252896149828f007e07ba503c739186a23346378739186a029447a8041181a281c654493d874e0c123aac73d0ea91ce639c80d1198d1ce61fe8739127a31bc0c788ad1952033401d8c0c927b00dc49e47398e72017c49e47398e7224f60668c0c8e73112c49e8c6f144a05ac38487391e563ee40c48c86944b24f463783fd052a0a4c4568ca9074e0f8c38287171eb122b602988ac927b0ff448fc04f031e1d7622080ae8e130a54147840f826e03e21fec29505220a4c14783fd181a017c2078c35049e095c6498cdb007240dc3b9875d0e1207bc1d383a90ad632a45128cbc881f0a541488293006a029439487210e1a1c142078248920f061448343fd85220a4c0668c351c62327c49e8c9304a2336c81b870d0e52247c66380a5119a010463783fd1951247e394844b014e1cd4466891f02d6065c6378907190d24f60668c35007e2d0449e8cdb087e033461a803f1c62327c1488293051e1d7c386879d03de09242b585dd05220a3c30c86030d5605f419f493d819a30d401f8293051e3a2c394875f03de15ac2ba8ca9087224f2745c0cd202a30d2718c0cd186a0a441498255049a336c6499037007e1c345a04e1b80d60ea414a829315a137ae03290549b4f111c1f084e89343114c4d0414b89f6052a6d1c5010316148a6c7c45507cd35de2d585d49a53050c04c4cf18476119a676c23b209d2f8e22c843097bf0f7479f4bc9887e14725e3c10500612e9602e8a52919711245d242af91960aba5e2c05f1f1d115e22b8bc3880a0f9a428c3af10a12f06220818f01c214047b88ffe977f05b47e14bbd88a60f9a5ddc05917512ed603884868ef3004c5d443fb87f6164c3bc4bb38ad60ef21e0c05307812ec62c58540878310ec1fd858b07812ebe21d83e90b160ef25d6c43b19d92ea621c8fb6824711040914ba79e760ee25d2c54f08c52e8e1ef90389743014c24c812a89cf12e42734b9f87f223425cbc45101652e1e02780ae9707068c7cb4b5b888602ba465c3ad00ea232a35ac6910d692d4e296830a96a319ac0858fb2956b041c55a4b4b84223dd2093c2f7024d2d1e24e82ba96831ca40524b2989b6043a58fc07d04591a0e32386828c97192c1534b1d85fa2c6e3328f6a95fb06cc4304027804e) (q (ReplayFast.packedGroup 6 0x258c7cf84090266176c2678b6e879b3e043fb81ab046e093400c829f12c60f340698041014a1c944c4873d0f923dbc0bc902f081204cc5568131031603e406d8dca9edf36ec7bf8dc2879b0f343fbc1ab01a61fda790c67b0cee17623fbc7f71d4a010405289890f921fdc7bf8eb29c2f0a5c14d81fe90570ee41db856b08fe20aa1e6c239208906ae1e680cb03552ef615083930a7d076e227806b0a4a41d45338f8f03b520ae02a824d0562064441543cd9c2e08e40d5861d079a010467f870b014a15ac39087b1080a17542ce8525177a34ea71fc19920712bf657e87629c2f0f343fb8d208c4b08fc7d34495920e3b0c7b78f20879b06ac0658e17047206ac30e8041014a1c843d88f2b0e1615ac20285d50b3a0f3424a862500be14947c78fa31b1e38fa312cdc11f4601946fe44959f0606aa226c61d17850f3670b82390e1615ac0d5861d080a17542ce8041014a1c9438d87210f621ca43ce904708fe18947c183cd00be149424a829f1dea3af40be9028879b3e0c385856b04720104052904701d6187420285d50b3a15cc392871b0e421ec40208dfd00ca0f3422680811f6f047c7cf4f838c3a3a6e2028bbc9c2f06ac06581ab00820294385856b0c3a1c9438d87210f623cac3fb8e1700be3e3c4758221080a17542ce85251d35139e2ac84e69d372ef46c78e9a9c2f1fdc6f04a25852e3e0a312c24d0c491c3e05289890f921c84795844b1322188e41c81bf20d9091e0208179026e233415487250ad61c6c39e80851f86188a0d5c70f1a861c3c8199053048e010405281ab0472289470b844d1df1385e41a8ee6944b010405287290e1a1c2c2b58261144a392c7e8805503aa09b41014a2584c20294394870d1fc63e8a123d0330e1e414c0d5823900820294394879d0e1615ac22e8247017e004c0108963040a093414f8ec102fa40a47804247808240cc05290530e1e06ac394870d04c2385c76085e102be3f441238e7700160c445128fb69c2f08e402080a50e4a1cf438d870b0ad640f20d5c041014a1c2c2b581ab209a3b040cb8041014a1c9c3ab87250e7a1c6c823847f1c2e3ffc6668cc91df2392c22681a71dcd413611c87250e7a1c6c020903d849a336c00c829f207a392a70bc17d014a1c8479487290e1a40e473b41ab80821c2c2b580a50e423ca4392871b0e7a06ac0cb87290e1a385c760904d1ced385e2938239049a336c00c8e17053e188c72550538fee1c3c752444d80821132827c4df0a3d1c3e3878041014a26243e48f7f1aa141167c08cda8e1f41143874fff82f204dc3118fff03951c3e02080a513121f247bf870f1de941360bb9038a08b40cc02080a513121f244658f7f1f8a3c1a81ec1790c4540e61899037001a0562819c0a101a940be02080a513121f247bf8e10a0531ac4813c39906813dfe3088f7ea04b18447084ee9a04a3ba41ef8d44a04b0f741f18d3c8e8f0bdc3a350238aea202a645cc8919160b8a80ec24d0515406e2cd85d6939f017c4e74bc197822012807c5751bc1264647a89911eb9336e1268cdaa01715ac798500995ca11845714fff82fe03d4194808100163cca7c6d03308c91ece2c88665003115962ed85d90aca166a387c0411f19113622687b282bf0c4c0bb815f0e1d16e624d85b89ffb14040c585209e43061479040ff802e03fa7fac1910a3d23e60c288f89f87088414f80189f7f051c099434587060d143ea4fb79f46392a076c0ed010115e62af86530af23d9c3fc4fad935a20d27cbc16f20a63e5a7d5c3b103c200c2723c2970229385e0bc816f1c8e06ac70b4fa58a0205a27cdc9a902d13e5e0b78fa49f2319842cd41a9828e06a27bdc4491ef53e3622387b29f070bf41714f818ad61c2a7bfc55308d13dee2a7888c9ee308ec8224f0f88fe3f6a498c171026e0a94498480b8772202c2fa4e759cea065c48340d781ae3c3a07dc17b01f50f661e985b107b13d663f3830a9eab0e244e144958102020c098822120f5038e24a80e2835312740d441a780aa069a7a2d04d1e7d26f63f9820f027a26f20edc7d71296076a7a1c0830aee403a75dc171174f0c4c16240e381c62d02100c4f504011efe23987bf157d20ae08b802b040d03b60768704830306047d5481d88b620723b7c76f055d12ae1ae82048267012c204882a824b15d45d340d9852e0a6c102406d81b201b409984ab024934a62048f568307060c0b34bc18fce1f5a514c4091a510abe2f08a2883530ac483041a7813a061448380e1022e069c0d482ae958f116c75d47618ec217d24b5c96b03021104280891f158e2f0253fc44114fd3d061ee83e31a753cee0c48f218a02148a786c17b03a514ce0cd84f70a65104e27b8413177d1e4e3c9870682cb14040b24f0b897e148a512c505144918be31788929def3b6428e86c313513b66290851f093626a2769c17d039d29be2808a6e9d8714047d641fd8732073a0fac1fd03e9278600b89e09d7f106421586089d7719ec33e807107b113be21f860509de182a3b9c2550ee53ade11d84649d4719ec1ec4e8b887e3c2a64fc43f0c0610ac28d4a19882a286244bc89711952696224877789ee1e1a312c2b1134a006409882210109188e09b9003091f002407c433f8c32123a162c4f703360572161c29705320db2133c29d0532059a125c3dd08c9090e02082930496) (ReplayFast.packedGroup 6 0x240e480f8827704ec5b242099d8237540f58ec8840301046dd8db5014a26243e488cb1b7a10242aa8dc303d7154c09dc5db16722f747ce81e9175503b607681dd206618640d08041074e04ec05290470e421c9479587a907720c1474d8bbd1a7606ac6a4413b81da0774819861904860f346858041014a1c9438d87210f623cac823899106fe3a6c72140ed80820f340ee9033014a1c943d483b90ad61ca43ce904708fe10dc30c87731b8203b467c855b177a2f0c0bf8c9f19f6108c14686ab04fa09e451d8d0110ae0e642a88cf7210e0802076d0470082029439287a9077215ac0ee86190ee61cf438d87290ebe1c840d083a702760944076817f03d503b60768e9b1bcd04ee02080a50e4a1ea41dc856b0c320a345e140ed8ca6019410480ed0102075c09d41eb9bc2075c15280ed03d6002403d80f88643095463c43058ca60294392871b103e1c82135c28b059a09aa0eec1dd01a607742f6830503423bf2182c1a10896223434b85530a9e3c147e68ef28547154c70741dd879a06841d3896d03ba34240bc88cd060a1c844c4847f1e561f241518d410c3a3a6c1908d390356351a0eec3cd12da068402083a700be2a044c888f5208e1c843928f2b0f621c6c3d4808307720bd432981dd08fe04c402f8c6906fe3e3c7208e4f07e6139a540c05f079a06847d1877b1c9125b60d08dbf19fa3e8c02e8065119a37ec4c48a530f92381c4658f831c01207e4c8805f20860bd40eecfa101d904ee09d81dc888b0c4c20543ed84aa076a1e6c3cd18160fb21e6c3ed12da40cc2228619008210145de83cd07ce05ac0c8818508a602a439487210e1a3cac7948d4903562a04693881f1a1d2a0669381771a1d11161f6903312da01044c888f50e421c9438d87a9088a0ee21bfc04120860bd402f844f174613a47ec8a1d0cea047c107837f058e3e3c7ac426b859609aa222c6190ad601048218f2b080a156c1f38445051a09f45408838903f0c4c0cc840b103e05625a9c43f1ee6148c35c8e6892db0fb46058b528817102c206896c9817010405290470e4a11fc3d483b90ad6302c1208619009210240a38d290bb6007c01081151f3a09440a94c0ba08e11fc02080a50e4a1ea41dc856b0482186412a86050092051c694801f022a0d840884b5387da2d4c8194bbd880a2e9e22a855920312d4e30c8041080a156c1e6901902d606440c2844508a6115405482a90e4215ac79487b1051a09e42ea859d16a613a467f4b539bf2379c5d38dc88fab10fc761890707161f5259fc55311192cde76088cb1bd11f563b9831f0faa179c30147bb8856148a1f6c3ed0bda034c3dd49d78ad6275a3ddc7bb208d1a5e02080a50e4a1ea41dc89890f921c843d88f2b208e1a5c83647bb8482068402080a50e423cac59b87bb1a5201bc7724b378082029439287a90772194c4c487c90e421ec479580eb0342112c83688cb14ce154c7cf90751de629a61208dca8fef3cac3d886968f773de473a8fd88ef7010438743ed8bda40cc3dd861d0342010405283ed0e410c862028c09181611542ac84710832143469c832114a612e43bd868b17790fb61f683cd1a8e05ac0c288211a250fb621a84550aae13ec28683ed08e11eee30e81a10f751dee2ac84530ef51eee0208991208e23d43908f2b0f621c943d483b90ca6017c07581351f1e3e7c83a8405079a0f9c0c2844508a63ee4738470b89c229a22f6c1a11c19122622889ce879b101424e83978ab627b41f341e3909e078a17dc3f707a50a8e6a7855320d90a3630c8a4e84032cf459f86ed166d076e36284ee8357068c7ec41a18356034c0d580c703561fdc1208041079a076c2448b6f1d8202a439287a9077215ac2b68573076e1c843d88f2b03ca01e41d38e0308120804227806b0a4a41d47ec8a1d14ce3e3c146859d0ce608447cf87d70342175c3f287e90cfe1da43c6822905460e5c09c82fa8403010405487270eae1c8479583a71dce392c6658cc70bda3f3424085e102623be40d184511f1e02dc0e5878714ce01a4132839704011a5e29290751fb228741088f7512962d4a244c1ab04820104052870b0e4226242b587b10f92232c7bf902f19da183c20485d50b3a14947838fcd1de9076e0d580c7091206ac3fb804101a6029438590470e521c843868f2b0f621a5c70185e103b51a5e0698ee700de3efa2f6c3f700de3e4a244c1ab0fee0f340638041014a26243e488cb0e421ca43ce870b0ae6411c07581e5074e391c0be8e3f088e3dc42f685ef0f0e11d424487d30fba1c4c81f869706261eea71fc0eb008202944c487c91196079471f844b1bfa3f347044e3f80822a7c38580a513121f240be88cb0e423ca4394879d0e1a15b42b99047074e3adc2f685ef0f0e11d424487d30fba1c4c81f869710321eec71f8c549c8f010405289890f923dfc7644dcb80de34a25b7c17d1d812d9602080a513121f24446906d088e376257ec29d1c8d2ab60c58167069e368a1e6c1ab018e1fdc12681ab046e0794193807900820f34052870b0e4a15ac39e89630032336c069829f16de392c0bc840902662c94556813106a60d841a480f916ca2dcc5aa80db05de1a441b98afd045d2dbe0d58237049a1c2c2b58019008202944c487c90e423cac2b99047119633b4225860f0bde299c5b7817908122dcc1b08aac96df))) (q (q (ReplayFast.packedGroup 6 0xb4c16b814f035a247c14c8c410332372429a8c5e8b032fdc14c82971b92247c5ff8bf902f618dc2c08bfc8c6f247c5fc80451b922ffc0bd829b052e01447a88207031215ac5fd83b90332036c189903b0f49162e02980cd04ae0a6414b83db07c618646e4891f1a262ffc5fc8bfd02f616061528aa7168a06241898bfa8a6b0c4c5864053819a014c1ed85351412300229ac05307b628241ed80cd04ae0b2416b82970c32372448f8d13192e31840a68c8d054a04dc53a4053819a095c0298c4b1802112c02f846910721cc438d891f20063182234c299053a065c0cc81a318fa378c65240779f1e02cc6f38c0680a7033416a82d700a6026c1d5807711b911162f5863f0c620a5c0f282a50aea166c5a741c5809e063c82c407780ee037e0298ba881bb0f8c07640ab846e2a0a02dc0dd0186016c29a83ab013a02ac1ed8e0107c230ac659845d0872234427d85410932052c2188c650ad6162c35585dd119a32e479285f48157380405583ab013a015c46e805d186e015c14b829d006a128408a8117026205ac6a940ab997e02ac61b8447018e3fac63384390932155427d851d02d621c42a98c728157031c5fa8bf9180a05e42238a710aa6305202dc0c301ba031c222805b01be02ac234877717e902ae14c829d185632cc27d80ab038911a63918c368587184461e40df81be30046128c611fd6328206fc0df18020f8465040df87c63df202dc0c7075a027414d829d00e200c402d846914a6037a123c6c50585037e6038ca518ce30bc06f824704a2334a234c0c7075a027414d829d00e200c402d863f0c8218dc1ed8fc50f66329406f8cd2888b030c06e80c705323b0c2228c01184a31f40b7884313121f242348ca11f8a3292234c0c71802111c1f084630aa632ba222c2991d8614d461b81c5818e16040e2877707c61c8c640816f10860aa43948721131215ac3868f290f921f8c84184690c1e1dcc2228c9a8fc7154c6614777818e301422383dd167e30522c0cd391efa06820e2ccb9181232141ee816f0b02071229ac0710a691a565298c068a6b294c66b40df980e34e461740dd983e030c6448e01186e003e27b819b0a9e112401a8f9702de003c06f80dd10861c8439389891e521f043bb87570f920b1429985350d2a073c465889306e61bb436683e1108e1f8c2584c8b85aa0b4c16482d7191538060638c0e983f031c14c829d1d8614046ea81690312062c0cb8c3718e205ac2a7803d01461c9c3ab81cd039e04dc5ff8399182929c601e8a7090e32fe460f8871108537a60c48dd4946f0f8c4464091893a02423d0c18f146d0e7617383290f420e726f3c1971bc714140b440918092051c57e40898112024446e4ddb84ba2d6a6eac50104cd37260c986c504ba0b0a6ddc2550472163419f836100311ece30c823904a2163419f80190bb61ecc14b868b0c861aec15d4d47887e3c5435f86049a8316247454d13847209442c68d13067d0b3616682d9074534e61f181a08307038418d818287433c2c29040fb81f603e41da83370be90ab615683a1061d039e25b80e6924726b41718269017d13e60c8852287fb1e3427c405587ba0682015c055049a08e4158811700560ff2071c4fb087e1274071814b0d7e248a45dc5e70649090e03288171fda400a073c0e7048512d62118555096a22ea63cc23904a2163430c833f18f2344e00c85db0d7e2b22687c4f5095d34262c985408e4701041ee872299f701941ee87c90f8e1f2c3be87b10e360ee46d380830ad6167411085d28e471c8c0e24697887e1a5a137c26f017d2d0600b8b4099f3052c5a085ec99ef0c440b44ced84aa162c63c4cc787c23faa64fc3df1fd50f3635883cc98db0bdc1134c6b8756013446e4c69807e02a2605c6c506cd2f762a98466975724540f48928973b010c0bd82a501f12d9615281ee96932d246b180431b012d2601f803d1c452b4e0bf82a515a602a259ccc6d18d60b8a59bc6111b612c966118c2105c52a0e0258e16950304a4789496d83223e1a40fc6c5087e368c26886978d8a3ff22f6c6bd150513be33b867b0c5618d480d4411a0223b020aec15902ba0034208824889cf05bc0be8e64891f017c80143cd87320cf21bfcfdf02cd0c161ae81148487124423e420989f627c20eec4350a02127478b413b87720edc2b5847f09dd03b607680d3027603b40ee820910b6090430c8041014a1c943d483b90ad61dcc1218ec10812176c7ce8ea5054a080413e8f0107322e72121c041014a1c943d483b90ad626243e4873d0e423cac394879d208e11fc34b844b20da152c64f86ab02f2232c2a98ec904860a941a081c10392123c05942439d5a3f34750420981da04ec1e68e4b008202944c487c90d2e41b446585531ca63f347224201a1262c920f5c447205904ee07681dd079a0104805885b048218640208773040205e405487290e4a26243ce87a90f920edc23f84090bb63e7409d81eb0a962cdc1048ddb1c0a0a941cc8b4904fa2e72104cf49111907ae30c877302f2327c10486ab0486232c70581eb1bb904ee42d86190ee609041008409008205e405487250f520edc23f87290f3a3f342aa8c9f0d56082409d82439bb638141529026827701040bc80a90e4a1ea41db847f193e1aac2ea859d0e7a1c843d887290f3a04ec2a98de31bfe0a9422383cb0682) (ReplayFast.packedGroup 6 0x237601c807e915b1d2c3b890388e9f0c4c75d81d70e9e40da424c0472045205631686390b3518563668615102a21220c6c18d11591cde7ec873703d523660b788210e422eda062c065018923162ab88bf88aa11c245ec49b029522b6221825d170d0bfe17f8b1a90fb0c0c5a34871870e06d22c0c58b17d616045ea484791961cdc7c745858756161474547499f1e1cdc449468383361d222c5c6c90b15067e1988ae880db067c036450781c23ef2155c6570555039e28380e6867f094419f459985ee1a0a0f3c04303cd0ace04f8fa881b30364159443b88761662418c989202906e622a8559037120462ad8a9c8fc73d8481847c59e5611123d9c49913711e860cc877b8896017c7f890828e932efc2a7816d026e1d223bcc04107ba3dc238ec131026515fe2bf8d408e1f11947f68f5c818b111c1f080c48d2b108c30143e7886a156c28084990a360fe41de86610756027c1f3869b11f9039603980e507a604bc50a463f87ba17e2255c4ab040518de2c08beb0c631604318458b8c6e2fac2c0858a8c6f1b9437686df17ad18c637c8bf08b031bfc37485808b171b9436e8bd28b031bd45f745098082290c1dd41838a12060a29ac1791eca2332282c39903a513c625b83d2894b3afc290449f8a0a027c1d68be2890f097482e4469893e40aa222c1991fb10b5e08e883112a908ae153900d04550aae17580f505550b5616e82d31e290b2616482d5179a1bb45f442d58dd61c0c5ec42c98dfe1bf43728bce85871844764429d80a23f2214dc05f172d090e0188ca282b73fcc6d3400787120e0c354400593120294003800481f701c422d83d481571d2c0ad408f818e03b2046c2970033094411c858d0031022601d8cfa80ef154c2a78f0680b705b463e40539e4e0aba026c3e1048500c602d805318a60b4c16b8077029e06b4044816f0332112c053872113123cac79488210f9202cc7ec800902b613c4055803108c603b42a587b9194227c46524031811201dc0b780a70156112c0cc87211e5602cc000805d00163f6439387570e4a1ea441087350ebe0b4c16b814f035a00c40268031011e18fc31880310096166c1ed8297011a2c545858b0903d20a72046c031011a012c02483db050203ec14e82c319560a6c63842c3997210f4669429d991e10f4648429b8aea3f6c0e2c0f503dd03ee0e6846114e500c61ed829b053a03ec1408279013204c40e6846111b2236c01840fb917e22f446e40ab80ee0664044816f0e42112c79580b300ba3f644108ad90d2a301203bc08900ee01ac05580fb02b300d41f0870e81f703ec5fd40ab80ee01ac044844b01561c8479580b3011201dc0aa87b908d105561ee80ec81f7112c29a816b014e1c847958155016501de04480fb00ee32145fd8c811a7231f402f88f50e423cac7c78c830ef2121a03bc0fb0112112c16982d70a6a05ac7b687211e560714602807700ba056452981b480ef0a6414e8076838b2b640aac19702b103ee04480fb0e4202ae0558f6d0a6902ae80a8c77015609344818c7a81f703ec0aa8c8b02b30a6414e8fa482ab0b4c16b8fcd036903ee79580890142112c14c829d1902027c29a8ec30a0205ac0c58c6502d200f446681970e521c9439380b3101a1cf43ab805d001231ac65080ed07b6328464d8cb90bc203ec0988f93191e097c22240fb81f6072a095c1d70123010c5b240898122022431b40918112112c16982d705320a746198c210b1614040b481b501223cac2c0409188be1f1c06a87b91f9a309461582c30495022616982d7029e06b416a82c9186e02240e28b390122033460440919f7620441ed83e308fe04ac6534089833202240c98a9b04a6033448f88ad150e05b45fc8c6118ba0f8c38e4089819a17840cc844b01120c4c5ff805f10721cbc398871b012205540c78c5f026e3eec82a83db1742325a0aacbff00be066416482d710fa1f1464e85bd18be053409b8a5e81230c4c0b6815518be276c3d083a7094a325a044c5e103320a64462808917fe017c41c87c50e5e32743a58091151605b42de8c5e812305ac0c7815901b6317a044c171151602b4586405380b6014c0488c3718a605bc16982d7029e06b422581990c82022412a80a70e423cac79488211fb202cc0048159062632747e68c9a81130664225816f029e0a6414b80a70e421c9c79587570166017445e88bf150e23740448049161e065460583950512073c3bbc461162d091e0c882468c83117c06a458b832e0a6414e8c1b1842068c0b48505185d160641c8fd90b0230aa29ac2d305ae0a6414e81611fbe099a048c05b00a6024416982d705320a74644809f1baa14040b58169032e06d429a8cab18a630dc22588cd15b21c8479580b300ba31ac60745358a6a32fc2c583e30b0223343908f2b0c823f345fb464188962e94059458b81da30da2c0cfcd17e914d61ee858107ba3f643978f2b131214d22c0c0ed183514d63e388cd20da154c61e409185aa0b4c16482d7053231c47618b25188a16040488c7d00ae12945d68afd18ee04c401f89910a6902462c082991d86311416982d505ae0b2459280910ef62fea2c0c2991d860f6c4688c7d07c614d60488bfa80a7016c12b80cd00a6162c2c082c905ae0a6429a80eb026e053431b8fbb1b9231241898a768c6f37a464445358a6a247c6f48c588a6b)) (q (ReplayFast.packedGroup 6 0x4843c9410589aa00741a1835116ae0dfc5bc86470616049c41e409589aa0dfc00e8351068602540828b2716f22d5c2cc86470de22b54185410586020074193834306a20254045864f020a2a0c264820b01d20424378814f0b320bdc41688270ed21b6c3f58227061607945ac8f8901d62afa0a7cb2303b62c22084c1051506082c327837f011600741a88343064e0c045968b5f16fe0a44348867508e62c6418b87950f2e1d9c3cf87bd107e157435b85eb02123e240a681e500f208a2084c66901d60ac424683b30b3503a61c4853b01d20d1c10c818302990416327837f003a0d441a18327020a2d7c5c986df06fa2112082c6f1042a20f441b8829036621042cc8b3116461a3c0a783171611025626a837f003a0d441a18355165e2e445bd8b6105ee192404a8b950dca0ccc83e4095803a0d5426a835116f60dfc5c8864905ee24dc49a83010cf22a0c264820b1702384c3428079104a053426f87fd0212041410e8b73012a2e244898b42878b022c0a38acc8667210419943859572166455d433386fa1a4c366414f97e61b3c0a78527043108563278332812b0e1404a821486ff00741a9835509b6138428f40938096024a199c30b1e3e1a3c5b142858c9e1a4417b86dd15ad08c61ef81a083e3209c34241df905a209c3f786db0af6189c24241db8d220c5c824830a81b3112c387408b8116036426f84e10482422a074c0c710e1036614b8301003a022c1aa835309aa137c0a68105056220ec27084c9113a15541a180d9056a133c0ed839f0bae13bc4e18a25043a169c2138a8a81b30e7c1428f190ba1022e00e835306aa0c0428f810b029a00741a983550a3e2bcc1a8804b0116024e11881de811700741a983550a3e2bcc025810b06a2124426d84d9012610b4213850109fe03a404580d8812700741a983550a3e042c26c84db09222a0c57983510686148420d86a903e2059c04989e083e3012c00e835101d207c406cc4e501b107c620b841d0117012c04581f083b700741a8835306aa338c0ed843f09aa148218bc37b062d0c2e19986b4824f20a409342ff882a10642a2421b8ace0fcc2d54219870e06c204ac3850432289200ec01d163a025436841f38de62c0a05cc6f1152d00761bf82ff003a19fc0f2809501722d4411c821b04e20c2c52f81f307890dfe11c837f04fa258a1bfc78906023f5400e81e5012a02e45a883c48437220c44d837f0c92086c3a3820f11550f1654c8aaf078a2a921bfc88b11060f1444d401d85fe025405c801d16a20c042718ae706fe194c57f8fd515710dfe04a80b9003a138c26f8af7099a2bbc1bf8a83160e14ac5a88ae701d6423c1c3909915290dfe16c908e85ff0c0417f814c861722644588881078a222217fc4090039025600e8095060229da05cc2890171077e0ef820281730c0417f86d30e7619a405c84250c6616340b58b510d8e147a16ac417084e147205cc29706020bfc369873b0b0619a44d482bb061629d476181050b26079400e858d0b8a15ac13e82d502d60f6c5a88271012a137c266840507e6147c28e847d01aa0dc435584170c8607d434c80b90a861e8c208837f0eee11943e488670bed0dfe273837e8eef184477181a11b61104676484111d8e18445c58be117320f1459e42ff82d600745a8823905fe413a369c01d0da6138c2e946d3803a086c2028301003a02540a684df04fa05ac5a889ed0a3e0c2c58d80d512c61e0c05f46d1803a2d44827442589be007216ac01d09be10b420e8b5102d6147200ecb5105aa109400e841d085a2ad414182890a3a3c84270908f05b2259c4ce4615841a1d1a1e2c20d18da0bdc32483c48bb319dc272c67b0bad0b5614482d4899f106c3dd42d585aa197c3348bb8872f1b745c5437192c23b02185c27d123d0b561808f6b04722d444548a8f072e0b5415d88d114ea3b0c13e8271123e0354460851f13da176426784e50f06423c36380bf06e20e2434689630b5e18545398a8d15b60c2c570461596e206ec58745d996a222a47908301057604147b582970bb617642c189a90a3a105c538821d00e22672272c9ed0a3e08e41cb84e5212a1e0c84786c7017e0dc41c4868d12c616bc30a86d103762e1436982c39d8e0b0c76046d382fa05c46758d7107be35ca368c6d11d8e3b0476490110c222c82368c9610eee2c4a30ac0b114e62af430a830b150a2a4c5448a91041a1b4230acae315ca40243758614861702c442586d30615212e5768ac116762bac368c6eb0da11b4e3f3884b0da5230627084c90bb6176484a908f0b062302547c301028e0aea16ac301057604144548f6b16a20a5c128843f151e213c28e908f099211f416a4a8f8b0e423c16e89a9151e365254eca99154a2ae41068680952f2c1437e8af8951f13245a94a8b88fa1aa43214a838cf20e24512421b870a19ec10d8a24835b05840d64a77820e05321bfc1711af105861bf8160843b085c10e8a5e94eb0e0c847468198da191c6b0868094e729cc53a8aeb0a622bea53ac52f0a5a2bc2539ca91151e14ac54b4a7183ea1cea52fc109178d290e28687168913068c2444a099e5a3e3a4fac04113ea3e3a276c13109d927c622587a50f523cac3d887cb1fb241d42968462937307dc17f49918d421b524aac5750a1114662aa84fb097210f44f8851900e63e1247ec41b200d) (ReplayFast.packedGroup 6 0x1b6c2c48eff075a006c0668ee90e72417476480d1078a162477f85e10db60eb40668ee90e72351401d802f0036247411a8ea70472080c474856b0b8a16c440589331256083c3404739849e094c75382351d91162630c80d1078a095c6678cd10852105c1d88029083e136630385890c110ce6213802d112a0ce426c89b68e1f3ec44cd46db87560f140688ed6878b0eac00d83ad0db6033412b80c3078a3b4469a8df707c2247c71e8fbb14fe39ba1e2c6db0186095c066845f075a3ba41e28dff1a0200ec032870f0f5e1c7c801891f1b850f1606683ad08be3ba422583c51a7a00ec38787a50f5e1ea4795871f0f9620e47ae81bf21050f1636d80cd04ae0f14387803b008a247c68643c5875a117c774806b108e109c20f87a50f5e1ea41e28f2b0e3e1f2c6a58fd903d606fc6f5470f8db6033412b83ad08be3ba421484170e720ee236dc41707560eb406186db053a03343878ed11a6a37dc1f08189031e39bc7dd8e3c8e1f105c36d80cd049e0a74061802f00360eb40c4818f0e1e37fc6808dc300ca04dc50089b48e1f0eb422f8ee9005e006c3878d3d1a2e343422280450e5e1df450083b88e1f0eb422f8ee9005e006c500803b01160ee409b87a51c3e1f1472246db8036139c76483ab075a3bd47718eb31e120f7411a46d392360ca448a45898b12260a368c3ad1de91396214841704aa1392367c3ad1b42109c20f89f1078a36aa366c3ab1dc51b061d883ab075e32bc65885ec85f701bc17d46bb82fe31a235bc439093242121a6c02d02c60d340b446b5805a3f3a23ec51b021a14821e9c013002e12dc23e842107a5142e28585151f9d1a4e08a83051f391a3e50488cc8c671a644cc461786560cd45cd45f792a21bd44a6448b8c921a1209fc473027e1d1424545a79ece1e022ccc27d16e9163e1af89b88b0713ec29045698cea0b1c3f384b28acf01f42a3455d81ee03cc42945499106223c0f488a68a8b15240bc85448a8f19540f4822a8a8b05b46b8450386ea08341778f9883bb06140ee44f78a0613da28cc46b0a3103a636280e889ff13fc34d85228703154c25140e9925a0e04074453d807e128e2258cf0871b0e3419241b388fe06ca248ced91dee12442f643ef8cfa19ec1e843d58c2e114c1f79016877b163c2a04021887213f427f858f077a128c210842b135216942b4802107a9147e16782cb036912b607b84ac863b0c9c18e8aaa8a07140c5b586dd16d1140e37486e3172113de5ca8b6d0dea2e4a277c6c501d10c16182811089cf094c82e44e5891a182226ccfcf1e9d133e2708098894b13744cb4497a0be268a246c6bb0d822142216c3e300763f72212c665057510762aa851919aa294a20dc25716b5106623f8bb28823061428089070a0e06d21fbc06f07ee02621abc357074502ae53d81a509ee036c055872e878b0f743d287a90a1a1f2c2a581ea870b11542818430870310ac7b9849686ff100c4d8437d8c9211cc3f642a78ca20cdc15341198606197c08c8f9c86f711cc07a848a86a7197c56443518cbe0c0c15e4107820e0d4c32f8fb2827f047c09f4347823e11cc07a84b10e8604fa199c99110ae182218bc25d03261b1425241b38ad606ca185c3df01d90ac61ef84e8850b0a1407f429b84ae293a142c0cb050a055c229829b01a230da14dc0ed07be32fa142c21d181d08d60eb85750bc23cfc4248f3d0f5a0cc42a3421d8062034c66442159e5a0a6a0f9c16b123105862c5863717b5055e0858bc2825f16b42e080fa8217187407f4109841e08aa07fc0311991036629e8393025e0d1c31d84bc81731dc40eb89db0022055c81b409587c60362045c05f136900760458095003a0d4c1aa83010a3e042c0a6408b819a007404a835306aa022c28f847f02c1022e0f980d3018e0a2400e839f01720424158808b078a02542b5835106a60d0c1aa81311b6208546b2816d0a3e1ee46ba847f01fe364a10ac5530c222e120b0c01d0116042415881f302c216346b4416183e6031c00e839f017204241e28095011615ac1a88353068604c414b816d0f7205846ca8697184505866cb8d7901ff01141dd81611ea603fa0f9c01d021202e4158808b012a15ac1a983550a3e126423f81b303b705e471d41b380821e9a05cc01d02120f1404a837f0171060e20b8520817309c40f2835306aa0a240d9818315ee02e457a418383062c1437b8b0083670d441a98355153a2aea0c1c6fd03e504260458301028e3e2204ac095046a025400e808b03f20e7c56684df030619a451286350211060e00e835506a60d4426a808b012a170c074414f82de05e462d410991a2166a082c6190b3503a6267892c812b0dfc00e835106a60d0c1aa8301012a2ae455d8aa9153219bc17b8271154a0a2455b8385104a2104148838106f2083455e8785099203a45588121150d025600e835106aa025408282891719041604a837f003a0d4408282891715041604a801d06a20d0c082828916b904160828095003a0d44084828916550426348864f003a0c9c08483170f2a20a4093c2f70d09042600e8351064e049c1428108824f00741a8830101d20a2458b410985122e3a082c4d506fe00741a88343164e2de45ab82f70d2204245be86dd0209042626a801d06860d445ab829106fe2de4337832706022a0c26480e904162ddc588837b062e))))) (q (q (q (ReplayFast.packedGroup 6 0x21643c1809900fa34b2117c1511cc108a611782c104511e0e4db80c9037226bc2d786f713561dde4d18767878e131c4cf4743932e1d0c2e281b88e8b1d0c0dc85c513991d0e2e085bf043d092e12589d48e771cec52e86ef14451cee37d86e3144d1a063408a550e02288a368c32901ea38aa367ca590dc62952136c67704d9125e06489b713661b74379849713751b3616e8e188d83247c15d46818dea1bec50f463f8cf21a6442842a785ce0a9a2fbc0f51c4516c62fb894089f313e448641ff8b8e07fa26cc4d91481143601f838089f323c437a890889b328fc37a89aa843f265c4e886f513a9038e21486191342038a0cac30514a2292437489ae81c70eac65683ab01c6090c30c8429082e0ec4014841f032a087c6c9825709b1087e0ca80e30192087c12b83ab1b31087e1d582430852105c30c86090c0e0eac1d68d991d9e0334699821f07c2171448e426d8852105c27c41958756038c20f841704860ec421480291c32065210fc429082e0ebc303850d0d3222820cac0a10756038c12186190852105c51d80c90c12180c31f86810b62171c2d7826d084e105c34584d30a46087c0ca426d884e105c29081950d16087e0178023083e035413680bf043e26b22fcc427082e17e2340c0c9084e105c00d8023048209f40dc85c5013217e626d85f88c7f03242d88427082e006c016849d0d2617e6270851a800f10a42138309000e0e8a2d8c27d037306e45268a490dea26ba2c4c9650dde25ea286c93b125e1b9449944f9876200a420f8e18860b0c1437686ff14b10f161e286ed0df229721e2ca510dc62932182c9bb0dca26ca125c07d10e906e60dc89b70de226ca0dcc6ff0df229520aac6ff143d038e30c84a6819310a420b83b1075600a420f80c902aa038c6578cb11dc2186426c40e382aa3c2430c84290192105c303856b0c121624368828501c60f741548ce7091a06e2071c0c90da2092c07183df1239038e12584170b121b440718d450196340403589f5118a352a125c589008210a406484170c0e15ac1ed8f3082ab0eac771858901c6107c1d681a1089a3ba2071c3ad1dea034c06383c5060a092c6b68f011abe0eac6cd83dd00d6211c6d58c3f02aa3b240188029083e00b439f8f8701c635f40b58daf069b11140cc88ad0e5d0576189815c84970f141828f011abe0eac6cd83dd00d6211c6d586cf088e03242148427082e00bc20f8045077215ac2aa81530a1a362c3e38bdf0496291c6d7430582aa3b247808447084e0eac20f802d02fa0c140638df700d60d3471e803d0d1e3de452d8edd1cde065c0b485551046242a1a6c0c707561cfc1828e6f004637dc27c8f7882ab3c041d583c5069a366c1ee8c3f0062105c1d883af005a25b42f68d6d02aa1cbc3e481eb0a963ff46be80c7088a357a0aac3ab078a366c0228c3f0062105c1d8802d0e961df41db847f19f205546d58bbf1af90d36016896d069913e601f8fbf1d3111b60638df6869b0eac1828e3d007a11b406483ab018e37dc7bc8e6f0316221a182cf0103830f7404741b982fa3b22064c3c51b6207042138417005a03240dc847f155906e606481c1084e105c016818b02ce0d3c290855b0699055620b83b1075e17b46d140c98da2055436681b90b6213e482380c908fe0c1468b45b183721b440aa86cd1cf21c8c0638d16860b06e436886cd1eb61c9438d80410382006c0168c9f038e387c098830489f30f7c0648d16869b1b343688f5b0e4a1ea431f8f00837306e4366847f0da23d6c39287a90c7e05541a680c91e010d3636686d11eb61c943d4847f0bf20f7c6a841b982de05541a685b103710d3621384171e2e0704213841706c627e20dcc1b90d9a3d6c3908f290382105c1d8802d19a2333c7268bbf19f23bea0dcc6cd00823d6c392871b0da2006c01681c1060a04c40e38427082e0ec41d7834d183230540dc434d803600b40e08147060906e62f684f882ab0eb477a86cd01da0f6c1ef81550372034c68041b98d9a3d6c3908f2b0082070420b806b13ea3de47ec8197069a06e473f41558d9a070412a80ed07b605541268f5b0e4a1ea4394875f0e4201041d28023075a3bfc7538ee91c0a075c2ba8fdb04823d5c035870503de03bc72644a7883e2f0a1a6c427069911c645583c7113d11b61d583c51b3632c4657841702de05e42368e6f1c7a214436084a71b4511b61d583c51b3610a420b841f02d605bc3cc8e6e83831a04069868101960eac0e08ee307b603b42c441c18d02032c2c481c10c1e1b447648417083e11c4236873b01d911b620f84170c1e11c41d5846c8e770f7c2ac8d011a9601ac4fa446d9a6a37dc23680650e423cac2ac8f8f1db91ce64c486d688db1b5c7ad8d3483831b443408ec9078a032c39c827d04f209b406989af120a252439d87431abe33d4227803b07be27342368a1b038207244e747438da23d6c3908f2b0616305c6098d01089e299c281473b878a0eac6cd8df71a6a1b5c3908f2b1fb22f140e08edd0ab2286a39cc61d0d01084e10985aa8d030eb477a8f010d021b341e281551b611b6e33282048d033c042c48ec902fa16c61d580c705023b8c05387250f520eb40208ee9077206842b580310d021c8c60c85b08d0310a41d88029083e0eb46628e2f1de516c621483b10052107c7178d4e8b1336c41e2c3c501a2) (q (ReplayFast.packedGroup 6 0x9ec493456f8ade289c3748a1e8adf1c043778a58851f23fc38089088453049c36880e3019208a428a828f074a18cc2b785cb11fe1bbc488456f81c60e9431986d10a2a049c06483ab083e158c5e187ea8ac729443778a1a874b19dc1d883ab075e107c121c5ed02af055c121428f845219643688515058215ac09380e301920eac147863d191a1b1c1b18baa851f196433b83b107560ebc2f688510c661a7c2c481e91d0e0ca44c286ef132508a616081270da2038c06483ab045225dc1738655051e24340f48e95074a16cc520820f0abe15ec3fd84858eda089a1d2c3ab075a24340f48e8f149a1c0c3088a23126e3a4406585110bee155c6eb81311d2601ac5c1428f8caa049c17386d101920ec41d7828f0a2227cc2e583c5098e282c23984850fba1c4c34485f90ed621d44c7832904ed0a3e0648853144508a616081270da20324147856f0192038c1d58edf0d620b0409386d104520a0448a42298c9a0eac1d283ad03d23a3c74382a70322062c0c9877f1c46396c5a48d810fde1da406d80a90af608a4390856320dd15be32686fb0df225bc50d84c703d2144450282a713d611cc431428f8582193409380c90df61be4368828f12de286c2638511140a27ac23984850fba1c4c81084e110dd0a3e160864d024e032437d86d101c60eac76f86ad0b9623b447f828f0a22131c47b88fb0cea11cc24287d30fba2064389856f054d0b0609386d1094e038c06483ab003600b41d685910582175c1bd8a3512d2240437c86fb145e284c2db851109ba131c51584e113c6271c4ff8869022a1a4a2ebc1b909f2170c51a86f5146516461d883ab0a2a16447c885bb94261c04519459187620ebc33b837b14261c0c3778a2f108228e2160c1270da203241608a3512d21be437a86fb0ca228bc5198a130a22131c4f189ff08e6121414087dd17561c4c15342c1894e038c064837b03720b042bec28112650b0606480e3024e0dec37a8867126d049e25380e30192109c20b83b10756049c160859b06f6198433486670e8626cc4db81b912ae146c36e85c30b5a30344dd88f11356209410785d70ffa168a160c4a7134e129c160828112350b0609386d1094e038c06483ab075a26bc16089b7037217bc7668e950afa23c40f48957108a246a2bec4a70b760322160c51513461bac37e89bb136618cc1b1891a824f1b44017801b0582049c2c8857d06c20d8c10345918da20b040938327094e269c1df89570caa192c44089b2877f0d7448d4127894e0b044d381e50da2038c06483ab077e26dc326857d1dbe1ac448d859113661bcc4d185111336192c0fb88f103be049a325c9a703ca00bc00d8957040a192c2db877f13561fbc2e7c55f0af516461df857d0582109c20b802f0036164428d865d10fa21fa2c8c3ab075a032425383bf136e038c2be8edf0d623ad42d985c913561d9c4cb457d894e0b044d389b70c9a079436880c9135e06e437b85ef1346131c288899f133611cc2be87110ff10efe16086d1094e038c06485150a2e268c4cd83bf135e1bac37e89bb0c6626ca1dfc4a7134e194c0f280e301920efc4d986e71376077c34c8c0d0d8e19944ab43bf934e194c0f2802f0036172c2d9820513560d4c2af80eb0af61f641df42c18da2129c07180c90b9e0b0428a86610d8e268c34c89bb0dd61b9c4d785bf13650b0625380c90756006c01183ad0b2206e42e385f9058223c22c8c4a7136e038c06483b107560ebc1d68edf0d621abc75a8c990b221d0c2e185bf0b5a23c44d989ab0dba1bcc17b820f078e26ec4d1899f0ed60364264888312f9173e12684a7123516ee2e585bb0b9e26bc4d589970dee1dda2ebc3db094e038c1d583af075a16741e385d7133e205443d488391920b5c42c4881805e006c2df85cb095521fe2e5820490e30f1c26389fe90cf0324253884b850206e2422c35d1f391a4e07a83c71c6917de43a83ab003600b44f986930bed0dee1d883ab10890aae06483b10756006c1d78023055607ec2e3865b12ee24342df85c5078a29343b58703131e288c19484e1049602641268d2485570794017801b146a212c4bb82050caa219c51184d313e6138443a82ab0f021f6c263837b1415219e06488538e06172c526484b86ba07dc1a98a31121a03ac086887505de27cc329884b0392288a425c87509ba131c125813f1415211632d859a907f0ec41d5859b0b8e31d2368c4a7112a032421383b107560ebc011841f005a20fc36888b30e021ba437f88a3117222bc33c901f1e5e1a6408580bf02c621fc2f6885112ea1994448888f065239840cc8de48da3129c44a883f01c603241d883af0cee1b4445187030dde22bc45c8841821617b431946d1894e225441f86590cee0ec41d5801b075e00b428784e10222226c426855b048617b442883530d3e223c3688890907f032421384170a4222d429186f509a622ca41eca4914a21b74526483b8dce29220c1c427030520de63085ec894f129c144827d125d1b6e017801b0cc21b6a416c9270dfa24ca414c23918e9129e07180c907561fac14484a690173d5420288c48fd73b7c3088ed48f8b134c29147bd882e006c13e80ae8f7724cc378892e836315540d847a787620ebc2f6479f8a761b623ccc01b005a043c26a81168f2f2eac4744793a0be02fa3c4c3b1075a2832160c7430b8a) (ReplayFast.packedGroup 6 0x38ac70a81771ac508be08b81f702ae03cc33b80bb02d6129c0648427082e0ec41d583af0a3a268c4b284db04560cd4432810b01e209620b9c16b005a109c0b183ab14c605cc117895301e2215208bc1f701e602ec0b5801b005a045a0fbc1f701e6197c14b8677017605ac21384170762006c1d7802d0bda0d4c43e811103f7138428e41179652045a0abc1f701e60eac20f865902ae18fa0fbc0bb02d603cc0efc427082e1f14290415182a229343818a2282a31be437d8a1a824f15bc4a340f38176129c09380c901e626dc4d986f3134605440dbc497119105460b5813f884e105c29181b709aa2162093c0c9094e03cc0dc80bb02d6105c00d8151017605ac06480f30d0203dc08489d3024e03cc05d816b094e0da40ef4127817605ac06480f30d0203dc08484a7024e04fc0ef884b06d5077e05d816b019203cc34080f70212417c1d581df0dea263411788de83bf0eac4c7822f11c104fe1d883af12ea0ad43b54109884e00b40b3879f02c503de36786f50dd22972079c0bb02d6129c07180c9084e0eac01680f301ee0a5c332822902ce18fc1828109027e1ba4528854502d6105c00d8151850202ba09fc2970cca18fc05d816b094e032420b801b13761b9c4d1813f015e163c1af88f1057e0bdc28781e503f6266c4d3848b0c92077a09fc02d017605ac21380e30452059c093c3ab0a89042607182290176129c06482970cca18fc016816b084e059c00d810913761b9c4d1850f0222049c1af891a824f0c040b5841700363dac7e483ab024e05f40b88d70824f0eac09f8e6082130a5c332863f005a05ac2138167082e0eac00d86e90ade264c287832b02220c040fb82970cca18fc1af893a81ef02ec0b5801b005a3da4253812712ae032425380bb00b605ac1d5815113761b9c4d1850f133603dc0848e2b065e0ce44be405b82d6109c1d5826700b631820a8c6990cf205ac213841707620eac1d7802d0bda2144331899b0a3a03dc7978e2b02c60cbc4ba897c824f03241d887010dd21bfc093850f0ade286c33c8699021616e2093c0bb02d603242138417075614740a88127073238aa093c16b084e0eac01681271e5e058c4ba8173045e254c07b8980845f0cac1174173918603dc4674151884e105c0b5851d07620eac1d7802d0d86042409386791e5e1dac2f68163021631f446d81511315049e4fb80f712f504261d883ab075e318c41b40f3817605ac25380c907620eac00d83af005a26cc084850f13de03cc4b98117066a03dc6318c6104b103ce06480bb094e26cc084850f13de05ac071842707620eac1d7802d052e08a40b3898d0656049c0b9887301e6318c12cc5ed1c5505ce332829702d6105c1d883ab075e0c047d982bd0bda096463f8c6302e6309a093c16b003600b409381108453199434f834b0d8d049e180866502d6109c20b83ab005a059c4c6832b024e07de7b58e61053a04fe0b78d8c824f0d7c499410982d6109c20b856f143e19e434c858902162144331851c8177129c06486d1024e08a405d8109027e14542b786790d3207dc50f85890216214411c86da83ef032425386d1024e08a405d8109027e14542b786990cf2145c0f283b1075e0bcc38086ff1436277c08586490bda1c542dd81df0d0904fe0f286810a2204fc4258c74827f06e42e185b709b204fc3fd87c30e26209c0fb8973054e29520fbc6f5181a25da09fc13f0dea27cc51a855f0c9215ea09fca3314aa19342e741098212038c06480bb0da2049c160822903ee04fa084c0e3019202ec25386d1024e0b04114810903f604fe49b86f5126504260dc802f00360a0410140bb805e08a4084801b01760a0430640bb8176049c36880e3019204fc28a86330457158c38186ed144d04fe084822903ca049c36884a7019200bc00d813f03fe081415585af0df217e451e896f10de24143a2820f05ce0cdc328807d045504fe0648127021202ec11486d1084e105c32f8353146221f4075847d098e137414781fb05561be4517886f13d6241450289cd0c9a0bc403e813e851f24dc37c892e821308e411440bb851e049c06486d1074a08a405d81ff05561be419381e5094e00bc00d84ab0b5e17e4440874510de25bc4828a3d00fa0bc43288108851f08a436888810b8e049c06486d1074a08a405d81ff05561bec37c81e512de286c5178655054e1444263878113d628143ed8f7683ff00bc00d81ff040d02ee1d286d1032619dc11484a70852109c20b8023083e0a5c32f83490bf221444408bc302661aa411c901d051e03540a58555017613047f3428f8472284480e42298da208a41478f9d03220d42147c229024e1b4425380e301920a3c37a82c106bb212c49b42c1819214541b0835c851f08a409386d101c60324160828f0a2a0d763328f8b0add0b061ae8932851f0324253827b8afa06e2114c4a7019208a414781b90afa08a4160856b051e1b4406481270d02144433684a703720ec41d786f50dd225dc52e876b131e0ca413d886706cd09ee1d58e8703d2243413d8936851f08a409386d10192145414781558b12055450d45898e061c04524428f8192049c11486d10a2a15bc33c82c107620ebc08585ed0b121c044b9859103d20a3c13d89328b230eac1cc8e868b13042c064856f0cf21a644288645203e259450f89450b1223fc0f486148b13))) (q (q (ReplayFast.packedGroup 6 0x36406489b30de6268c07989570ca2038c4dd85270a6e14ec4cf88c9024204744be833101ee2164086821f036e1f5c09f41b781b226cc17687e1121e09dc09fc4d11335043606c89b305da04744be810d0fce20bc606410d81b226cc090866f01c626ec08682d6823b03640718fc1137503de06c80e3137603244d986f3134614dc4cf853b1192048429380f312ae0bb426a8885133503ce06c80f3036e036407989b30c8e032437989a301ee04fc44a40f781b226cc06480e3137614444cd80f7043e13144cf811d0c5a07dc464812109be216417c88850a4e1b5208ec9b3043e13144cf866f03720a5c33c83b1075e21443b5868d12fa0a443a185cd0b6a269c27c84d90abe0bdc1be81f081ef0364288899b01b2038c4dd805b07620ebc1da89a70cd21dac4be80f710b20efc45440f7819206e42e184f9023a03644d982f70cde0b5c0db40f381b2016c06481df01e626bc37b89a309a6131c27084dd1336267c42c8997076a11cc08f89a70b8e16bc3c188f1135612c410787e51006168a079c05b0b7e172407980f7134d077e06c80c903be268c37b89af0b92265c06c805b084e105c2df89a7076a266c269852081ef03dc4cd42738b7e269c02d84db13360ed4271899683bf134c0ef424b924e1bdc49741c994a21bdc51340e381c60364064822f0dba26cc36481c9051220f2117c0d9136e08b613e893683931b9436f8a5481c71b2406480e3039208b4269822f0416092c4bb805b098e13742708a0b13aa21d41da82eb146a171c2d7890d04862902105c4d3052e082a125c0c90dbe072411684d3045e016c4b784c709ba138450289cd10de045c17585c70b5e241451e824380fa0f1c1a3422f93e61b7c4f5422d845a1b7c3708a1a845b29343758a22839317242df81c9146a1b2402d84270036008c20f83ad13aa0ed44f9822f0b66172c26d84c11446290448680990496282c29f852b078e34da0e4c5bf0216038c36480c90dc2072450984d3041613842df896909ba271c26989e30036008c01683ad10d2045407a85b30b9628ac04c890100fa21c468341c98b92032437086c90ce2109c00d8023083e0eb40e4822d045e277c26d84c110ca172c4fd853f0b6623fc04c811f142e01f417a83c7041e206c6018d37100e1b2c3c6422f8216038c36484d304161384269895f045e07a4121422f89a6131c4ee85bf045e090e2e588f6845f217c017801b00460eb4110807d040a026468c83c70b66279a116c9c509a626fa0e4c0c90dc2042c07186c900b611fc1da89c50b66172c4e488f30416256c0f482e9041e016c1da84850391082e33b8429084e006c01684e10cbe214435483830686321c08883528393201c5a582731285038e36480d900b603244db80e30dbe134c4d7899b038716fc26e89a701ef0ed44cb40d980b603241ca80d90d921b8c07180f7078a137426985bf13aa05464f983b51469043606483b1075a082c2d584d904220f1c2d884b30a4e284206cc0c9072a043406c835c823b083c10684d90f1216c2086c0d914ba03241d883af021a171c32d85af0b7e24343b58a4102a20bbc107898f0ce6131c270829106e6282c43a811f0f0a1d8c11684dd0495043606c805b019228d4086811d02a1043606c8a3500b60434511811d89ba27541da84d313e5043606c8a3500b617244ea83b513e6136c0e4887481e7197408640d981920ec41d686fb01e608bc06c811d11461cec0a88f1114ae16fc50b862d0d46284c2e5898511fe0cb4177820f0b9227140e184db10ca01f42a38965021b0c0c08682bb11020af208ec0d9045e016c269811d051e13743c48259098e0e4452b905f13861a34351852709c2172c153824306ee0ad447b89e710be27741558980856b0ed44808a2b10d227fc4c382ab85de083c08f83c7052215a2153c8f3137e271c42e89c112fe2724177820f0c9e047c33a847305220dcc84b428f823a032437c805b022e0a3a08ec0c90df20e541d883af0b8e196c2d784e10b7e0f144f5890510de28f4263876b05de19cc1078a05131611cc08f829106e60b1c3f384b1078e1d1206cc22f0192016c08e80d909a6417c1e284dd0b7e09664ec8a39076a27da06cc0c90df60eb439d8151128a03644fd85cb0192054447f82ef041a16cc2df85c9142e284c4e281c3078e136c2d08865100e1db458f411d845e032437d825902a2251446a85cb11fe03240a8873b07620ebc2d985c9142e271433981c309b61974432876b023a01f44c282910a05096612c822f01921be446d84e1037a21ba147c4dd1399096611784dd04b209ee140891c84b3016c14085bf09a624a41da89208487235c1da88ce845f032437a80c9072a09ea0fbc3931e35077e21384170a45070e02d80c902a2277c2df8157876a284a08bca2f076a27aa079c16b03be032437a816b01921a0421384170a4613540e18872817715744af80f110bd016e05d816b01e6016c0ef40e38e7626ec4db86e11345016e08b815701e619dc05d816b094e0324213841707620eac00d83af005a1964071822f00b621442f6869f02ce0964057828102e708ac4dd86eb135d038e079867707620eac1d7841f0486143c07984e10cb2045c0fb80bb02d6129c0718427075600b4363869f02ce096414781730186272a147ce2b02e2385212cc25902f236340ba8d7084b3) (ReplayFast.packedGroup 6 0x5ca071c02b02da07240fb810703f6038a083c02b09b6001c33b824b07620ebc14281070c86077c32c815083f700ac11980d883ef19dc1d883af04fa0a1406c86590c85072601584db000e05b4125863d0c5a038c31f80d902a2041c13e81de81c700ac27084db019205b40718ad1036e16fc0ef827d02e506de064824b04b203d437586ef04e6045a0b6c2850056072432c867707620ebc32186bd005607ec0db83b1075a05b41848289050609f41d181df05b235da0b6c02d084e072401586770cb20ec41d786430d3e059c31f81fb019206dc125801b004605b40b981f709c2134c08780bb04560dec11685c7013108b620b83ad053a0dc41ee83e31a0d08ae125870f022e1bb412c416d839207ec0168427005619dc32c83b1075e190c34f8167036e092c2e585bf02da0a0418e416d805e006c102802d075a3b041ee83e31d12349c7318f870a9205b471641fb850a00ac13681c883ef22bc44a86ed1171072601586770392038c06c838906120a1414484e5074507260db802b04960ec41d7800701c603641c48309074609f40ef836d02a219743b541b7800e08bc01582970cee0ec400d83af005a07242f68353036e04420e4c02b084e105c26d81fa830f182c2df8608821b061c6ed402b83920324015819505060724015828503ee03240ca80e3075a3c8411582cd021908ae33083b1075600bc00d835906aa1234681402b8392038c1158515005a07dc2fd8661042e16b42e1861d00561c5434f8ffb0192092c20b83ad05120a0414e8829045208b47a08370845b006c01180991eae3eca114c8b911661ba444a402b81c61454287810b04960ec41d7802d0bda2a6c140802b105208a47fd822d029e30ea116c67d075a11c4660422b8392084e0648289024d07de0e481f7045608b20fbc28903ed07fe1098a5903fe2942116c127019108ae115850f048507c61168a2703e22392116c22d11aa14ac469422d8a5e14c44fd422b819208b40e482590456092c374827385121c3a121c1c901c507de2ed81f70ba108b6115824b039209641398116839308b40e482430bb60a0c06c424384ee143c0648243045a072412581170dfe08aa13bc243072a07240aa80c8848719e434c821b045a07241258277048625a41da895f0a1e0a3c064421b87620ebc10d428f92de1bf44b24277845a08ac142820884871a6411681c904960a1410481170e1e0e2406486fd01ea1a7414f84eb211e0c9c1ac82830f2e21b2116c24301b2087e003822c83930a24085824b04ee036431f820904f608ac38781c9050224820e4c24b05220bcc32283b5043e1a14413890f03920a3a148c665054e0ed4148895e854f087c148c335051f145444d83b5114d09de085827704f6036213bc28f0496042c4d383b504ee266a147c10b04960324340863f041219842dd83b513be1c044f7427b8cc218fa13bc20901b109ce37280c8849709ec4e6824b04ee274406486ff04e509de13b89d9000e08cc4ea4277849609ec4e680c90dda09ce14189968497092c00389d48497092c4e8827b139a032411989d90dda265c13e891c84671964119424b84f619fc2ed827b139a032400386e513aa2764121c66104670a1431f422b93de27441da8a32843f1984332896884370a5c3328642842f0ec41d585fb0b3505560aa89a313661bf44d7417382e608ac4d1421384261bac3728a1e842720ec50d420b8852105c1d88029083e1b32104c6630c7d07fe37286fd144d07de1d883ad0425036606c8007136d038e00380e314b907c62968a0e823b13f408e408d80862b4a02cc08d00b105ce2a5817283bf196c41f41c78076071a0e4c6570959070e1d7838483730bac13b41b78cd621f207bc39501ed03ce37680f2830701041dc4157842e086a09fc555041101d603a8232800f1aac003412189fa0fc208ec63b0969016602c843a821b3c844ce40f78b1618da079c60f0c6103c601b840e815b00e4498400781e2001c07980c904fa1eea003c0f1051203dc26980f1061219dc071805b015a001c1d182d30712214432d84dd04b102b607b84dd01ee134c07880e300b602b4105859904b227dc4bd85c70b5e131c2708911148a283c43c82e9048502b607b84d301e219dc02d8389050a139408e87bd015a321c0ff837b021904760788417101603c407b8283023a03c407b8023083e09c43c980d4823b006c01184ce821b248449483b5123903de07883090192038c07981c90712060c1ab824a81eb055c4ef40f3851203c607180d900b603241d883af137603cc4ab80f101ea268c37b89af0b7e16cc13989a71356216417580f7076a266c32e876b0b9625f44788331041e159a07bc0d901e203d42138417132e135c28d40f581e203640798957094a036407a84c7133e134c4cd805b076a269c2e3878311e21384174885900fa0d1a07ac4d31336070c02d40f181b2038c4dd83af075a03dc078899f097a0b6c4e140f181b2125c07880d91366032407189bb01e6255c32881b905da1bcc4d180f70db225f419880f5043e016c46484d513360ed44d385ad09b20f1c3fa87df0d0903c606480d901c626ec07989570ca226cc17686f3134603dc36c897d066203d410f805b10b23d1c4cd8957075a156c288849d112a0da40788e2d07ba3b0207ac4c5133e137c2688859133603d42d3827681ef)) (q (ReplayFast.packedGroup 6 0x47478e41f78a4e07dc51680c31be907de1f08447025a118c2a980c31c2107c62a98ee2805300a47da81f11a4203046f041f58d8a09742438193006604ea0f8c1e302aa3a5a0f1c5530a9e3ab20aac06507c2111c01d81eb005603143e487c7026e1df43d88621077215e41e440299f6a11040188257019a186474b8eb30aa634841f0844703d600a40aa86770b8a351c08e860683bf110436281930b05014e0298a1c83b30bf415b41c98c2237da0dcc0c71bad06de0638df28363031c7064195888e0f747a24187801a024205dc0bb01c5061663780e283030f8403588470072111c1d487c70f963cac3d880bb0e36287453387ab1b4e40d48218673042208943c688070fd211da0bac137091105ce2f1878a82db0f74032803b018a369c04189bd0771056e3c881bf0115055e00b8fe082ab1f2c38d806500763b2c3e487c70efa1ec41dc89d70795054679587b1143a299c29290750422187a096c03b00ca0f7422387c90f8e1f2c3be87b10e3618841dc90351bd6400c2bb8fb6800f001c27f4129800e29c2093c0070afd046600381f4822f001c5374115800e3a2a088c0070d35043e0038430803b0b7c00e8924821309840af4107909e3f3a081c5e10ec204aa07ed03501020ffc3d940ab82ea02aa07ac44707c20ea440b815b12ba3e344bc87c90f8e1f2c2af85730fe6276c3d8871b0ffe201423a9035038e1fb43f3811f1a1d036654d805104ae247c63c823900321634101835301b1038e0eb85e1080e0aba06cc1570ba5032622383e112ba3e3471b815a817b202479b40bb85260a5438240af8cce11ea04bc18f123e026c2808096813300ec1dd4097800e0384027818102c6141c0da851f025204b479c82b9021d000e081800301f902562548405102102261af906080b7001c0c2850101c23f3c28389070882013c1598521017a14e428f8a81036900be2808bc8805b34bc222401b86f21e12003c05b000e006c06c402b888e07ac7f483ca8053111c0448462804700ec04a401b843e001e003841f0899001e003802b0052006c04b80c880370a0c144828501320d6c014802b000e0f6c2138417005e006c011841f005a09c413e8345019207fc33b86590612132c26b84e308121714565853f03c6080c08c8169017e07c40578d1d1bba045472e8fbb1c4902be0f280f5163a1e5a04cc099005200ac0038427082e032480281fe8133001c2e480290056084a04bc1730b92049a014c029000e025c1af84d109be006c0168099084a14540884099819200a400384dd012e00ac17e82810329025e014802d0a2a001c26f801b09a204447d7802b005e032426e8195012e17042e68202812f199414b83b1075e0afc15e82d10bd900a628a800709be00ac0148099015e1a7c268889b111e22544268657012e06e4487882709ba22cc1148fca815f0324003802d0036043c26880bb01321a7c3168029005602bc140828706ca31d410b80e2815f13740ca4099850a02bc014802b000e02640648229032a137c26887990b9a170405d828106ca038e017801b040a05443cb8e20815f0a6405783b1075e0c9419182dd0bd902be213802d02ce02bc1a78fce815f109c133802d02ce1a7c04c8029005603240ca80af0c560a1c63a82170f2e3252057c42704ce0ec41d785ed084e1ad204cc6770cb22142014c427005a00a41a28166805309f4142800701321b1420b801b04fa02bc011841f04e200a405f840901a900a62148417076200a420f8acb05a2386204cc54b000e0f6c20b83b10036008c20f83ad015e0a24141827118ea03d43cb8099017e0e1c26e85d30b560b7c0d84099875a038a015c00707b6105c017801b0046107c1d686790d32086c01581170a963cbc04c8515050a02bc084827b040e0a0c1388797017e038e0768d851b0635546b781990e6d026608b8f2f005619e434c821b005a0264193815112ea145450a4099822e1a640158679043602640718109020d038e28a81168133032404c869901c619e410d86c71d8e3b0433086330c2228bc524896f0aea21b208bc233019200ac071882d125d03d61d883ab1f21038e01586790d32086c06480f501c6208c1448151022e249a0a8c6d3122d045e2a98ec081eb19e408583b1075e17b407a4107871a0d9207ac41f203e008c79780bf005619e434c821b000e17342e0879718ea0f6c00d88230a2a1d7414480ed155635fa015c2810055038e33c810b0f4d025e19a8329112100ae04c8007005618cc1b184d709ba0b52015c007050a102401686790d32086c104801b019209f40aa84df022a21441d883af075a17b404b85150aaa00ac08486d903b2038c308895881c7185c4d740998cf210a420b83b10052107c1428e18805722bc45986ff1129001e003822f01c605b401583b10036008c20f83ad0cb2041c07a830904e20a141ad83a315960b6405f82830512026406a85ab0baa09b436081de81eb07ec08b816d01ea145c0b6411782da00ac2df8233022e0322083c0c900560d8c13e8517020e18042df8633022f14540b9410780561964142863f01eb14540db40e3819205b4015824b061a136c071810709c2061c30085ff02a203d43878703022d061e13e80d8820f041c071802b061a05b42148417030e0546142835b04160e8a083c02b09b6032406c865909c20a1431f81b70b7e) (ReplayFast.packedGroup 6 0x3140ac402780220dfc0148027119a111c02989890f92054402a8ee2804f009c014805300aa111c715890313121f240a88e3c804f00441bf802900a601540ed8011046e0564201824d0b26258c473813114c20a7c025820303aa009c4f08fab078619ac23f85d902da08740298029088e3ccc053802d06221c8439289891e561cf43e48fd9000605440cb8f9b1c3d0566014805300aa111c0ac416d80220934063823700a600a4223816d0806164c1e1896314c211fc473829f0262029c39289890e7a1f2400181511b8505b6014805300aa031c6dc88cd13121f24014805300aa031c223814782a237da062c17d02de05ac0a380c503521cfc73040c58802128447180c5116e07e40ab4159814e044e4c487c901af0544771405382b200a403c87b900a500ae0be802a818b12840a38112805705e47194029802234240148d99005600a46cc80c5002207946d8855301ad031601481591b5a00ae59b8029018a0f7435987c71e563f642228197005606020acc85b002103160ac80c50052366400881e500520f746d480830a9e05b446540f5887e1c22062c0c5005236640148083166e00a461a8c3901e9031601880110052031460e8d5b087e02e451d416d8f921f1c3e5877d0f621c6c0b6417389ea05ca0accd090021047608e8da8811f005c83c408399e6031c6ae40539a9a070476f40118022014c39180531eb6014c1ee80ed00aa023c4c487c903d6232c2a982851a9e027405a8d4880a7014c74b8159198e020c7e98bb11c4d06ae01a806507c2111c390872513121ec438d87c909d240d404088eb08ca232c231811f041e154c30f408382b200d403283e100a6111c47a87210e4a06ac3d8871b0a4e13a481a808111d6047c09e820f044e020c3b141ab87c2111c4c487c902a2232c756415980a63a5c0ac8bb10f72347a0acc4470f723f4c68288cd13121f240a88d2281fb2e7476340c193423ae2029c03f014a1c84795803100a62ec406081591ef206ac7ec819701fa34ca0dbc15719ed03f630c840904823c845d8843f1db6155410280b913423b8c2a98e6d1d72241c1cc82bf1c760a944b840c180a62ec401f844701fa030443b855317623b8a07ecbb1018e37d2029c0530f7200fc052844703da21dc2a581b70e4a1c6c39087b100ca03f20f6c7b907c206de01f80a513121f242238d4d032b05446a8405380a600fc771845f0fd60e02029c03f088e014c0f8887680a700fc05289890f92111c1f0805302a211b469a4185854a05fc001415b8a521e1a0aacbb11a9905463088bdc81b31be40e94029819a028401480108087010c7e340838ffa33bc23b404d9bda08d46f040299f6a2a6c0288441049e030c14e891f14fe05ac06c8029009a020c75c834d1cd9020e0418d15069a34aa041c0831c3a0d34719404d8186093c48f8cff1b824094026402982b635341f080291c723eec735402980d60f7442381e5088e0554014855302a21c5c2478e5682b7079467e8df30546055206cc61901b103061f08d32816b1174060402b808a01ac4238447016a11947c6895d04c61f1c3fb856d1e561ec4015859f14ce2f0483a40f5807603d206bcd9902aa33ca064c03b112d004600880c901ae366421c87b918a233cc6b58b370099035e6c48b370329032606b80c90022056a0c0cd7b120e35aa0adcd8902b6154c6d840c98192035e0088dad00222ec46cc40c9802235740088d890192031c0088cf31b52153c10440c980623574062c09d08ba36b4060c55509f623bc21f810f017310fc10281fa80a706dc6984029807603244bc4011802200a405c805303fe0f840c08f7f042502e6060805301ae061422383a907c2019401c9003026e1c6438b80c50f62152c2a783c909523ed46fa8edb08de02e473641859f6a38ea06bc0c31fa637d2029cfb51d2d00a6008802907ba01ac42384470752051406b80470aea2f7c3d687a50f521d7c3868f2b0f62075c2f0805303da1114533852520ea1c140f7903710921e3c13282630ce611e4174869107f9035e1ee806b108e3aac2de85551c52011406b86111d65035e1ee84470d663e343e3847f1e56048c2228e5e8107011403583dd200604dc38c8717136a06bc3be87f7209500a61ee8029008e15d40ca88970c22035c04180cd1aa1020e5ef87af0e3e1e943d887ad0e1a011c1ee80651b4e400c6f580830ce604f409a82230309035e2de80c31c1100a60618de0802300440fb80291d5e056c2a98f08802300a400880d703ff3ed40668d3281af035c066815b0aa635420adc3dd00d6211c023873703d600ac0ce87c90f8e1df479587b1076e0ee450e90750ae204b610887d71296167a06bc0cd1a410046014806b088e0ea401883e1043604b412b891f145a00e471d8fbb200604dc0eb8e6d0e32273c008818901ad04b61f0806b108e04b40f586b302b615ac105860f0882081414d81fe84373ed474b81550aa63aca0fbcfb51dbd00a601480c31c1900a60fb8028842f400428d41f783ee085c0618fb51be9085e10580cd040f030c67f40c1840e3ed40608d3284273ed4771420b80ee082601c806507c2111c062802b03d604dc3e487c70f9604b43be87b10e36225c3108f43206907de01881f7019a110410281ff08ba33fa103ccff0f7237d2102c6bf117907fe2aa84fb0882026c477810f03f7)))) (q (q (q (ReplayFast.packedGroup 6 0x3b141cc8edb1d8a14046d4804102fa00440518eed0e4e1d5c76981d3032e04c44838e51026e35241fa806f1f263aac152879b048206da019c0ff0d8a09544d0877301ea00cc50c85e70bca02bc33d881f07a2004465a403381fe095401940498002154c0248ec507323b6c6d48e7d00822edc00887271dda1d5c7698197033238240848834809310fc07f80010d8a09544d08773009205ac27781210cce3c7424e814f1861012600080ff1db61dcc2b58da919b200441548eed07c607fc6a44047887e1b1412a89a11d7e085a01bce7d1a921e847044033887e1b1407a818b125a181409086671e39000600080371d8200cc0668257123e350c725817b0056030c7014033800200cc01b8ec1073215446d2817d040a380c0638d4320621c9c3ab8ed303a6065c0cd81371cee241c725403781fe1b1412a89a10ee6179c01b818d00a62a6c273819305c20b740d480c3002e06d450a8324806f26842f285e704aa03fc6668da501d2392c2dc80f50d0e39da019c0011da900ae0d18bc50e660202000c0010186000401b802b00620402000c037008e000412b891f019a11242a684670f921f1c3e8877d1e561d6401980490732030467f80551b8103060d18bc5010205ec68540499bda2f14695403384ae139c0c9803301b9000601b8047005611242a68d5d08ce1d240d187c90fa20174000805f0efa1d6467980c11b220e6404081d102d605ec0b881311ad606046bd80491442147c3ea80e10252410478940c198760e9c12a89a101ba03a42ee818b018100de015854d006d011e015854d008e00da029c09b087e014c362819304ba108c09081270c09011e01880470186040605884490a9a020c01d83e3210603240b487d10ad636443ac8399030635ec3ea8d6b00ab04dc78640478a9a10fc0188047019a095c48f8333002204040ad810719fe34ec6858d2b03460fcc0bd839918f202046908751054a208468a85010312009402a81591429041e1d3843f0892420c06487c70ad63cac3038605178a177428a89a5004a041c6e8415b84ae033402987730326179c2f2856b09de03240fc41018122095c48f80cd089215340808cff1b8237b4841813702f60e6449f41018022095c48f80cd0a9a068c3bd8d3b1a1634ac0bd8399039e0fcc3a88c79104207dc6908d15054a06245624091887e0c5a023c54d006230ec6ae80110346367c3bd8cf30482216c6c4804703fe372c6c88d6b073205ec15281cf0ea61d443ab80870eb63cac3e68f8f1196002c0048101076a0242060cd6b082635ea01bcd99019a095c699891f1c76004401b81370d063b3c736850103120094061816302ce37d41c5805f091206d45c183db01ca05ec21180c0805700ac0ad8041013a11242a68031018e00440b480a5111a28dc39383db1a5634ec6088757212a05f4038845b010212dc0cb812704de07c20b4c011018e027436282550ee628642b580c9112e34ec60883db00e213c4093415b8056027421f854d006232b406380111a663b3c007803508b639b40ad8eb9022e0e640be8e3b014604dc4a7415b887e1b143b9818b0242049a06ec773159e13ba015c1fd0a9a00c406e80ed07b60f74101820910b609040158ded1bc237f41cc817d202a372c39487210e4e37043ce8f290eae0a9419d8bbf0102074c1888dd1032e04c4280815702d100ae224854d034623640ad8205013e0f6c79083dd00823af4746873f01ce00ac71981f12062296c29a856b0e52002c284875f0389056e7338e5f02b63d8480a420999fe34ac102c15b02fa1f8a101c0ed07ba0f6c1d3843f00621b1412a89a10ee6286421785dd040609047908127024205ac0c590310e4226940ff8e72840703b41ee80dd19fe34ec608812711b2039c68a41f18baa176c2d28689022a190c35c81f083ff1b1412a89a10ee628642f388a1096e0bea0fec0311bea068c0fe8eb902b605f43a98ad9131234cc634885b1d2d07f6656843f0d8a09544d0877301d2179c4508e3b024232f40c58e6c83f705dc42141f9982216e20fbc2b71f3a0bf416441c1842a23d20b0c2c902c2070438086ef17d907060b082c917aa1b9c5e841b387e606cc0e0416d82da3d3404f810e83e3105434a41ed958e3eb2064c3e3019103a612380e8834f0fcc0d340af8cfa02ba0f5c49d1fe9076e33a87be81d3064407441a788d610720a1cac7034d00861f58020803b00740a141d5807601140208ce883830a847eb82e2811f023c0b441b38cfa3a8a0b0c2c917ce2f943748bca81e7162c0b0858101e61bc45ec4107820e181208cc119084a18120d5c1a905960e0c7c4836e83530db41b582fd1f11060e465874d1d7505b6353831e82b7068c0be808082b32b0c28f8aca823f068c29a40c58aa6153c77740818aa207f202ac43f057e19ac35f852280a70974496402d887e180c0d9851a805317f475d40278902120c3f64011802234240168029004e014c01a806507c200440f2844707521c8439289890f621c6c3e4903509d223ac040846305ea083c08f82270ec61ff4677859f0c4e177c0ad84ae80a700a401381ab005b009c47a8028804f009c699802907ba009c01681a11a9900b61ee802700520044223843f04a23d6c3bc888d0e4a183c3d481830ad6181c0188c111aa2153405c8d48804f00440138ff9004e00a402980550022) (ReplayFast.packedGroup 6 0x1c6c3d487c910563b1c0af815d062609840cb840b017e420c02e81bf20a9013669c811e804f0044011800f07c6013401780271c82367474e8fa3119a04dc0bc80090e4a0aa438d873d01e207a4042404d8022008c00783e301d623e401780271b3a32dc74e8e71176e05bc82387290e422624154847f0e1a3ca43e486530ae2155477985532106102c18983151d8e076c0c881eb15d62acc56e84cd0111009e00880b100760f8c1d38d391b0630b46148026805f3f14011402783ae3cfc0fc81250f5a1e9409a813d00f6088c38680ba8047003c1f180f70882037c011802704ae247c017805115360a7453f816b012204dc70488cb0a9e1a0c3e88dc70eb214146e9402f84ae247c01d83e3009a232c3e487cb010e1df438d83b703ea11fc04581370d06400c00480fd031200bc012850b027503f66e28b9d1b8d022e22f83b303fe370a026c45f076618640008e0a804f008c07b800f07c6009c129824f0099009e00780f701be008c008844100760f8c1d3891f0116014454d829d14fe05ac048813701fa112406488cb0a9e1a0c3e487cb0fa2373c6238c430efa05cc38d87590ada0edc801808503a60734013806300c20bbc1bb870681fb0f8c6fc8ec51b9a0c4c1f98a7916aa3d3416d82cb029902461f18dbd1b6e060c6d9408b923e0044220803b07c6022c09b80fd0192232c34187c90f96021c3be871b076e400c042847f0ca6002403182210122139c0c98017201e37ec6ef8dcf0a02368c0b383f30696080207ecc4d189e381c0fc8ddc812302442ba80fc81233a346e28dd90e8e05ec0c4812307e61c2c56f408b9b7e36f40fe8db48047037c07b800f07c6017c0458257123e211c728805f07c6211c12b803b026e3eec01181af0c1e152c2a9809103be39fa045c05f01be03dc00783e3108e3c0c104824f00be0f8c423808b1d55082602f83e3108e247c104805114fe082c09b8fbb004639ec3088e7e8417017c1f188471ca1082602f83e3108e00ec1048137091e3eec0d787190a961df41db847f024639ec0458e5c8413017c1f188471c9e022c71241df888214040c48a7f002e058c7e781970a42152c3bd40df81be03dc00881a71bf9037e00780f707c6004406f8257123e15540d38e431f7639cc0ef84fb088206240128fcf0b05037e00780f70b7a004422083e3034e3bc4721808b1f763a7c06f8e72809b013470640f7801e0f8c0768d5d01ee003c02f83e3108e36a2101c61902a903de00783e301da082422f80ff0406356c00880f71aad080e008800f08be03fc10140f7887e116427d83f301ee127c28c4209801e34e41048d5c83f30f8c2ba8f3f0ede26d43d6842d041a018438681f88413117c07f800f1a720044101cc3b1b3e02cc2aa813f14a612e41f98393032e0a84396868b09d907f62ba80c88117112c1f185751e7e022c3d287a91e561f2c31141ab83ae292c7ad4155800236c206fc1890539008602e8c92801f00840078d328043003c0d480df08be03fc0078155035633fc04e845b158e00820d5ccf319fe116c1f48ba90026041c35b856b09320f4c00a89fd08720ef4003816b1a9a342c6a8861113c905560078155001e27f4679844b1a1623344c487c90329035e2a7853c801f035c061800e81af003c06b8fb5029d035e007845f01fe037c06b81fd195a37d476f8e3b00be04dc0d386191db6014c2a781ab1d7107fe30c8000828f186402a40d781be37d4225814710723cac3e380d683fb013c0c7841b1dbd071624c843909262d041de4037806e1b7c3728b90815f26243e481511da1003e00780af00223b3c6cc845f038a3b7c30c8fc50301071601a8fc51db6386c3088ee2831b18641f99095096e049c0e2827903e102be0078d99002237d4767844b00be02bc0a3c197034604fc76d40fb93121f240a340f78aaa23bc05c40b38aaa29b2057cd670165003e007811f176200d400885411fa615ac7788e431dea05e43088553118e1034435400f8c82117c07f818d001d00865d483e90d6e12641e985950b09003e21c8ac708b602741f58bbb13fa008405780fb212a40ac2d28bb503fa17a408886a107421adc24c816b0ad616bc2d6851b1086152c3938757001e03dc5358e54801f05ac42187290ebe3c147588e57001e04ac741818b1d8d07f604e8ac7015e36b20c6c5eb08722b1c22d809d08be03fc1f58bbb13fa008484a902b095217745da818d0d6e126425b856b077a0444003851b02d6152c42187290e4220343af87c10be218447838e591d661124299812b1d0a368c161418d88be03fc22d809d158e008481585dd0d6e15ac0c68db10c2218ba0fcc22501c507de0bc886a820f19f408341c5949e0fbc6a341ab82f62e0a0d4c0111a7505b618f86a502d906365da80c31b5106060008ee282d31864689415b802237f2084c44902110566152817f01f1053e0088ece8253112c2248d588243112c52d411f8022367a084c44b1c11041e33d83d6820304c42a7811e81c308f41fb40dd82f62992060c67b0cee1742057c021175e116c23440499d3e3af41528e42806f0e5c5c64033976200060008ef90066095c06680010aa6012401b8189004a285406181971a921dec70440378aa60334061803680ab095c48f86c513421dcc54d8193035206ac45d404980023b6a019c0011df2000402485530066)) (q (ReplayFast.packedGroup 6 0x68c3478cdf19c20082013c00b1e05008e004800f0016008c1028eb0804341440108ed2804b112c007800b1d8e05f481887211e56002406380ed07b6004412080251c823d5c02e8fef0e7e39c2012c00b001e3b1c00880251dd6081477940258016004474e8ec7054a03ac05085551de6097c2a9839916ce07645a640218a0641aa00ec0670039007e008800b1de100760058dac80270a94020800301f20ed4006808c801f006c76f800b804a003c0208009018e002c009823d02b63f346e58109204a007470d8dbc803b05e4010886a8027002400780c7004a002c6f085751c2240544c487c90e522034308901302a1003e00580250012004c00780c700123f3400d8df100c608dc6e58db90a9e00f40bc81c910d5004e00480c7001e00247e6801b001606e4012806301f64052007c00b0022006c00480c71bdd002e0058009002601bc7df80090026002c0378025003a06841ed8f930262112c020800f014a26243e481511e0e068c2a785351cb10076004800b046e004c012800900de006c7e683f51b963b6c7c981011c75002e004801300de009422580b100f20074120801f202a15d454f87210e4e262479587570f92299c0a88fcd1a5201dc7838ce51cb2068c4fa81790015007e012801d08963d6c4c487c902a23aca00ec0250896006c03d81132029004e00f8009043a0094008844b046e004c02681a107b63d6c39089891e561f240a88027049a3bbc0d189f51126414402e860f04c204cc790901d073e0072013c01108963d6c4c487c902a2002439387571dde068c2a789f500ba3efc0998131039a14d40134013804a004c0088f5b089626243e481511de9004e012801100363b4430885530026128c2f9803d0d561ac42aa8e3503d63ad200fc0250022112c0408f5b13121f240a88ea11eb615d4394870d0ebe2034020800900f217842fa81ab04c6007a040c0250022112c00d8e8f015e405203dc01b1d2d01d60e5875501f1019e0668008804b0024066800900f6031c02880790102009404180090096153c10e824102520e9c03c81a3002202141938409023e01bc08380e11b962a7c61c81311ad617842098d7b1b6218440a887490f921f1c3e8806700d2276c0b98f2b0eb213cc05b81d104c20994281839b00ea1d041638a290f2a1f9c18c886109622cd42648b32810b2cdc0d1854f00121d24449805d0fa23efc0998759026207346c8817b1ad5009603d8009018e36242ba8051025200946d8408180a236a203dc01b1b31018e00d8449089637c2030c4fb0aaa23bc248405b80ba1c72028c00f0012033408f404d8036053a011cfcd1d51007e0eb88a5206e07bc1748801033d004e225880f101a1cac3e78735014e06ec233400ba0a2073c005801280371ee400440138a063c8a007cfcd0013003c00d8023089600240098d4d002234ec00f8a9b1a4215d46a880258c2202f40a840238046002410340238012007c0d440218a9e154c7054013801206a400f801b04ba008c086801301ea008434b4023803e051c00d4021897e1b14190861914320f6200fc009001e007c6798041004635242248d4d1aa208ec0a8401f803600240078fc519e604fc059839308b203b41ed8519087a062c072801f1f8206b200dc021003600240078d2b0882062414e83b300b600946a68d21088215d4685804d02061d7c35587ad1e1e3cea012c44103120a742808257004a058c7e78ffb07160c7c0b6862d0c72281c0828a18809b15d40954021801206a40048d2b08be03fc0078009003600840268cf302fa40c44c487c91a9a35242248194809b01346798cff1a9208146a8404d887e116c08b8501013e043c2f385e5158e039c2dc81150d7e0cfc30c83f3024e1a240f889390cd9008600d8009001e34ac7e28cff016604fc41181971d8607540268cf301da0084090404d82fa05ec674401b80120134008801b00a234ea00dcd2b1a2a030c0b88cff1a92006c6a881990ea20202028c1a7009b00240d4804d0012003c028800f0012013403040519a560144679406199e6018c076404d801e002403d8d2b19e634546a4804d00c101ee0048fc50351018e1ed851880c300a48184051809a0104054872100363452011c45f004501360bb8d1480470ecc30c80011aa1006e67f88211a91002601180c30046003c01d83e308be03fc004843f0036004402687a3018a420c3e489890efa0edc1dc847f0ad601448188bb7119a05ac0be83ed1c5a125473140518022117c1d981ff1b41013622d8ac7013a0632017c17b0101009e0be8e2c8037027405a4009801e0f8c0048011003601347758f7b1b39006e00780230012006c6d683e31ef629f451b85531e09006e22f80ff003634e46d483e30076232c3e4877d076e1f2c38d80c90ada15cc2ba844908be34e422d8071158e0e9c07f8d6b187230d409b8683200612042f080851af6018c40e83f30f1616a484a84f5097618a4491876d05ca089a00dcd3900760f8c1d38da90192232c2ba87c90f8e36243be85e1076e269423f81431af50026011800f0022009c017804d1b3a004465d8cb703ca0f8c0288e411f46233409b81790016002403180610e521c9449e82a90e1a1c6c39e8653010a03c41748765044e15843b1824500360922028c01108ba00ec1f188f91ce22edc0b787290e421c944c4870d1e52) (ReplayFast.packedGroup 6 0x2c448f8018808b010c06880051b5a0114023c00501a633ca022c0050ab6186c61d8c37008e364421b8db1008a10ac2f285e70b7223f428d816b0d7e00ac08e8f1c808b00146d884371876186c2ad8c37008e364412886070c12161c2cb8d950d72046c321816b038600ac6d44043800a010c0058045177a361a022c043001611545de8559019e16f427d80151a3e389c74a81a71d3a0f7c04340438016010c0028d8880873abc1e0855b1d563a5c0678d2100860f5474f4043978a1cc43da871b0062071c5d18e2902620252018c04507be05d2009c2cf05b601cc0d940058062004c002804188aa1132018c01301260082009c0d30026009c53480d30116010406980110026009c7bc873f00390016018804300ae017476d802508a207742ad8e6d14f60694397874b0ee2001403a8edf1d721b140f5405d8062017c02e89f500450176018804300ae077402e8f8300f5017601881a30381015e02f80131ca227d471d404380623f4c0218013004e394453d83fb0e5e20c47144043802602c402e8043004e3944219855b0932140428e8bc503161cbc39c8e328087128402b804280bb00745cf8e1c806300840098d0b173e34cc6a488d903ba3452009c0131f0600c202dc61b1d3500f60c5855b123100c60188013007a00562ab845509f623bc1fc8014807b016c0188179007a3bb469d8451034609fa01ec013086605e401e80eb089e01ac7bc83f909320fec4ca80170d1e296c73e8d49032e04dc50a818b00ed016e3dc80318062004c02d805d01a634ca02ec03d1ef239b4280806b002601743478eda80bb156c22a808707b6017202dcecf0063016c0358c9f0d1e004c21a80b101da0f6c2ad80310026034c6a4405b919a1c84795801300b601a40698d3a80d32f14776405b816203b41ed805d002500c630e88be8027024c0468021004a23343908f2b006201340098fd900223f340118205003d004e058808d004a03b4049802108120904018804d119a1ca43ce880d02f2065c0cc801d0a02016c00582a5013e004a02dc50108120904026817901d605a402885e100b614242b5801f2052022414f8311011d016e0268051076a17d4358801e8063023401288cd0e423cac03c80231fca02c4049872704ca1a3c03481a31fb21144533875702f2016c0a280ed0062007c3db855101421e1203cc0930042023401288cd0e423cac01e80b11f9a155427d80790022062c7ec80ed032e0f6c0b28a1504823f040ab82ff1ebe150a050c1390399027e09881bd036e0cea049c0b101423d8a048cced0099023605080b10f72035200acd8f021610d422a8499132a052c00a81110389022e3dc8024811305f41e6404390660504208403b87be113c01d88390f22416c398856b04421ed402185d4801f003c02640879486123a042c1790bc227942fa86f701b1020e1ef844f007604dc24789cf0e321c5c0ce877d1e561ec41dc83b7143a2e8c158856d0259010e2ce82b0805b075c2ba8045074e1d6c3be804303de03bc7ed401b80a2008c005804d0e9e0072007c02d001e1d3c00d40819f2a3f6203dce7d1dda352401a8f7880ef394403b8eaa80f300747bc801080ef00fc7624019847218642c68019067e36ec4b189e102323ebc135407582ee0572029cdc900a500fe35d87290e4a1d7c39e81850832061c01f401382fe03b435d8f4b002500fe01f815880df062402680dd00cf110415f86650cd63cea031c19901b601d202ec61d1b1d00060008b6e80b70004665405180023bf2026c0011d81012e0008da480930004666403180020f92016c0011a7d009e0008e4a804b000476a402380023be2010c0011a85007e0008f00803b000473b401b80023442008c0011dcd003e0008d1a8017000475240099c06000600480c70022003c22f800b003600246fe86191f9a0004708400f801e0024005823704a2163430c828d02a60784005858d12c60024049804b08121fc2007c45f0036002c007860f003e000400e8145002217ac00480770c26204c1208ce51dea3c1c6e581a31cb223340bc868f0a6a04e439087270e823cac3ab905106ea073a00fc01d003e003c30780110162002c01880091f9a3a7c660855509f6011c75e817d202a1ca4393879d0eae03b423080b91dea00b41cc86ab1da60cf41a08199062201247618e72803f003c30780110016117c00d80091d9e3f340c0401d8012002c066800f0c1e117c00d805102a9003e007801d00820024005844b08be006c00f8fcd0c3209040008dcb00ee07dc72c401f803a007c008850d1de9007e007801d0082004422580091d3e3f340f18eab10d623640bc8e5f0e7e38a200ec0090016033422f801b023e3f34101400f80120334008801b1b323b3c74b8fcd01ae3b6a005c009001606c4004800f046e002c00e8023003d007600e800f0012008400f8fcd004d0086004854f03461a3c02d8534801f003c004801f00160132007c009018e002c706801d0012007c120844b119a1c847958a6713121f24393875702f23f34010800f001601e4013854f11b2068c4499051039e051466e8f091d02140c37c86ed03162a8442b8aa280430024063800b1c1a002c7638009004a0084026c2410047372c72a40218012003c7e6844b02fa40c43908f2b14ce1c9c3ab87290ebe0104005807900460a94013854f040a))) (q (q (ReplayFast.packedGroup 5 0x4540208289061e0a7c01380250096031c0108001002a1c9439e8137000501060028027004a012c345804901fe08fc0638021005615942b580990f5e1cac1568014807f001400d80ff059609a40f6403d800a031c02a802080771f8c0e6403980a200b40084031800a039c501881c805b00140638231004100ae06086248037032c0024017813a0012004c7290e4e20343ab8084800b00240698004802b32a40264005800a014c01d40058042002400b8015000a00ac21b861b006200b402c8b9f07f2006c01c8137007e33b402140318012008400a800500560c2c02d8044800b00240028047005900160188009009e2a7c5cf8039007a011403283fb003604dc46687290e4a1c3438d806d11ba088c1128004807b00245cf803908a623343908f29177e00f402040158012008402f80150059017e004804786163e0c022403d8a0200f41f340218042032c023405d82221dd2007c10b08ae003a02bc0c300a5015609b802680a703440044005800a038a027c00518a9011e0028cfe808b00146fe4043800a37b2020c0051ba100ee0028d5c807300146e04031800a3822016c0051be900ae0028e0c803700146f04017800a315a007c00518a500260048005802e00140078da90082012a00bc017001e03440d38022802f003c00b8fb501a2008c00880250b7a009c06680830041003e015801b001e00140258b9f1b31003e00d800f000a012c0d1861d1f06101401d8d9e80370344015849d12d6063c220804f0a4e005c2f584e7053a006a007c031005600b40278527002e02c40c78097019a1104273829d001d00c6068802d808e015a015c02b01a200c2015c02b019a00c2015c021005600e40188441002e017c5e2872f0e962efc00e8189053a00b4005403980623ed40124031800a012c015800501a636c4679855b000a3e0c30e8bc31b3e10840d18551026e00c404081f31b3100ae0028d6b01a2009a00bc01701a200146d680170c3600142ad80d31d3600e40ee8e310a0233cc6cf8d6b005611545d383db010d00ae0028d9102f600aa01cc017080a005c30d80d30ab62e9c80b84231342010c24e80388087005c30d855b202e108c4d080d3174e27b40b5802b800a33cc6d48d91005636c201cc0051b2233cc6b58d7b015636a200bc005002e012a00cc61901d1005e00c805104ae247c07f80cd0162005c0138021007204dc00f804303ca0134152817b0732018c00e806700de0e3c561404382d6064c0c4804d003a0a941cc8062802f1864273801703261b1412b844300a6015450c82e105ba18d450a806103690066022804300a2006402bc005009500667a8825b0136) (ReplayFast.packedGroup 4 0x1406580570095000e00e800180360004001860f0c3201440088013004a015c7e985410096009c2b5817913c9000e0008003003603fc00380510022004c01280571fa61504025803d004e15ac00488cc8027001400d802d0186012a003c017000a02d4019400180060014000801b01fe20742d4807108b600fc0d9868b1f8a270c00983f3212a16940738049000e00ac020830704fa0f3c00a803717262e543788b8e800f00140218835032e030c000801b01fe20742d4807108b600fc0d9868b0092004c11f85a51f8a039c09782890046012c35b8025008a17b40268f5b0e4e1d5c003830f029200bc0134007800a005c073881d0d16116c2d4801307e642547e283010cca0f3c01885150a26001a022c00500360a0414480ff103a16a4038845b007e06cc3458fc5138613da021c2710085005600b8014808700141f9801b01fe039c40e85a900e2116c01f81b30d16012400980031f8a270c2d282750056010600b80f302c20056289805c8007006c00f4001802e001400d845b01ce0fcc40e85a9007e03fc0098071036611fc24c849d212a130c24d80570092169408a8041051216e4140800103160c6c35e836a8003005c002801b01fe20742d4807108b600fc0d9868b0092004c11f83f3212a130c073847f0932127424d80570b4a)) (q (ReplayFast.packedGroup 3 0x8401486d680030014003816f018e008400d800f006a000402880a30e521c843868f29002200240128023034200e40cd8f97177e0b141ed800d004e425425d8013001608e481c8fd1009a09841268cdb106a04bc10c828a8027001400381a1018e008401a80a30e4e1d5c394875f0aea25540f78f230cae01f401d81cb0aa20e72008c01b002610e46288005018e0084003801100ca0ea40b7803501461c9439e871b0e42009c01e8feb01b601fc1ed81e71362002a009c005018e0084003816f006a006c05187211e522ed41f48023177e2344013400f801e03fa004c0051f8a006c01280070072005c05a8004800f) (ReplayFast.packedGroup 2 0xd80030036003c000800d004600244f4800b012200140638021000e07ec392873d015a3fdc013400d80360044006804c8023006c0008011004e09540248018802300140cd800702de031c0108bbf1e521d4400f85511e6900360028007018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27294 : (runProg 6 (evenMask 217) (s27294,get4 s27294 0) p27294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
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
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z4630,Z931,Z931⟩,⟨(R u108 Z1859 108),Z5990,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2797,Z7149,Z2797,Z2797⟩⟩,⟨⟨(R Z163 u8 8),Z4126,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5005,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2126,Z6258,Z2126,Z2126⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7395 u55 55) u119 119),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z484,Z4292,Z484,Z484⟩,⟨(R u91 Z1423 91),Z5187,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6747 u128 128),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3283,(R (R (R Z7817 u55 55) u119 119) u128 128),Z3283,Z3283⟩⟩,⟨⟨Z702,Z4480,Z702,Z702⟩,⟨(R u27 Z1571 27),(R Z5486 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2570 116),Z6949,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z4666,Z989,Z989⟩,⟨(R u101 Z1895 101),Z6038,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),Z7204,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z247,Z4162,Z247,Z247⟩,⟨Z1318,Z5086,Z1318,Z1318⟩,⟨(R u108 Z2158 108),Z6534,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),(R Z7538 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4336 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1496,Z5294,Z1496,Z1496⟩,⟨(R u110 Z2379 110),(R (R Z6804 u55 55) u119 119),(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3372⟩,⟨⟨(R u16 Z732 16),Z4526,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u88 Z1643 88),Z5601,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2618 u52 52),(R Z7008 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u88 Z1034 88) 116),Z4704,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6102,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4202,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1364 27),Z5107,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2252 108),(R (R Z6596 u55 55) u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3202,(R (R Z7710 u55 55) u119 119),Z3202,Z3202⟩⟩,⟨⟨(R u108 Z595 108),Z4380,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1526 u22 22),(R Z5424 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2430,Z6860,Z2430,Z2430⟩,Z3425⟩,⟨⟨(R u16 Z787 16),Z4560,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1761,Z5718,Z1761,Z1761⟩,⟨(R u116 Z2685 116),(R (R Z7051 u55 55) u119 119),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z4905,Z1148,Z1148⟩,⟨Z2028,Z6194,Z2028,Z2028⟩,⟨(R u121 Z2977 121),Z7343,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1392 91),Z5156,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2268 108),(R Z6707 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3267,(R Z7767 u128 128),Z3267,Z3267⟩⟩,⟨⟨Z665,Z4438,Z665,Z665⟩,⟨Z1545,(R Z5452 u22 22),Z1545,Z1545⟩,⟨(R u57 Z2493 57),Z6906,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3496⟩,⟨⟨(R u65 Z866 65),Z4598,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1825,Z5798,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7093 u55 55) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z4642,Z935,Z935⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6018,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2803,(R (R Z7165 u55 55) u119 119),Z2803,Z2803⟩⟩,⟨⟨(R u72 Z174 72),Z4134,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5059,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6286 u55 55) u119 119),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7513,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z499,Z4304,Z499,Z499⟩,⟨(R u91 Z1427 91),(R Z5193 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z6761,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3321,(R (R (R Z7852 u55 55) u119 119) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u110 Z706 110),Z4498,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1586 91),(R Z5501 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2578 116),(R (R Z6957 u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4674,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1899 101),Z6065,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2929 57),(R (R Z7213 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4170,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1330,(R Z5090 u22 22),Z1330,Z1330⟩,⟨Z2170,(R (R Z6561 u55 55) u119 119),Z2170,Z2170⟩,⟨Z3155,Z7558,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z544 91),(R Z4348 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,(R Z5320 u22 22),Z1501,Z1501⟩,⟨Z2383,Z6836,Z2383,Z2383⟩,Z3378⟩,⟨⟨Z764,Z4534,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5607,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2630 116),(R (R Z7029 u55 55) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4712,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1960 37),Z6126,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2949 57),Z7269,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z386 72),Z4212,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1378 91),Z5124,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2256 108),(R (R Z6622 u55 55) u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3211,(R (R (R Z7732 u55 55) u119 119) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z607 108),Z4408,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1532,(R Z5433 u22 22),Z1532,Z1532⟩,⟨Z2434,(R (R Z6876 u55 55) u119 119),Z2434,Z2434⟩,Z3441⟩,⟨⟨(R u16 Z796 16),Z4572,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1787,Z5732,Z1787,Z1787⟩,⟨(R u116 Z2690 116),Z7059,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1182 88),Z4911,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6221,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2981 121),Z7357,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z455,(R Z4256 u22 22),Z455,Z455⟩,⟨(R u27 Z1396 27),Z5164,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2272 108),Z6714,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3271,(R Z7775 u128 128),Z3271,Z3271⟩⟩,⟨⟨Z670,Z4448,Z670,Z670⟩,⟨Z1549,(R Z5461 u22 22),Z1549,Z1549⟩,⟨Z2537,Z6914,Z2537,Z2537⟩,Z3512⟩,⟨⟨Z898,Z4606,Z898,Z898⟩,⟨(R u108 Z1846 108),Z5851,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2748 u85 85) u119 119),Z7123,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z954 27),Z4650,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),(R (R Z6024 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2873,(R (R (R Z7172 u55 55) u119 119) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z180 72),Z4144,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5066,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6382,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z3112 57),Z7523,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z507,Z4312,Z507,Z507⟩,⟨Z1447,(R Z5213 u22 22),Z1447,Z1447⟩,⟨(R u110 Z2368 110),Z6771,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3337⟩,⟨⟨(R u110 Z716 110),Z4510,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u91 Z1597 91),(R Z5506 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2582 116),(R (R Z6990 u55 55) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z4682,Z1018,Z1018⟩,⟨(R u101 Z1904 101),Z6084,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2934 121),Z7245,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z300,Z4178,Z300,Z300⟩,⟨Z1350,(R Z5094 u22 22),Z1350,Z1350⟩,⟨(R Z2194 u44 44),(R Z6568 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3173,(R Z7565 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z565,(R Z4358 u22 22),Z565,Z565⟩,⟨Z1507,(R Z5326 u22 22),Z1507,Z1507⟩,⟨Z2401,Z6845,Z2401,Z2401⟩,Z3385⟩,⟨⟨(R Z773 u80 80),Z4542,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5659,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2676 116),(R (R (R Z7036 u55 55) u119 119) u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1134 88),Z4720,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1973 37),(R (R Z6161 u55 55) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2953 57),(R (R Z7285 u55 55) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4222,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1382 91),Z5140,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2260 108),(R Z6628 u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3236 u55 55),(R Z7740 u128 128),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z621,Z4416,Z621,Z621⟩,⟨Z1537,(R Z5440 u22 22),Z1537,Z1537⟩,⟨(R u16 Z2445 16),(R (R (R Z6883 u55 55) u119 119) u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3469⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4580,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1812,Z5747,Z1812,Z1812⟩,⟨(R u116 Z2694 116),(R (R Z7066 u55 55) u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4920,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2058,(R (R Z6226 u55 55) u119 119),Z2058,Z2058⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7367,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z471,Z4272,Z471,Z471⟩,⟨(R u27 Z1400 27),Z5171,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,Z6728,Z2276,Z2276⟩,⟨Z3275,(R (R Z7794 u55 55) u119 119),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z674 16),Z4458,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1553,(R Z5466 u22 22),Z1553,Z1553⟩,⟨Z2551,Z6922,Z2551,Z2551⟩,Z3519⟩,⟨⟨Z911,Z4614,Z911,Z911⟩,⟨Z1851,Z5872,Z1851,Z1851⟩,⟨(R (R Z2776 u22 22) u38 38),Z7132,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z4658,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),(R Z6028 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7183,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z191,Z4154,Z191,Z191⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5073 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6495,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z3132 121),(R Z7530 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z511,(R Z4326 u22 22),Z511,Z511⟩,⟨Z1476,(R Z5219 u22 22),Z1476,Z1476⟩,⟨(R u110 Z2375 110),Z6797,(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3352⟩,⟨⟨(R u16 Z726 16),Z4518,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1622 16),Z5568,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2586,(R (R Z6999 u55 55) u119 119),Z2586,Z2586⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u88 Z1028 88) 116),Z4692,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z6095 u55 55) u119 119),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2939 121),Z7254,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4188,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1355,(R Z5099 u22 22),Z1355,Z1355⟩,⟨(R u108 Z2201 108),Z6590,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u110 Z3192 110),(R (R Z7695 u55 55) u119 119),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4366 u22 22),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨Z2417,Z6853,Z2417,Z2417⟩,Z3412⟩,⟨⟨(R u16 Z780 16),Z4550,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1735 u38 38),Z5709,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2681 116),Z7043,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z4728,Z1138,Z1138⟩,⟨(R u101 Z1995 101),Z6170,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2973 121),(R (R (R Z7292 u55 55) u119 119) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4238,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1387 91),Z5145,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2264 108),(R (R Z6684 u55 55) u119 119),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3260 u128 128),Z7760,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z639 u5 5),Z4430,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1541,(R Z5446 u22 22),Z1541,Z1541⟩,⟨(R u108 Z2466 108),Z6896,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3475⟩,⟨⟨(R u1 Z840 1),Z4588,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1817,Z5751,Z1817,Z1817⟩,⟨(R u116 Z2698 116),Z7086,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3712⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z4956 u22 22),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u57 Z2080 57),Z6249,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7376 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z480,Z4282,Z480,Z480⟩,⟨(R u27 Z1404 27),Z5176,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2299 u46 46),Z6737,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3279,(R (R Z7810 u55 55) u119 119),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z682 16),Z4466,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1564 27),(R Z5478 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),Z6929,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3539⟩,⟨⟨Z924,Z4622,Z924,Z924⟩,⟨(R u108 Z1855 108),Z5962,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2781,Z7140,Z2781,Z2781⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4634,Z932,Z932⟩,⟨(R u116 Z1860 116),Z5993,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2800,(R (R Z7150 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨(R Z164 u8 8),Z4128,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5039,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2137,Z6274,Z2137,Z2137⟩,⟨(R Z3074 u52 52),(R Z7396 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z485,Z4298,Z485,Z485⟩,⟨(R u91 Z1424 91),Z5188,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z6748,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3284,(R (R Z7846 u55 55) u119 119),Z3284,Z3284⟩⟩,⟨⟨Z703,Z4486,Z703,Z703⟩,⟨(R u91 Z1580 91),(R Z5488 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2571 116),Z6950,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4668,Z992,Z992⟩,⟨(R u101 Z1896 101),Z6040,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2918 57),Z7205,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4164,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1319,Z5087,Z1319,Z1319⟩,⟨(R u110 Z2160 110),Z6538,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z3144 121),Z7543,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z532 27),(R Z4338 u22 22),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R Z1498 u85 85),(R Z5315 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 Z2380 110),(R Z6805 u128 128),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3373⟩,⟨⟨(R u16 Z733 16),Z4528,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5602,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2619 u52 52) u55 55),Z7013,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4706,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1941 101),Z6105,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2945 121),(R (R Z7263 u55 55) u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4204,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u27 Z1367 27),Z5116,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2253 108),(R Z6598 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u110 Z3203 110),Z7724,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u108 Z600 108),Z4384,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1527,(R Z5429 u22 22),Z1527,Z1527⟩,⟨Z2431,(R (R Z6861 u55 55) u119 119),Z2431,Z2431⟩,Z3432⟩,⟨⟨(R u16 Z789 16),Z4562,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1762,Z5721,Z1762,Z1762⟩,⟨(R u116 Z2686 116),(R Z7052 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1160 21),Z4907,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6196,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),Z7344,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4250,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1393 91),Z5158,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2269 108),(R (R (R Z6709 u55 55) u119 119) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3268,(R (R (R Z7768 u55 55) u119 119) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z666,Z4442,Z666,Z666⟩,⟨Z1546,(R Z5453 u22 22),Z1546,Z1546⟩,⟨(R u57 Z2497 57),Z6907,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3508⟩,⟨⟨(R Z878 u85 85),Z4600,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1831,Z5820,Z1831,Z1831⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7094 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z4644,Z936,Z936⟩,⟨(R u37 Z1879 37),Z6020,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,(R Z7166 u128 128),Z2804,Z2804⟩⟩,⟨⟨Z175,Z4136,Z175,Z175⟩,⟨(R u88 Z1249 88),Z5061,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2141 u44 44),(R (R Z6288 u55 55) u119 119),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7519,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z501,Z4306,Z501,Z501⟩,⟨(R u91 Z1428 91),(R Z5209 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2358 110),(R (R Z6762 u55 55) u119 119),(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3322⟩,⟨⟨(R u110 Z707 110),Z4500,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1591 91),(R Z5503 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2579 116),(R Z6958 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),Z4676,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),Z6066,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2930 121),Z7238,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z284 72),Z4172,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1331,(R Z5091 u22 22),Z1331,Z1331⟩,⟨Z2188,(R (R Z6562 u55 55) u119 119),Z2188,Z2188⟩,⟨Z3158,(R (R Z7559 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z548 91),(R Z4352 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,(R Z5323 u22 22),Z1503,Z1503⟩,⟨Z2388,(R (R Z6837 u55 55) u119 119),Z2388,Z2388⟩,Z3380⟩,⟨⟨Z765,Z4536,Z765,Z765⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5610,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2646 u119 119),(R Z7030 u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4714,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1962 37),Z6130,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2950 57),(R (R Z7270 u55 55) u119 119),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4214,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1379 91),Z5126,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2257 108),(R (R Z6623 u55 55) u119 119),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3221,Z7736,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z611 108),Z4410,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1533,(R Z5434 u22 22),Z1533,Z1533⟩,⟨Z2435,(R Z6877 u128 128),Z2435,Z2435⟩,Z3443⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4574,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1788,Z5734,Z1788,Z1788⟩,⟨(R u116 Z2691 116),Z7060,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4912,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u72 Z2044 72),Z6222,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2982 121),Z7359,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨(R u27 Z1397 27),Z5165,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2273 108),Z6721,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3272,Z7788,Z3272,Z3272⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1550,(R Z5462 u22 22),Z1550,Z1550⟩,⟨Z2541,(R (R Z6915 u55 55) u119 119),Z2541,Z2541⟩,Z3514⟩,⟨⟨(R Z904 u22 22),Z4608,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u116 Z1847 116),Z5869,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2753,Z7125,Z2753,Z2753⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6025 u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2881 u24 24) u52 52) u55 55),Z7177,(R (R (R Z2881 u24 24) u52 52) u55 55),(R (R (R Z2881 u24 24) u52 52) u55 55)⟩⟩,⟨⟨(R u72 Z184 72),Z4146,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5069,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2145 108),(R (R Z6393 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3118 57),Z7526,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z508,(R Z4314 u22 22),Z508,Z508⟩,⟨(R u21 Z1455 21),(R Z5215 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 Z2369 110),Z6776,(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3339⟩,⟨⟨(R u110 Z717 110),Z4512,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1598 91),(R Z5507 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2583 116),Z6993,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u116 Z1019 116),Z4684,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1932 101),Z6090,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2935 121),(R (R Z7246 u55 55) u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4180,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1351,(R Z5095 u22 22),Z1351,Z1351⟩,⟨(R Z2195 u44 44),Z6582,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3179 u46 46),(R (R (R Z7566 u55 55) u119 119) u128 128),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4360 u22 22),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1510,Z5355,Z1510,Z1510⟩,⟨Z2404,(R (R Z6846 u55 55) u119 119),Z2404,Z2404⟩,Z3386⟩,⟨⟨(R Z774 u80 80),Z4544,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u116 Z2678 116),Z7037,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1135 88),Z4722,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z1985 101),(R (R Z6162 u55 55) u119 119),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2954 57),(R Z7286 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4224,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1383 91),Z5141,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2261 108),Z6678,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3237 u55 55),Z7745,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨Z622,Z4424,Z622,Z622⟩,⟨Z1538,(R Z5443 u22 22),Z1538,Z1538⟩,⟨(R u16 Z2455 16),Z6885,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3470⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4582,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1813,Z5748,Z1813,Z1813⟩,⟨(R u116 Z2695 116),(R Z7067 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1236 88),Z4933,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u57 Z2067 57),(R Z6230 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7368 u55 55) u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z472,Z4276,Z472,Z472⟩,⟨(R u27 Z1401 27),Z5172,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2287 37),(R (R Z6729 u55 55) u119 119),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3276,(R Z7795 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z676,Z4460,Z676,Z676⟩,⟨(R u27 Z1554 27),(R Z5471 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,Z6923,Z2558,Z2558⟩,Z3521⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5946 u55 55) u119 119),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7134,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z4660,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z6030,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u88 Z2901 88),Z7185,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4156,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5075,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6498,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z3136 121),Z7534,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z512,(R Z4328 u22 22),Z512,Z512⟩,⟨Z1483,Z5236,Z1483,Z1483⟩,⟨(R u110 Z2376 110),Z6798,(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3353⟩,⟨⟨(R u16 Z728 16),Z4520,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1625 16),Z5594,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2592,(R Z7000 u128 128),Z2592,Z2592⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z4694,Z1029,Z1029⟩,⟨(R u101 Z1937 101),(R (R Z6096 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2940 121),(R (R Z7255 u55 55) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4190,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1356,(R Z5100 u22 22),Z1356,Z1356⟩,⟨(R u108 Z2205 108),Z6591,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3193,Z7702,Z3193,Z3193⟩⟩,⟨⟨Z579,(R Z4368 u22 22),Z579,Z579⟩,⟨(R Z1521 u22 22),Z5392,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2418,(R (R Z6854 u55 55) u119 119),Z2418,Z2418⟩,Z3413⟩,⟨⟨(R u16 Z781 16),Z4552,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1737 u38 38),Z5710,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2682 116),Z7045,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3661⟩⟩,⟨⟨⟨Z87,Z4082,Z87,Z87⟩,⟨Z1140,Z4730,Z1140,Z1140⟩,⟨(R u101 Z1997 101),Z6172,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2974 121),Z7310,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4240,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1388 91),Z5148,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2265 108),(R (R Z6701 u55 55) u119 119),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7761 u55 55) u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R Z640 u5 5),Z4432,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1542,(R Z5447 u22 22),Z1542,Z1542⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6898,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3489⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4590,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨(R u116 Z2699 116),Z7087,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3713⟩⟩,⟨⟨⟨Z149,Z4122,Z149,Z149⟩,⟨(R u88 Z1240 88),(R Z4959 u22 22),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u121 Z2093 121),Z6250,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7389,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z481,Z4284,Z481,Z481⟩,⟨Z1420,Z5177,Z1420,Z1420⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6743,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3280,(R Z7811 u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z683 16),Z4468,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1565 27),(R Z5479 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u52 52),(R (R Z6930 u55 55) u119 119),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3540⟩,⟨⟨Z927,Z4624,Z927,Z927⟩,⟨(R u116 Z1856 116),Z5966,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2790,Z7142,Z2790,Z2790⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3791,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z4636,Z933,Z933⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5994,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2801,(R Z7151 u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z166 u8 8),(R Z4130 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1245 88),Z5057,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6282,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7397 u55 55) u119 119) u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z488,Z4300,Z488,Z488⟩,⟨(R u91 Z1425 91),Z5190,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z6750,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3317,(R Z7847 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u110 Z704 110),Z4488,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1584 91),(R Z5490 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z6951,Z2573,Z2573⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z4670,Z1003,Z1003⟩,⟨(R u101 Z1897 101),Z6062,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2925 57),Z7210,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4166,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1324,(R Z5088 u22 22),Z1324,Z1324⟩,⟨(R u110 Z2161 110),Z6550,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z3149 121),(R (R Z7544 u55 55) u119 119),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z534,(R Z4342 u22 22),Z534,Z534⟩,⟨(R Z1499 u85 85),(R Z5317 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 Z2381 110),Z6829,(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3375⟩,⟨⟨Z739,Z4530,Z739,Z739⟩,⟨Z1659,Z5604,Z1659,Z1659⟩,⟨(R u116 Z2623 116),(R (R Z7014 u55 55) u119 119),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4708,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1958,Z6106,Z1958,Z1958⟩,⟨Z2946,(R Z7264 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z383 72),Z4207,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1368 27),Z5120,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2254 108),(R Z6600 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u110 Z3204 110),(R (R Z7725 u55 55) u119 119),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z605,Z4396,Z605,Z605⟩,⟨Z1530,(R Z5431 u22 22),Z1530,Z1530⟩,⟨Z2432,(R Z6862 u128 128),Z2432,Z2432⟩,Z3433⟩,⟨⟨(R u16 Z790 16),Z4564,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1763,Z5725,Z1763,Z1763⟩,⟨(R u116 Z2687 116),Z7054,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1162 21),Z4908,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6198,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),Z7350,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4252,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z5161,Z1394,Z1394⟩,⟨(R u108 Z2270 108),(R (R (R Z6711 u55 55) u119 119) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3269,Z7773,Z3269,Z3269⟩⟩,⟨⟨Z668,Z4444,Z668,Z668⟩,⟨Z1547,(R Z5454 u22 22),Z1547,Z1547⟩,⟨(R u121 Z2516 121),Z6909,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3509⟩,⟨⟨Z883,Z4602,Z883,Z883⟩,⟨(R (R Z1843 u44 44) u52 52),Z5847,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u101 Z2732 101),Z7118,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4646,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),(R (R Z6021 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2805,(R (R Z7170 u55 55) u119 119),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z178 72),Z4138,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1254,Z5063,Z1254,Z1254⟩,⟨(R Z2142 u46 46),Z6362,(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨Z3105,(R (R Z7520 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z504,Z4308,Z504,Z504⟩,⟨(R u91 Z1430 91),(R Z5210 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 Z2365 110),(R Z6763 u128 128),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3326⟩,⟨⟨Z714,Z4504,Z714,Z714⟩,⟨(R u91 Z1592 91),(R Z5504 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2580 116),Z6982,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4678,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1902 101),Z6067,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2931 121),Z7239,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4174,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1344,(R Z5092 u22 22),Z1344,Z1344⟩,⟨(R Z2191 u44 44),(R (R Z6564 u55 55) u119 119),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3160,(R Z7560 u128 128),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z555 91),(R Z4354 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,(R Z5324 u22 22),Z1504,Z1504⟩,⟨Z2389,Z6839,Z2389,Z2389⟩,Z3382⟩,⟨⟨(R Z771 u80 80),Z4538,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5649,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2674 116),(R (R Z7034 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1132 88),Z4716,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1969 37),Z6149,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2951 57),(R Z7271 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4218,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u91 Z1380 91),Z5138,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2258 108),(R (R Z6624 u55 55) u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3233 u55 55),Z7738,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z612 u80 80),Z4412,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1534,(R Z5436 u22 22),Z1534,Z1534⟩,⟨Z2443,(R (R Z6881 u55 55) u119 119),Z2443,Z2443⟩,Z3446⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4576,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1789,Z5735,Z1789,Z1789⟩,⟨(R u116 Z2692 116),Z7063,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4915,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u72 Z2055 72),Z6224,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2998,(R (R Z7360 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z463,Z4264,Z463,Z463⟩,⟨(R u27 Z1398 27),Z5168,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2274 108),Z6722,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3273,(R (R Z7789 u55 55) u119 119),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z672 16),Z4454,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1551,(R Z5463 u22 22),Z1551,Z1551⟩,⟨Z2547,(R Z6916 u128 128),Z2547,Z2547⟩,Z3515⟩,⟨⟨(R Z906 u22 22),Z4610,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u108 Z1849 108),Z5870,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2754,(R (R Z7126 u55 55) u119 119),Z2754,Z2754⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z973 91),Z4654,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),(R Z6026 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R (R Z2884 u24 24) u52 52) u55 55),Z7178,(R (R (R Z2884 u24 24) u52 52) u55 55),(R (R (R Z2884 u24 24) u52 52) u55 55)⟩⟩,⟨⟨(R u72 Z185 72),Z4148,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5070,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2147 108),(R (R Z6396 u55 55) u119 119),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3123 57),Z7528,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z509,(R Z4320 u22 22),Z509,Z509⟩,⟨(R u21 Z1467 21),(R Z5216 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u110 Z2371 110),(R (R Z6777 u55 55) u119 119),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3341⟩,⟨⟨(R Z718 u80 80),Z4514,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,(R Z5508 u22 22),Z1606,Z1606⟩,⟨Z2584,Z6996,Z2584,Z2584⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u88 Z1022 88) 116),Z4688,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z6093 u55 55) u119 119),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2936 121),Z7248,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4184,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1352,(R Z5096 u22 22),Z1352,Z1352⟩,⟨(R u108 Z2197 108),Z6584,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3181 u46 46),Z7688,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4362 u22 22),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1512,Z5356,Z1512,Z1512⟩,⟨Z2406,(R Z6847 u128 128),Z2406,Z2406⟩,Z3388⟩,⟨⟨(R Z775 u80 80),Z4546,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1726,Z5704,Z1726,Z1726⟩,⟨(R u116 Z2679 116),Z7039,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1136 88),Z4724,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1986 101),(R (R Z6163 u55 55) u119 119),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2955 57),(R (R Z7290 u55 55) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4228,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1384 91),Z5142,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2262 108),(R (R Z6681 u55 55) u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z7746 u55 55) u119 119),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z628,Z4426,Z628,Z628⟩,⟨Z1539,(R Z5444 u22 22),Z1539,Z1539⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6887,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3471⟩,⟨⟨Z830,Z4584,Z830,Z830⟩,⟨Z1814,Z5749,Z1814,Z1814⟩,⟨(R u116 Z2696 116),Z7084,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R Z4953 u22 22),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u57 Z2070 57),Z6237,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7374,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z475,Z4278,Z475,Z475⟩,⟨(R u27 Z1402 27),Z5174,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),(R Z6730 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3277,(R (R (R Z7796 u55 55) u119 119) u128 128),Z3277,Z3277⟩⟩,⟨⟨Z677,Z4462,Z677,Z677⟩,⟨(R u27 Z1558 27),(R Z5472 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z6924,Z2560,Z2560⟩,Z3524⟩,⟨⟨Z918,Z4618,Z918,Z918⟩,⟨(R u108 Z1853 108),Z5954,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7135 u55 55) u119 119),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),Z4662,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),Z6032,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 (R u88 Z2904 88) 116),(R (R Z7186 u55 55) u119 119),(R u116 (R u88 Z2904 88) 116),(R u116 (R u88 Z2904 88) 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4158,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5077,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6514,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z3137 121),Z7536,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4332 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),Z5261,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 Z2377 110),Z6801,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3355⟩,⟨⟨(R u16 Z729 16),Z4522,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1628 u24 24),Z5598,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z7006,Z2594,Z2594⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1031 116),Z4696,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1938 101),(R Z6098 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2941 121),(R Z7256 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4194 u22 22),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1357,(R Z5101 u22 22),Z1357,Z1357⟩,⟨Z2222,(R (R Z6593 u55 55) u119 119),Z2222,Z2222⟩,⟨(R u110 Z3194 110),(R (R Z7703 u55 55) u119 119),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u16 Z582 16),Z4370,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1524 u22 22),Z5399,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2427,(R Z6855 u128 128),Z2427,Z2427⟩,Z3415⟩,⟨⟨(R u16 Z783 16),Z4554,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1759,Z5714,Z1759,Z1759⟩,⟨(R u116 Z2683 116),Z7048,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3663⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨(R u101 Z1999 101),Z6178,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2975 121),Z7315,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4242,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1389 91),Z5150,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2266 108),(R (R Z6703 u55 55) u119 119),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3265,(R Z7762 u128 128),Z3265,Z3265⟩⟩,⟨⟨(R Z642 u5 5),Z4434,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1543,(R Z5450 u22 22),Z1543,Z1543⟩,⟨Z2488,(R (R Z6899 u55 55) u119 119),Z2488,Z2488⟩,Z3491⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4592,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1819,Z5768,Z1819,Z1819⟩,⟨Z2700,Z7090,Z2700,Z2700⟩,Z3715⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4980,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2112,Z6254,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7390 u55 55) u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z482,Z4286,Z482,Z482⟩,⟨(R u91 Z1421 91),Z5179,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6745,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3281,(R (R Z7815 u55 55) u119 119),Z3281,Z3281⟩⟩,⟨⟨(R u16 Z685 16),Z4472,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1566 27),(R Z5480 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2567 u52 52),(R Z6931 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3564⟩,⟨⟨Z929,Z4626,Z929,Z929⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨Z2792,(R (R Z7143 u55 55) u119 119),Z2792,Z2792⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z4638,Z934,Z934⟩,⟨(R u108 Z1862 108),Z6010,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2802,Z7164,Z2802,Z2802⟩⟩,⟨⟨(R Z167 u8 8),(R Z4132 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5058 u22 22),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R (R Z2139 u44 44) u46 46),(R (R Z6285 u55 55) u119 119),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7512,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z497,Z4302,Z497,Z497⟩,⟨(R u91 Z1426 91),Z5191,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z6755,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3319,(R (R (R Z7848 u55 55) u119 119) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨(R u91 Z1585 91),(R Z5491 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z6956,Z2574,Z2574⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4672,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1898 101),Z6064,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),Z7212,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4168,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1329,(R Z5089 u22 22),Z1329,Z1329⟩,⟨(R u110 Z2162 110),Z6558,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z3150 121),(R Z7545 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4344 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,(R Z5318 u22 22),Z1500,Z1500⟩,⟨Z2382,Z6830,Z2382,Z2382⟩,Z3376⟩,⟨⟨Z761,Z4532,Z761,Z761⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5605,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2624 116),Z7028,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4710,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1959 37),Z6107,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4210,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u27 Z1377 27),Z5123,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2255 108),(R (R Z6621 u55 55) u119 119),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3206 u128 128),(R (R Z7730 u55 55) u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 Z606 108),Z4406,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1531,(R Z5432 u22 22),Z1531,Z1531⟩,⟨Z2433,Z6875,Z2433,Z2433⟩,Z3437⟩,⟨⟨(R u16 Z793 16),Z4568,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1773,Z5728,Z1773,Z1773⟩,⟨(R u116 Z2688 116),Z7057,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4098,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1173 u24 24) u55 55),Z4910,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6214,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7351 u55 55) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4254 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5162,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2271 108),(R (R (R Z6712 u55 55) u119 119) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3270,(R (R Z7774 u55 55) u119 119),Z3270,Z3270⟩⟩,⟨⟨Z669,Z4446,Z669,Z669⟩,⟨Z1548,(R Z5457 u22 22),Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z6912,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3510⟩,⟨⟨Z885,Z4604,Z885,Z885⟩,⟨(R (R Z1844 u44 44) u52 52),Z5849,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u101 Z2734 101),Z7119,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),(R (R Z6022 u55 55) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2859,(R Z7171 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z179 72),Z4140,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5065,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6366,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z3106 57),Z7522,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z506,Z4310,Z506,Z506⟩,⟨Z1446,(R Z5212 u22 22),Z1446,Z1446⟩,⟨(R u110 Z2367 110),Z6770,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3331⟩,⟨⟨(R u110 Z715 110),Z4508,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1596 91),(R Z5505 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2581 116),Z6989,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4680,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u101 Z1903 101),Z6082,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2933 121),Z7243,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z298,Z4176,Z298,Z298⟩,⟨Z1347,(R Z5093 u22 22),Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R Z6566 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3169,(R (R Z7564 u55 55) u119 119),Z3169,Z3169⟩⟩,⟨⟨(R u91 Z557 91),(R Z4356 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1506,(R Z5325 u22 22),Z1506,Z1506⟩,⟨Z2392,Z6843,Z2392,Z2392⟩,Z3384⟩,⟨⟨(R Z772 u80 80),Z4540,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5656,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2675 116),(R Z7035 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1133 88),Z4718,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1971 37),Z6151,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2952 57),Z7284,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z392 72),Z4220,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1381 91),Z5139,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2259 108),(R Z6626 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3234,(R (R Z7739 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨Z1535,(R Z5437 u22 22),Z1535,Z1535⟩,⟨(R u16 Z2444 16),(R Z6882 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3447⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4578,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1799,Z5737,Z1799,Z1799⟩,⟨(R u116 Z2693 116),Z7065,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4918,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u72 Z2056 72),(R (R Z6225 u55 55) u119 119),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7361 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z469,Z4270,Z469,Z469⟩,⟨(R u27 Z1399 27),Z5169,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2275 108),Z6723,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3274,(R Z7790 u128 128),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z673 16),Z4456,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1552,(R Z5465 u22 22),Z1552,Z1552⟩,⟨Z2548,Z6918,Z2548,Z2548⟩,Z3517⟩,⟨⟨(R Z908 u22 22),Z4612,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u116 Z1850 116),Z5871,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2764,Z7128,Z2764,Z2764⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z4656,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),(R Z6027 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2897 116),Z7180,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u72 Z186 72),Z4150,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5072,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2150 110),Z6494,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z3124 57),(R (R Z7529 u55 55) u119 119),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z510,(R Z4324 u22 22),Z510,Z510⟩,⟨Z1470,(R Z5218 u22 22),Z1470,Z1470⟩,⟨(R u110 Z2374 110),(R Z6778 u128 128),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3351⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R u16 Z1618 16),Z5535,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2585,Z6998,Z2585,Z2585⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),Z4690,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1934 101),(R (R Z6094 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2938 121),Z7252,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4186,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1354,(R Z5098 u22 22),Z1354,Z1354⟩,⟨(R u108 Z2198 108),Z6589,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3183 u46 46),Z7694,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4364 u22 22),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1513,Z5366,Z1513,Z1513⟩,⟨Z2414,Z6851,Z2414,Z2414⟩,Z3390⟩,⟨⟨(R u16 Z778 16),Z4548,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1734 u38 38),Z5708,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2680 116),Z7042,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),Z4726,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z1988 101),(R (R Z6164 u55 55) u119 119),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2956 57),(R Z7291 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z406,Z4232,Z406,Z406⟩,⟨(R u91 Z1385 91),Z5144,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2263 108),(R (R Z6682 u55 55) u119 119),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7747 u128 128),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z637,Z4428,Z637,Z637⟩,⟨Z1540,(R Z5445 u22 22),Z1540,Z1540⟩,⟨(R u110 Z2463 110),Z6892,(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3472⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4586,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1815,Z5750,Z1815,Z1815⟩,⟨(R u116 Z2697 116),Z7085,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,⟨(R u88 Z1238 88),(R Z4954 u22 22),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u57 Z2076 57),Z6238,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7375 u55 55) u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z478,Z4280,Z478,Z478⟩,⟨(R u27 Z1403 27),Z5175,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6734,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3278,Z7809,Z3278,Z3278⟩⟩,⟨⟨Z679,Z4464,Z679,Z679⟩,⟨(R u27 Z1559 27),(R Z5473 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,Z6927,Z2561,Z2561⟩,Z3538⟩,⟨⟨Z920,Z4620,Z920,Z920⟩,⟨(R u116 Z1854 116),Z5958,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7136 u128 128),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4664,Z985,Z985⟩,⟨(R u101 Z1894 101),Z6034,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2916 57),(R Z7187 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4160,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1307,Z5080,Z1307,Z1307⟩,⟨(R u108 Z2157 108),(R (R Z6525 u55 55) u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),(R (R Z7537 u55 55) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4334 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),Z5265,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2378 110),Z6803,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3359⟩,⟨⟨(R u16 Z731 16),Z4524,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u88 Z1634 88),Z5599,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z7007 u55 55) u119 119),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z4700,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6100 u128 128),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2943 121),Z7260,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z352,(R Z4196 u22 22),Z352,Z352⟩,⟨Z1358,Z5102,Z1358,Z1358⟩,⟨(R u108 Z2250 108),(R (R Z6594 u55 55) u119 119),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u110 Z3201 110),Z7709,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z589 u44 44),Z4378,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1525 u22 22),Z5402,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2429,Z6858,Z2429,Z2429⟩,Z3417⟩,⟨⟨(R u16 Z784 16),Z4556,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1760,Z5716,Z1760,Z1760⟩,⟨(R u116 Z2684 116),Z7050,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1146 u85 85),Z4904,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2011,Z6190,Z2011,Z2011⟩,⟨(R u121 Z2976 121),(R (R Z7318 u55 55) u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4244,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1390 91),Z5154,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2267 108),(R Z6705 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3266,(R (R Z7766 u55 55) u119 119),Z3266,Z3266⟩⟩,⟨⟨(R Z643 u5 5),Z4436,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1544,(R Z5451 u22 22),Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R Z6900 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3495⟩,⟨⟨(R u65 Z859 65),Z4596,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1822,Z5771,Z1822,Z1822⟩,⟨(R u37 Z2706 37),Z7092,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4124,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1242 88),Z5003,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2117,Z6256,Z2117,Z2117⟩,⟨Z3052,(R Z7391 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z483,Z4288,Z483,Z483⟩,⟨(R u91 Z1422 91),Z5180,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z6746 u55 55) u119 119),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3282,(R Z7816 u128 128),Z3282,Z3282⟩⟩,⟨⟨Z688,Z4476,Z688,Z688⟩,⟨(R u27 Z1570 27),(R Z5485 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2568 116),Z6948,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3568⟩,⟨⟨Z930,Z4628,Z930,Z930⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5986,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2794,(R Z7144 u128 128),Z2794,Z2794⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27294 ok27294)
