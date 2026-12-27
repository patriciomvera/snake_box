import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 140750776959046) (lf 57349)) (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 9371729701549977747484) (lf 13490512009) (lf 13490512009)) (node (lf 16040943847) (lf 13288529990) (lf 16040943847) (lf 16040943847))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 1450033) (lf 1144024265844047944) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248573974) (lf 7379562412976084877352) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658034745) (lf 1062924286098538504) (lf 8658034745) (lf 8658034745))) (node (node (lf 10671546503) (lf 1035911486507892760) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 864776900026302492) (lf 8120705081) (lf 8120705081)) (node (lf 123709890977949) (lf 1144039658134208556) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138711704186634747998) (lf 792723697592205326) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52228882915343) (lf 107213658357800) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 1135012668878323776) (lf 4362592315) (lf 4362592315)) (node (lf 134156258156770) (lf 9127223304) (lf 134156258156770) (lf 134156258156770)) (node (lf 3260685) (lf 9445795899922336022554) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3490133) (lf 1062958370958999622) (lf 1204359)) (node (lf 828759099802173576) (lf 878307492936286266) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794243) (lf 9371909845535072895004) (lf 1794243) (lf 1794243)) (node (lf 140753462198448) (lf 17181892736) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 147336437276676) (lf 107212988088350) (lf 147336437276676) (lf 147336437276676)) (node (lf 11879653521) (lf 1008923977362178134) (lf 11879653521) (lf 11879653521)) (node (lf 14430052505) (lf 8486529186987256873000) (lf 14430052505) (lf 14430052505)) (node (lf 16980598971) (lf 8117261023746805940236) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426366930962) (lf 878304192388087836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178124558541550665754) (lf 1026907586123563038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 8412616119798322495546) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841345) (lf 655374) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4362313753) (lf 1026913083346157608) (lf 4362313753) (lf 4362313753)) (node (lf 12819226783) (lf 1026943870007279712) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 135799081926668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293467) (lf 130852890460196) (lf 3293467) (lf 3293467)))) (node (node (node (lf 303109) (lf 3277151) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 1144021520219095098) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 810734797835304990) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 8117197971152999383048) (lf 1859763) (lf 1859763))) (node (node (lf 97316510998665) (lf 116561319952468) (lf 97316510998665) (lf 97316510998665)) (node (lf 103916265447589) (lf 1135030264486920288) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867253129368) (lf 954865381221548076) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727329366109) (lf 8191147079233580695564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241361947) (lf 1134992877333479452) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 98965710602284) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 9371909869724328706120) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969569) (lf 8707601877799440515098) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894308389) (lf 109964249595948) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 6862900449926877265948) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315742819) (lf 974862) (lf 7315742819) (lf 7315742819)) (node (lf 3244331) (lf 108863462883376) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 1144019867797536832) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 9298275992726942973982) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 738665111048454152) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704458245) (lf 711652313336627224) (lf 5704458245) (lf 5704458245)) (node (lf 1466535) (lf 1144040762276560998) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 1144024264971190316) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719037) (lf 9445624755439914237964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 963857191004717086) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 1116988374764159022) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 9298185950421209350228) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227907) (lf 120956614574106) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682362613922) (lf 878307492130979886) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98530627489893313900199942) (lf 9150341751067296202780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441399517228) (lf 846775147242684452) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3359031) (lf 8781641067768174051376) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286727) (lf 3162443) (lf 15972810832) (lf 286727)) (node (lf 2751766537) (lf 1008913530995081268) (lf 2751766537) (lf 2751766537)) (node (lf 745539) (lf 9150422815860589019164) (lf 745539) (lf 745539)) (node (lf 16040911023) (lf 974928) (lf 16040911023) (lf 16040911023))) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 1008922877850550356) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038103) (lf 8265042157312772997160) (lf 14967038103) (lf 14967038103)) (node (lf 17249018041) (lf 8781713103371979554824) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 1134990678310223896) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1026906486611935260) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 8265006131814288850990) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 11811553294) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 104464276209814) (lf 878300894658461736) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341807) (lf 1035937875122503752) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 990890333439754248) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211535) (lf 8117360116132747804708) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3424599) (lf 999920069864292432) (lf 1335435)) (node (lf 7181033517) (lf 963872584167505978) (lf 7181033517) (lf 7181033517)) (node (lf 1925259) (lf 8486529180390187106332) (lf 1925259) (lf 1925259)) (node (lf 111830139851395718072385586) (lf 999907980940656710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479126669) (lf 13087408172) (lf 112710479126669) (lf 112710479126669)) (node (lf 434227) (lf 1035945575126450262) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 9150620980841263448104) (lf 15101239449) (lf 15101239449)) (node (lf 16846250171) (lf 6936714439023520940044) (lf 16846250171) (lf 16846250171))) (node (node (lf 6862900449933387776138) (lf 900827138327379996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 92368640770088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 8265042170506912530496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 15972810766) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1297089471254331416) (lf 1116985075893731368) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592317) (lf 1144037460319125600) (lf 4362592317) (lf 4362592317)) (node (lf 8121016393) (lf 1112510063635562508) (lf 8121016393) (lf 8121016393)) (node (lf 3211553) (lf 8707755005684329529380) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 954870336271843392) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 954849988058644510) (lf 14966972615) (lf 14966972615)) (node (lf 8121131109) (lf 9126920200) (lf 8121131109) (lf 8121131109))) (node (node (lf 11812348044) (lf 125353990381668) (lf 11812348044) (lf 11812348044)) (node (lf 1098981675520925874) (lf 1035953271707844708) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869907) (lf 900825483422728236) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658288700) (lf 7305757406889440149516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 237581) (lf 756691608145297438) (lf 237581) (lf 237581)) (node (lf 35738221977645) (lf 116557896908844) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338141) (lf 9371954905720602493000) (lf 6510338141) (lf 6510338141)) (node (lf 141304358772929) (lf 8117360110635189665818) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274378863047984037892) (lf 125353654517804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8412426952121298173980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876643) (lf 122057803939854) (lf 876643) (lf 876643)) (node (lf 3440943) (lf 129754184122416) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719375) (lf 963880280748900424) (lf 3288719375) (lf 3288719375)) (node (lf 14430134419) (lf 954855485616783400) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 103363220307976) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981046451145162756) (lf 107212584615960) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 2023615) (lf 1144050657881211000) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 1135023662652096556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 1071933684510752780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120958896808090) (lf 1008913529518686238) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100906021021) (lf 1135006071808557108) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 9298276029010826690656) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 140747824168986) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682362613892) (lf 1035923581135798318) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118210990497927) (lf 837755296490553372) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 98417297195044) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 12617121852) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 130856648556636) (lf 548899)) (node (lf 92919941079177) (lf 1035935128759353396) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 8412616103305648078876) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 16577708126) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7379382255801213173892) (lf 3211649) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751783081) (lf 1035944475614822484) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255893) (lf 9298059825442386935848) (lf 15101255893) (lf 15101255893)) (node (lf 8389615723) (lf 891789696731037708) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893321) (lf 878288799225069596) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 1144000076923781148) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 9298167915131978907694) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140203773386943) (lf 1062946276330831886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122058542669974) (lf 900812293779554344) (lf 122058542669974) (lf 122058542669974)) (node (lf 8523341855) (lf 1008922874427998292) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 98415686041612) (lf 7449927751) (lf 7449927751)) (node (lf 3326223) (lf 7305757420083579682852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3178845) (lf 1062971565098647632) (lf 1597603)) (node (lf 1342104577880981538) (lf 1026922978950807610) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15906480269) (lf 9150620974244193681436) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 1112511168515915868) (lf 2007251) (lf 2007251))) (node (node (lf 918820095555379338) (lf 98965711314996) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482931) (lf 1144031966183538774) (lf 1482931) (lf 1482931)) (node (lf 16711950537) (lf 954858784151683116) (lf 16711950537) (lf 16711950537)) (node (lf 70926889607277) (lf 8117306059743079727116) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8043618172539877081226) (lf 1008892087766876188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 954855489643642920) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862863) (lf 9298167925027583557696) (lf 140202833862863) (lf 140202833862863)) (node (lf 14167680482238421467232) (lf 122052099571726) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 303139) (lf 1144006673658003496) (lf 303139) (lf 303139)) (node (lf 8657575997) (lf 1117019161089736806) (lf 8657575997) (lf 8657575997)) (node (lf 8120999977) (lf 1062947927746248716) (lf 8120999977) (lf 8120999977)) (node (lf 3195173) (lf 1071946878650286116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 1026926277485690944) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076936) (lf 1116979577059901470) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566549) (lf 693629114774667272) (lf 8389566549) (lf 8389566549))) (node (node (lf 221203) (lf 136349106659448) (lf 221203) (lf 221203)) (node (lf 516119) (lf 1135032463510175844) (lf 516119) (lf 516119)) (node (lf 6107586587) (lf 1116998268757737516) (lf 6107586587) (lf 6107586587)) (node (lf 141304224768237) (lf 120955675049996) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361933) (lf 878300893987373086) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311917) (lf 126453501706284) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313297) (lf 9371972920119112007752) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050817) (lf 9445525683944693301274) (lf 17249050817) (lf 17249050817))) (node (node (lf 99517145063587) (lf 136348770959404) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 6420223628153316507676) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 806234503587856410) (lf 16846266603) (lf 16846266603)) (node (lf 3260721) (lf 8117459201921619902512) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449468943) (lf 1026930675532202056) (lf 7449468943) (lf 7449468943)) (node (lf 6241820755) (lf 1134999473395957800) (lf 6241820755) (lf 6241820755)) (node (lf 1040503) (lf 122054918258696) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1026904287588679704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 1144031961552699436) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 9445723834631716569100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 1035935127282958366) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 1035930178541109306) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 9298276031209849946212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211529) (lf 999883785980477466) (lf 3211529) (lf 3211529))) (node (node (lf 3154436131) (lf 1135014320159031342) (lf 3154436131) (lf 3154436131)) (node (lf 8486430125394151096454) (lf 1026906483658686492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598604) (lf 1112510066051481648) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522875) (lf 130854501072956) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 140752387571806) (lf 1204357)) (node (lf 101716705222793) (lf 1135014320561684532) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695939) (lf 9371846795140289593372) (lf 1695939) (lf 1695939)) (node (lf 17248936113) (lf 16577822828) (lf 17248936113) (lf 17248936113))) (node (node (lf 7379454317793767399556) (lf 107212585435160) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953460911) (lf 1135023667417153620) (lf 12953460911) (lf 12953460911)) (node (lf 15101255881) (lf 8412724196293774934056) (lf 15101255881) (lf 15101255881)) (node (lf 8523833403) (lf 6936669403027247153164) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 783712106397941788) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 837756401773658142) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 9298023803242437673012) (lf 1826911) (lf 1826911)) (node (lf 9445881518900173848766) (lf 891816085010481166) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6509813789) (lf 963862688562855976) (lf 6509813789) (lf 6509813789)) (node (lf 17114341567) (lf 1144030863249358932) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846534) (lf 846775145632071692) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162395) (lf 11006509092) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73733) (lf 3293533) (lf 8781650099156684619868) (lf 73733)) (node (lf 1342130966965370914) (lf 1116999922454822970) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 756691601769955358) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 6051162634893771505672) (lf 2023635) (lf 2023635))) (node (node (lf 1216014782356905990) (lf 105562781081664) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1482805) (lf 1035951072684589152) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 837768490630152236) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889558125) (lf 96766418878476) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4093878299) (lf 1035913685531148316) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 1116985076229275688) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 9372081002112122585152) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249067261) (lf 90170288537626) (lf 17249067261) (lf 17249067261))) (node (node (lf 1017911383462019235) (lf 107214866432044) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241712) (lf 1144050654458658936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1621361843396739112) (lf 96760446189582) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3375401) (lf 8781650068370359042084) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 1116998270033264704) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580936) (lf 8264979101420431556638) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980582645) (lf 6493992579054663139336) (lf 16980582645) (lf 16980582645))) (node (node (lf 945853788618670227) (lf 138551552508028) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515687) (lf 1117019164512288870) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 1008916274136809516) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 140746884644876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6241624093) (lf 878307491057238046) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 837765197866680366) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321437) (lf 9372062992111659581512) (lf 15101321437) (lf 15101321437)) (node (lf 17248821441) (lf 8191201130125690634266) (lf 17248821441) (lf 17248821441))) (node (node (lf 125906229469349) (lf 139647305891884) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7822176177757792567324) (lf 1630279) (lf 1630279)) (node (lf 59930565189677) (lf 990890334647713818) (lf 59930565189677) (lf 59930565189677)) (node (lf 3391797) (lf 1062946276331094064) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 130853696299174) (lf 1117002668079775816) (lf 130853696299174) (lf 130853696299174)) (node (lf 16443482325) (lf 7379535391378320605224) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 891787498379329544) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 963853892469833752) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 756690508969213980) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 1135030259721961516) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 792718200033984526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6375596059) (lf 1135014319085289502) (lf 6375596059) (lf 6375596059)) (node (lf 1135012671898730652) (lf 1008911879311720512) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 98415417606152) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 8191345245313766752282) (lf 3326217) (lf 3326217))) (node (node (lf 15503515811) (lf 878307492533633076) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 1144000075715149852) (lf 5436416071) (lf 5436416071)) (node (lf 13503584176538450182222) (lf 999902483382517820) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3375425) (lf 120959567364166) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 14764703824) (lf 155653)) (node (lf 26940786647049) (lf 963869285632622644) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490503816) (lf 8264952078723155656732) (lf 13490503816) (lf 13490503816)) (node (lf 17114718443) (lf 16577511494) (lf 17114718443) (lf 17114718443))) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189365801) (lf 1144024269602144328) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038163) (lf 8265006128515753967656) (lf 14967038163) (lf 14967038163)) (node (lf 13872528070710259515448) (lf 1071931485487497224) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429708439) (lf 1035935126880305176) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 900805697045331996) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 1135043453861691436) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711704186634747966) (lf 11006148622) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572064459407374) (lf 783718703467708456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 1144019868133081152) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 12013600776) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293453) (lf 96768029491236) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3539285) (lf 1153030364848586822) (lf 1335431)) (node (lf 828759099802157192) (lf 900822189384204346) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925315) (lf 8412724189696705167388) (lf 1925315) (lf 1925315)) (node (lf 17181819056) (lf 108863664291910) (lf 17181819056) (lf 17181819056))) (node (node (lf 147337511018500) (lf 92368641548328) (lf 147337511018500) (lf 147337511018500)) (node (lf 12953460881) (lf 1026938372113596502) (lf 12953460881) (lf 12953460881)) (node (lf 16711868569) (lf 9150611973642008690728) (lf 16711868569) (lf 16711868569)) (node (lf 17114816747) (lf 8191048000041778364428) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426501148690) (lf 864776899690758172) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105016045559963) (lf 1116979578671136798) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 9150485882748046737466) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 14764703758) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6509797401) (lf 1026927928699289640) (lf 6509797401) (lf 6509797401)) (node (lf 17114325167) (lf 1035951069262037088) (lf 17114325167) (lf 17114325167)) (node (lf 8121016421) (lf 990868890009886732) (lf 8121016421) (lf 8121016421)) (node (lf 3326235) (lf 140748495257636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3293535) (lf 9463472261) (lf 9463472261)) (node (lf 4094009381) (lf 900825487919087680) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 837756396002181150) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 693629111150690312) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 96766755176584) (lf 117660831580246) (lf 96766755176584) (lf 96766755176584)) (node (lf 134702859460773) (lf 1144037459983581280) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117015867118911640) (lf 1116994970222805036) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727329366077) (lf 8707655913298387664908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 102264245534764) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 8412724213885960978504) (lf 1843297) (lf 1843297)) (node (lf 141304358969537) (lf 96767358402586) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528894341157) (lf 123154631229484) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 7379409283991684235292) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255283307) (lf 108863664209934) (lf 8255283307) (lf 8255283307)) (node (lf 3260715) (lf 11811815472) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 837761893560320040) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 96766150443016) (lf 16980549845) (lf 16980549845))) (node (node (lf 5704687641) (lf 756688309610414104) (lf 5704687641) (lf 5704687641)) (node (lf 1466519) (lf 1135043454868357240) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 963886874261880876) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 990868890010124300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730829) (lf 963877533244899358) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 1135002773273673774) (lf 139101174472891) (lf 139101174472891)) (node (lf 1859683) (lf 9298276022413756923988) (lf 1859683) (lf 1859683)) (node (lf 3293443) (lf 122056126218266) (lf 3293443) (lf 3293443))) (node (node (lf 1026913085091496068) (lf 900827139535339566) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 9297915703657241051164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 12013830180) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408183) (lf 8707863098672456384560) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 17180917840) (lf 548871)) (node (lf 3288670217) (lf 1026919680415924276) (lf 3288670217) (lf 3288670217)) (node (lf 876635) (lf 9371783744745506291740) (lf 876635) (lf 876635)) (node (lf 17114718415) (lf 2023504) (lf 17114718415) (lf 17114718415))) (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369121227842879528) (lf 1026937272601968724) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430036119) (lf 8412616109902717845544) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284664) (lf 9445795890026731372552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 204823) (lf 1134990677303123992) (lf 204823) (lf 204823)) (node (lf 12416622761) (lf 1035913685866692636) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 8265042160611307880494) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 891809487940616206) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122056462254230) (lf 837761898996252712) (lf 122056462254230) (lf 122056462254230)) (node (lf 4228341791) (lf 1117002668415320136) (lf 4228341791) (lf 4228341791)) (node (lf 134156258156708) (lf 999897532694511624) (lf 134156258156708) (lf 134156258156708)) (node (lf 3244303) (lf 8191147092427720228900) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1062970465587003472) (lf 1597579)) (node (lf 7181131821) (lf 963877535123947578) (lf 7181131821) (lf 7181131821)) (node (lf 8634058124478226382986) (lf 9150611967044938924060) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023669) (lf 1071965574978715718) (lf 2023669) (lf 2023669))) (node (node (lf 702640716170477700) (lf 95667176431662) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 483379) (lf 1117010364661170262) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 9298275998224501112872) (lf 16711852233) (lf 16711852233)) (node (lf 16846119099) (lf 90169349013516) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043492070650799079562) (lf 954848892238331932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 783718703803252776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424395685918) (lf 9371846814931498893376) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889590849) (lf 17180917774) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297089473536049180) (lf 1116999921246863400) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362575929) (lf 1117018061578109028) (lf 4362575929) (lf 4362575929)) (node (lf 8121016361) (lf 999876089398845452) (lf 8121016361) (lf 8121016361)) (node (lf 3277089) (lf 990882084149657636) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 963875882702389312) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 963857187447603230) (lf 16040714439) (lf 16040714439)) (node (lf 8121131093) (lf 1062924286097997832) (lf 8121131093) (lf 8121131093))) (node (node (lf 11812348040) (lf 125357412974692) (lf 11812348040) (lf 11812348040)) (node (lf 1098979476296319140) (lf 1117018061242564708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255152219) (lf 1008911876090232876) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672121417788) (lf 8117414146134136815628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 499741) (lf 86870747086878) (lf 499741) (lf 499741)) (node (lf 35738221977629) (lf 117657408553004) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 8486529204579442917448) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249050873) (lf 8191147086930162090010) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274414891845003001860) (lf 125357412614188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151792) (lf 9150296715071022415900) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1007723) (lf 130853897093134) (lf 1007723) (lf 1007723)) (node (lf 3178801) (lf 130853695766576) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 963880284506996808) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1008898681950535720) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 108860778528776) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182981059645553180690) (lf 810731505138958360) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1368215) (lf 1144052853146370172) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 1144030862041055276) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 1152998479011381260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873420) (lf 1026907585788018718) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 954865385248292922) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772475619) (lf 9372063005305799114848) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 891797393983979546) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1116988374428614702) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 900805692213264412) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676941) (lf 999897534573559844) (lf 15906676941) (lf 15906676941)) (node (lf 3359035) (lf 120958896275516) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 140752253354076) (lf 9518817198302440767492)) (node (lf 97318121824393) (lf 1116991672963498036) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794253) (lf 8486403079600620503068) (lf 1794253) (lf 1794253)) (node (lf 9372022478413690945710) (lf 15838576691) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7379454313395251101828) (lf 3277185) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524493969) (lf 1117009265149542484) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150857) (lf 9371846801737359360040) (lf 14430150857) (lf 14430150857)) (node (lf 8389615707) (lf 999876089398542348) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393353) (lf 756690508633669660) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 756691608480841758) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 9371954891426951331886) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445881521099734106334) (lf 1071953475719790606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 900827139132686376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 1035944472192270420) (lf 12953575611) (lf 12953575611)) (node (lf 6912794663) (lf 806229005090111500) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 846766895268331556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3195229) (lf 1153043558988234832) (lf 7158066364012550996100)) (node (lf 1342130966160048162) (lf 1035930178205564986) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 129757137707148) (lf 9298194926834138529820) (lf 129757137707148) (lf 129757137707148)) (node (lf 2007219) (lf 1153042462899437660) (lf 2007219) (lf 2007219))) (node (node (lf 918820095354028164) (lf 107214464483380) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1532083) (lf 1026943869671735392) (lf 1532083) (lf 1532083)) (node (lf 15101141145) (lf 1008901980485435436) (lf 15101141145) (lf 15101141145)) (node (lf 70926889607261) (lf 8191093036038052151308) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 963862688898400296) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 9371954901322555981888) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680482238421270592) (lf 1062970465587003406) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 811043) (lf 1144021519011135528) (lf 811043) (lf 811043)) (node (lf 4362543153) (lf 1135033559599251558) (lf 4362543153) (lf 4362543153)) (node (lf 6778593321) (lf 1071955127001006092) (lf 6778593321) (lf 6778593321)) (node (lf 3227941) (lf 1153011673150914596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3260781) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 1026927930309902400) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 1144001175226777630) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566517) (lf 8191047997842755108872) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 136352529252472) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 1144039659006836836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 1135012667535654956) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768221) (lf 122055186694156) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241624093) (lf 837756401438113822) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 136349106503724) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 9150620998433449492552) (lf 6510321745) (lf 6510321745)) (node (lf 141304224555201) (lf 103364428267546) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125905424130211) (lf 136347495456812) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 6862945485923151052828) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 12013748250) (lf 16040943843) (lf 16040943843)) (node (lf 3309873) (lf 8191246178216592326704) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957943850287122137102) (lf 1026930679290298440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499029) (lf 1144006672784916520) (lf 7852499029) (lf 7852499029)) (node (lf 974951) (lf 129751499767816) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 900803497686532120) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1035911486843437080) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1026943867054456876) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 8707863078881247084556) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2080595991) (lf 1116979578335592478) (lf 2080595991) (lf 2080595991)) (node (lf 864795044787683484) (lf 1116994971833925690) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1062934181703188506) (lf 3227913) (lf 3227913))) (node (node (lf 6912598055) (lf 1144009972192886830) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 1035913683047645212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 12617932860) (lf 1957999) (lf 1957999)) (node (lf 3195197) (lf 140750105870396) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 130857722298476) (lf 1335429)) (node (lf 6789194545579406164104) (lf 1144013270727770164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794255) (lf 8412670146501176623132) (lf 1794255) (lf 1794255)) (node (lf 17248919729) (lf 15973376110) (lf 17248919729) (lf 17248919729))) (node (node (lf 1155211) (lf 85771571781660) (lf 1155211) (lf 1155211)) (node (lf 11879702673) (lf 1144030862913814612) (lf 11879702673) (lf 11879702673)) (node (lf 16711950551) (lf 9150593959243499175976) (lf 16711950551) (lf 16711950551)) (node (lf 17114833147) (lf 84671790792716) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404224882845128286226) (lf 810733704162213916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622809) (lf 864777999537930270) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 9371846808334429126708) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 990895278289027086) (lf 2105473) (lf 2105473))) (node (node (lf 4362330137) (lf 963877533915988008) (lf 4362330137) (lf 4362330137)) (node (lf 12819325103) (lf 1008923973939626070) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 12013633548) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195163) (lf 120957285662756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3342685) (lf 9445732885811436437596) (lf 2483101701)) (node (lf 3288703013) (lf 1135009370007896122) (lf 3288703013) (lf 3288703013)) (node (lf 5436465167) (lf 7379454321087469649950) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 6493884492663606050824) (lf 2056419) (lf 2056419))) (node (node (lf 1216014783430647814) (lf 107215269789760) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4094107701) (lf 1117015862219309152) (lf 4094107701) (lf 4094107701)) (node (lf 1008923978503880856) (lf 864790088797028396) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492573) (lf 7305703363693911605260) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241361947) (lf 1035935127148740636) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 1134999474738790440) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 8265096218100487585864) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002337) (lf 7305649328194964455450) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 105562444922924) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 1144052853481914492) (lf 106115691421873) (lf 106115691421873)) (node (lf 1621361843262521384) (lf 96765009592334) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3457321) (lf 9445795905419894161444) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1116999922857476160) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 8412616104405159706654) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 6936714436824497684488) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704458259) (lf 139647641542782) (lf 5704458259) (lf 5704458259)) (node (lf 1515671) (lf 1135033559263707238) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 1026930672914726956) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 891789697402585100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 900827138461597726) (lf 51131384569869) (lf 51131384569869)) (node (lf 95507501207548606221221916) (lf 900815592649981998) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490653) (lf 9372081006510169096264) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482770506747171569856) (lf 8707709964190497603610) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125905424130181) (lf 139651063988268) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 8264898035527627112476) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792429613) (lf 1112511164086730778) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424565) (lf 1071953475720052784) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635831471) (lf 1117002671837872200) (lf 130854635831471) (lf 130854635831471)) (node (lf 134155184283858) (lf 8412553059507934543912) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 9445624753240890982408) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 1008889888743620632) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 85771571003420) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 1144037459110920236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 10334978062) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2080563215) (lf 1144001176099864606) (lf 2080563215) (lf 2080563215)) (node (lf 1135011022429913244) (lf 1026926277821235264) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693605) (lf 74774776758280) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 8707854079378573721626) (lf 3178765) (lf 3178765))) (node (node (lf 15503581351) (lf 900818890849321012) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 7379481341585722294300) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 1112511166368432188) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408193) (lf 122059079008326) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 14898937936) (lf 286725)) (node (lf 3288670245) (lf 963877534721294388) (lf 3288670245) (lf 3288670245)) (node (lf 745551) (lf 8264979100320919928860) (lf 745551) (lf 745551)) (node (lf 17114718439) (lf 655411) (lf 17114718439) (lf 17114718439))) (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622125) (lf 963886877818667092) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134471) (lf 9150449844055423057960) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 8707863076682223829000) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 1116976279800709144) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 954848892573876252) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 1144050653250650156) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634616894) (lf 891802890870751246) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076311) (lf 878297596123529256) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592287) (lf 1008916277358231624) (lf 4362592287) (lf 4362592287)) (node (lf 129757741858980) (lf 9127780360) (lf 129757741858980) (lf 129757741858980)) (node (lf 3326221) (lf 7305703376888051138596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3359063) (lf 9445723866517553774662) (lf 1597575)) (node (lf 3154485283) (lf 900827140340645946) (lf 3154485283) (lf 3154485283)) (node (lf 1925339) (lf 9150593952646429409308) (lf 1925339) (lf 1925339)) (node (lf 17181802672) (lf 135802974240838) (lf 17181802672) (lf 17181802672))) (node (node (lf 147337511141389) (lf 107213659177000) (lf 147337511141389) (lf 147337511141389)) (node (lf 864788446912512144) (lf 1026938375871692886) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101239497) (lf 9298185926231953539112) (lf 15101239497) (lf 15101239497)) (node (lf 17114816731) (lf 9445426597056309575692) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 878307490923020316) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 1134993977180651550) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664186958) (lf 9371846811632964010042) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023808577) (lf 14898937870) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6510092317) (lf 1035920282600914984) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 1117015862554853472) (lf 17114325151) (lf 17114325151)) (node (lf 6913040457) (lf 990890333708189708) (lf 6913040457) (lf 6913040457)) (node (lf 3440927) (lf 891802891542118436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 900827140743299136) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 864777994169057310) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 738665108095483912) (lf 2007157) (lf 2007157))) (node (node (lf 9731932296) (lf 123154967126112) (lf 9731932296) (lf 9731932296)) (node (lf 846777897163571364) (lf 1144037463741677664) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 1135009369000722476) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 9445525676248111906828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 1144000076588236828) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 105562780467244) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 9150593976835685220424) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249067233) (lf 7305703371390492999706) (lf 17249067233) (lf 17249067233))) (node (node (lf 88253503491431971867082756) (lf 123151745310764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194305118384) (lf 7895918118056491204636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 893035) (lf 135802974158862) (lf 893035) (lf 893035)) (node (lf 3309867) (lf 120958090969136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 891803995751907463) (lf 3359091) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 3288719399) (lf 954873081494143048) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 864783491727196200) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 792708306576998408) (lf 16980549813) (lf 16980549813))) (node (node (lf 5704687645) (lf 878294296514854936) (lf 5704687645) (lf 5704687645)) (node (lf 1564839) (lf 1135043458626453624) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 1008922871206674476) (lf 14698569883) (lf 14698569883)) (node (lf 141304224653501) (lf 999876089399083020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103364630364300) (lf 1008893187278503966) (lf 103364630364300) (lf 103364630364300)) (node (lf 103916399665309) (lf 900818891184865332) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 9150612004428334268512) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 129752707727386) (lf 3318163) (lf 3318163))) (node (node (lf 8412526037914533249156) (lf 1008901983371526190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 9371702679952213475356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399468076) (lf 16577232932) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3424567) (lf 8781650074967428808752) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 122060555403356) (lf 286739)) (node (lf 3825541129) (lf 1026927929504596020) (lf 3825541129) (lf 3825541129)) (node (lf 1486246157188972610) (lf 7822320292945868685340) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17114718383) (lf 14765416540) (lf 17114718383) (lf 17114718383))) (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381430828) (lf 1026937276360065108) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 8486403086197690269736) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 738667307118739468) (lf 2056315) (lf 2056315))) (node (node (lf 204809) (lf 1135014318682636312) (lf 204809) (lf 204809)) (node (lf 12416622745) (lf 1116978479159509020) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 9371846805035894243374) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140204578824415) (lf 96762392346638) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552459926) (lf 864783496760524840) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 1135017066924834888) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1062947927477813256) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 8707655926492527198244) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3539287) (lf 1071977664975962192) (lf 1335443)) (node (lf 3959808035) (lf 1008908580441292858) (lf 3959808035) (lf 3959808035)) (node (lf 15906611405) (lf 9298185919634883772444) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 140754065293392) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 95667175841838) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 417827) (lf 1135024763170685014) (lf 417827) (lf 417827)) (node (lf 14295834777) (lf 9372080988917983051816) (lf 14295834777) (lf 14295834777)) (node (lf 9372081034554964132026) (lf 7305649320498383061004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539944263818) (lf 954870333855924252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150620029082) (lf 837761899331797032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 8412724209487914467392) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889394241) (lf 1153030364848504846) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1297089473536032792) (lf 1134999474403246120) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362575921) (lf 1135032460087623780) (lf 4362575921) (lf 4362575921)) (node (lf 6912811049) (lf 999897532962947084) (lf 6912811049) (lf 6912811049)) (node (lf 3293473) (lf 999889283538616356) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 1008911878976176192) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 1008893184392396830) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 6936669400828223897608) (lf 8121131061) (lf 8121131061))) (node (node (lf 96766755176584) (lf 126453502009446) (lf 96766755176584) (lf 96766755176584)) (node (lf 1098981675319574692) (lf 1117018065000661092) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869851) (lf 1026926274868150316) (lf 6241869851) (lf 6241869851)) (node (lf 114852565098911132447113276) (lf 108861046964236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 761885) (lf 107212987269150) (lf 761885) (lf 761885)) (node (lf 68723839311925) (lf 123154966773804) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 9150611991234194735176) (lf 6510338129) (lf 6510338129)) (node (lf 141304224751809) (lf 8707655920994969059354) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414894044026257412) (lf 126453166161964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119024) (lf 9371657643955939688476) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040960235) (lf 140749501890574) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 140749300564016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143286557491204) (lf 3375481) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 1008916277022687304) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 1026913080728453160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 9127460872) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645553180676) (lf 878300893584719896) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023591) (lf 1144052856904466556) (lf 2023591) (lf 2023591)) (node (lf 53332555817045) (lf 1008923970718318636) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 8191345237617185357836) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873420) (lf 1026927928028200990) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 1008908580776837178) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 9372081019704308629600) (lf 15504007331) (lf 15504007331)) (node (lf 3383707) (lf 9445624763136495632410) (lf 3383707) (lf 3383707))) (node (node (lf 3154452519) (lf 1116999921649516590) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 954848888547016732) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484301) (lf 1062947929356861476) (lf 16980484301) (lf 16980484301)) (node (lf 3391803) (lf 122058407919676) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 129757271130206) (lf 1106053)) (node (lf 97318121808009) (lf 1116999922052169780) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 9150485866255372320796) (lf 1925325) (lf 1925325)) (node (lf 17248936173) (lf 15839158380) (lf 17248936173) (lf 17248936173))) (node (node (lf 7379454317793297612932) (lf 3309953) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 1117009268907638868) (lf 11879702697) (lf 11879702697)) (node (lf 16711868629) (lf 8265096200508301541416) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 6051225687487578062860) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165338640520) (lf 878294296783290396) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 86871082631198) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 7084387492795500675124) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099734106302) (lf 1153018270220419086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080612377) (lf 954855489308098600) (lf 2080612377) (lf 2080612377)) (node (lf 12953575599) (lf 1117009265485086804) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 1112473779751305228) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195157) (lf 8117414159328276348964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3244381) (lf 1071986461069115472) (lf 1089541)) (node (lf 1342130966965370924) (lf 1035935129162006586) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 9298275991627431346204) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 1062971569863491678) (lf 2056439) (lf 2056439))) (node (node (lf 25840603750407) (lf 102264246198330) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466531) (lf 1026943873429831776) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 1135002771930857516) (lf 16711950489) (lf 16711950489)) (node (lf 68727732019293) (lf 8707601870102859120652) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 237595) (lf 1026906486276390940) (lf 237595) (lf 237595)) (node (lf 35738222026805) (lf 1008898685172187176) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 9298276011418640646208) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680481138641207360) (lf 6493992588950267789338) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 11208532131) (lf 107214061027372) (lf 11208532131) (lf 11208532131)) (node (lf 8657575993) (lf 1144040758854008934) (lf 8657575993) (lf 8657575993)) (node (lf 8120770601) (lf 1153019920293822476) (lf 8120770601) (lf 8120770601)) (node (lf 3309861) (lf 8191345250811324891172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 1035933476740448320) (lf 33538393350157) (lf 33538393350157)) (node (lf 184723389923400) (lf 8264925058224903012382) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852564533) (lf 8707556831907562078216) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 138548129915004) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 1144039662764933220) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357961242) (lf 1144019866924613676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224768189) (lf 129751768203276) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4093878285) (lf 837756396606275614) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 138548129792044) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838173) (lf 9371981927318366765128) (lf 8657838173) (lf 8657838173)) (node (lf 17249018081) (lf 7305757414586021543962) (lf 17249018081) (lf 17249018081))) (node (node (lf 125906229436579) (lf 136352529055788) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 7084306414808068325404) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 891811142845382682) (lf 16846282987) (lf 16846282987)) (node (lf 3326257) (lf 990888681219424304) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 104465417232550) (lf 1035937874786959432) (lf 104465417232550) (lf 104465417232550)) (node (lf 1531287651155091538) (lf 8264925063722461151272) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 974935) (lf 130851011411976) (lf 974935) (lf 974935))) (node (node (lf 5838725143) (lf 900827138058944536) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1116976280136253464) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 1035951066443415596) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 9445732841830971326476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080595983) (lf 1116999920575774750) (lf 2080595983) (lf 2080595983)) (node (lf 1135012671898730676) (lf 1135009370343440442) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315693667) (lf 9372081032898448162936) (lf 7315693667) (lf 7315693667)) (node (lf 3260681) (lf 1071941381092147226) (lf 3260681) (lf 3260681))) (node (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 1116978477548273692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324271) (lf 16577429564) (lf 69826438324271) (lf 69826438324271)) (node (lf 3326269) (lf 9445795918614033694780) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 140753327095916) (lf 1597573)) (node (lf 828759099802173604) (lf 1144021519816441908) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925327) (lf 8265105201110486532124) (lf 1925327) (lf 1925327)) (node (lf 17181819116) (lf 16577839214) (lf 17181819116) (lf 17181819116))) (node (node (lf 1269899) (lf 107212853870620) (lf 1269899) (lf 1269899)) (node (lf 106114751733905) (lf 1144030866671910996) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101255833) (lf 9298167911833444024360) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 7305604284502109274124) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404368998033204142098) (lf 878300893853155356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1531963) (lf 963857191340261406) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 9298023806540972556346) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 999902477677985806) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6509813785) (lf 1008898684836642856) (lf 6509813785) (lf 6509813785)) (node (lf 12819325087) (lf 1117010364996714582) (lf 12819325087) (lf 12819325087)) (node (lf 1108012517094375590) (lf 16577036300) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244315) (lf 122056797306916) (lf 3244315) (lf 3244315)))) (node (node (node (lf 106501) (lf 3162463) (lf 106501) (lf 106501)) (node (lf 4094042157) (lf 1135014320964337722) (lf 4094042157) (lf 4094042157)) (node (lf 6375989319) (lf 8412471989217083588638) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371))) (node (node (lf 1216014783430770703) (lf 109960827592776) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094074917) (lf 1117015865977405536) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867253227672) (lf 1135006070465789996) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889492541) (lf 792710505600253964) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946378253) (lf 1116978478823964700) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 1144006673993547816) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 9298113886230101524552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002305) (lf 738675006653104154) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078370853) (lf 107215269134380) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744829) (lf 9371846792941266337816) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925227) (lf 417806) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 103365904662576) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 1135012668542779456) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107603027) (lf 9371846796239801221150) (lf 6107603027) (lf 6107603027)) (node (lf 16712114389) (lf 90169080578056) (lf 16712114389) (lf 16712114389))) (node (node (lf 3557007385) (lf 139651064135806) (lf 3557007385) (lf 3557007385)) (node (lf 2023609) (lf 1135033563021803622) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 1117002666804314156) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 8117459182130410602508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 954849991749959710) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 1008901983707070510) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821471) (lf 8412724220483030745172) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 108861986488346) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436549) (lf 878300895061114926) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687883271) (lf 8412471988117571960860) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639378441399517284) (lf 1062947928685772826) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506485) (lf 8191345257408394657840) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176731410598) (lf 1135017066589290568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 9150422822457658785832) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 990866690986868744) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 1026904287253135384) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 783712106733486108) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 1035953265466703916) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 84667764260878) (lf 2089087) (lf 2089087))) (node (node (lf 4228112399) (lf 1144021518340046878) (lf 4228112399) (lf 4228112399)) (node (lf 1135012671898681500) (lf 1035933477075992640) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 130307497681061) (lf 806229004821676040) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 8707863086577828479002) (lf 3195149) (lf 3195149))) (node (node (lf 15503515783) (lf 900827139937992756) (lf 15503515783) (lf 15503515783)) (node (lf 4899528713) (lf 8264925057125391384604) (lf 4899528713) (lf 4899528713)) (node (lf 13503584176538449985582) (lf 13288128563) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3440961) (lf 129755660517446) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 15838576720) (lf 155655)) (node (lf 31338833158153) (lf 1008905281906409524) (lf 31338833158153) (lf 31338833158153)) (node (lf 876623) (lf 8486340029205837201436) (lf 876623) (lf 876623)) (node (lf 16040911055) (lf 1466448) (lf 16040911055) (lf 16040911055))) (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416622121) (lf 1008922874092453972) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038151) (lf 9371810772940340330536) (lf 14967038151) (lf 14967038151)) (node (lf 16712114361) (lf 9445732839631948070920) (lf 16712114361) (lf 16712114361))) (node (node (lf 7895918115861830975622) (lf 1116999920173121560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 1008892088102420508) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 1144052852273938476) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457101795695841518534718) (lf 999889283538255886) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592731) (lf 810740301231980584) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 1026930675867746376) (lf 8523358271) (lf 8523358271)) (node (lf 134155788370084) (lf 891811141637423112) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162383) (lf 792723699739787300) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3408215) (lf 9445732873716808532038) (lf 1204363)) (node (lf 3959808045) (lf 954870335869190202) (lf 3959808045) (lf 3959808045)) (node (lf 1794187) (lf 9371954881531346681884) (lf 1794187) (lf 1794187)) (node (lf 1007733) (lf 1112510067527876678) (lf 1007733) (lf 1007733))) (node (node (lf 1206988891270258692) (lf 9664815148) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466419) (lf 1035945571368353878) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 9371972902526925963304) (lf 16711950549) (lf 16711950549)) (node (lf 17114816699) (lf 6493992581253686394892) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 900805696709787676) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 1144001176435408926) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 9150611983537613340730) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023611969) (lf 15838576654) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6510092313) (lf 1035935127954047016) (lf 6510092313) (lf 6510092313)) (node (lf 1581121) (lf 1135030261064368224) (lf 1581121) (lf 1581121)) (node (lf 6913040425) (lf 990868891822161932) (lf 6913040425) (lf 6913040425)) (node (lf 3178785) (lf 8191246171619522560036) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 954868683447631936) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 900806791724892190) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 846751500762988552) (lf 8389599349) (lf 8389599349))) (node (node (lf 96766755176584) (lf 123158389719136) (lf 96766755176584) (lf 96766755176584)) (node (lf 9002857885867424759972) (lf 1035953267949748324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 1144016568389681196) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658419772) (lf 103363488743436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 109960827043884) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 9298167929425630068808) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249067201) (lf 792718202181648410) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274414894044227608610) (lf 123158389325868) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933595545776) (lf 8264852999531353325596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909419) (lf 120958292295694) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 122057602613296) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 954873085252239432) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 900812289283031080) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 8117360100739585015816) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182836931263069306884) (lf 83572212203544) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564823) (lf 1144050654123114616) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 1117009263874179116) (lf 16846119067) (lf 16846119067)) (node (lf 141304224522429) (lf 1062926485121794060) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 120956816408716) (lf 1008893184392585246) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100906021045) (lf 1008905282241953844) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778806307) (lf 9298185957018279116896) (lf 6778806307) (lf 6778806307)) (node (lf 3449251) (lf 130852219371546) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682161262724) (lf 1026916381881040942) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 783712100156801052) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 891811143516471332) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 108864268189756) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548883) (lf 3293515) (lf 129757136912476) (lf 548883)) (node (lf 89462576903014139050622984) (lf 1035926879670681652) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695949) (lf 8265042150715703230492) (lf 1695949) (lf 1695949)) (node (lf 16040714415) (lf 14899634270) (lf 16040714415) (lf 16040714415))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369129474381414440) (lf 1035944471856726100) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076798001593970114710) (lf 9150485872852442087464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 9395355660) (lf 8523849851) (lf 8523849851))) (node (node (lf 466969) (lf 1143997877564981272) (lf 466969) (lf 466969)) (node (lf 16711622837) (lf 1134992877669023772) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 9150593962542034059310) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578824383) (lf 999895880608120846) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122058542669978) (lf 878307491728326696) (lf 122058542669978) (lf 122058542669978)) (node (lf 8523341871) (lf 1144024266179592264) (lf 8523341871) (lf 8523341871)) (node (lf 6913024071) (lf 1153019920025387016) (lf 6913024071) (lf 6913024071)) (node (lf 3293455) (lf 103365099356196) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1153042459476590672) (lf 1597587)) (node (lf 7181131823) (lf 1008913531397734458) (lf 7181131823) (lf 7181131823)) (node (lf 14832738445) (lf 9371972895929856196636) (lf 14832738445) (lf 14832738445)) (node (lf 2007267) (lf 999920075568562268) (lf 2007267) (lf 2007267))) (node (node (lf 918813498284261508) (lf 107214061830190) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 417811) (lf 1144031962425442390) (lf 417811) (lf 417811)) (node (lf 16711852185) (lf 864786790262095916) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 738667310071709708) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 900812294115098664) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 9150593972437638709312) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926620958785) (lf 120952453726222) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1335331) (lf 1135014319756378152) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 1144039659342381156) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121000009) (lf 1112511163147206668) (lf 8121000009) (lf 8121000009)) (node (lf 3326241) (lf 1062939679261327396) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350181) (lf 1008913531800387648) (lf 33538393350181) (lf 33538393350181)) (node (lf 130856783569094) (lf 1026907583170314270) (lf 130856783569094) (lf 130856783569094)) (node (lf 8389566565) (lf 84671522357256) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 126456924602470) (lf 1204243) (lf 1204243)) (node (lf 466967) (lf 1135032459752079460) (lf 466967) (lf 466967)) (node (lf 6376087579) (lf 1035933474257109036) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792886373586534460) (lf 9395896332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4093878285) (lf 810734803673841694) (lf 4093878285) (lf 4093878285)) (node (lf 35738221912093) (lf 125353990062124) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838175) (lf 9298185943824139583560) (lf 8657838175) (lf 8657838175)) (node (lf 17249050849) (lf 8781442897289941483546) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414894044227608580) (lf 126456924258348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620096901296) (lf 756690502258327580) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906726115) (lf 140754065293326) (lf 15906726115) (lf 15906726115)) (node (lf 3244337) (lf 891809488611885104) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 1008916280780783688) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 1116985074618040360) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 120955406614536) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 864774700667502616) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 702645114417414168) (lf 2023575) (lf 2023575)) (node (lf 68725718605909) (lf 1117010363385823276) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 8707854071681992327180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120958896808076) (lf 1035914785042776094) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472861) (lf 1026922979286351930) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 9150621013826612281444) (lf 15772442787) (lf 15772442787)) (node (lf 3178761) (lf 990876586591518746) (lf 3178761) (lf 3178761))) (node (node (lf 6912548903) (lf 1135002772938129454) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 1008892084880769052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590605) (lf 12013928496) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440955) (lf 129754989428796) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 130856782774366) (lf 1138821)) (node (lf 101716168319113) (lf 1135006071473012788) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679499) (lf 9298059818845317169180) (lf 1679499) (lf 1679499)) (node (lf 16040960177) (lf 15838666860) (lf 16040960177) (lf 16040960177))) (node (node (lf 7379454317793767399558) (lf 83572548526104) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751783057) (lf 1135023663659057236) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150809) (lf 9298113868637915480104) (lf 14430150809) (lf 14430150809)) (node (lf 8523833435) (lf 6493947545257412608012) (lf 8523833435) (lf 8523833435))) (node (node (lf 1269787) (lf 85771235459100) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 783713206245113886) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 9297996781644673400884) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099733975230) (lf 12616957966) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362330141) (lf 954870334661230632) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 1135023663994601556) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 806234502648332300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277077) (lf 108862657576996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3277149) (lf 8707863122861712195676) (lf 872488965)) (node (lf 1342130966965354530) (lf 1116994971498381370) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 9372062967922403770396) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 1153057309192093790) (lf 2023651) (lf 2023651))) (node (node (lf 1215997190170861574) (lf 107214867136570) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 1035951068926492768) (lf 1466515) (lf 1466515)) (node (lf 16711753881) (lf 1144009971319816236) (lf 16711753881) (lf 16711753881)) (node (lf 68727731888189) (lf 9445471633052583362572) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1946378253) (lf 1026927927893983260) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026797) (lf 1026913083681701928) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 9372062987713613070400) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002361) (lf 6936714446720102334490) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15235063971) (lf 107214463729708) (lf 15235063971) (lf 15235063971)) (node (lf 8657575985) (lf 1135043455203901560) (lf 8657575985) (lf 8657575985)) (node (lf 1621351947657871400) (lf 98416625664014) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3326245) (lf 8707854084876131860516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 1035935129564659776) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 7379535385880762466334) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852433461) (lf 8781343808202534502408) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 138548129792067) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 1117019160754192486) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 963880277192015916) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 130851279847436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361933) (lf 864777999202385950) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 139647641436204) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838161) (lf 9298276015816687157320) (lf 8657838161) (lf 8657838161)) (node (lf 17249018049) (lf 8117414153830718210074) (lf 17249018049) (lf 17249018049))) (node (node (lf 99517145063557) (lf 138551552344108) (lf 99517145063557) (lf 99517145063557)) (node (lf 1859779) (lf 7379454319987958022172) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 1112497969947000858) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 999895880608383024) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92918464454791) (lf 3539321) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176731410598) (lf 1035937878545055816) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804051) (lf 7084387486198430908456) (lf 14832804051) (lf 14832804051)) (node (lf 2040055) (lf 140746616209416) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 954846693215076376) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 711654512695427100) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 1117015860944044076) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 9445795892225754628108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4228112411) (lf 1134993976845107230) (lf 4228112411) (lf 4228112411)) (node (lf 9298023808194401697948) (lf 900825488254632000) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520101) (lf 74770213355528) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293449) (lf 1153006175592775706) (lf 3293449) (lf 3293449))) (node (node (lf 15503532199) (lf 864790093830291508) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 1134992876326191132) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 891816092325429308) (lf 69826438291503) (lf 69826438291503)) (node (lf 3350935) (lf 13288210502) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 140753461313646) (lf 1138823)) (node (lf 792726454291169416) (lf 864793392365174842) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695883) (lf 9298122869240100470812) (lf 1695883) (lf 1695883)) (node (lf 15973843120) (lf 17181335680) (lf 15973843120) (lf 15973843120))) (node (node (lf 1155085) (lf 86871083409438) (lf 1155085) (lf 1155085)) (node (lf 12953460905) (lf 1008923973604081750) (lf 12953460905) (lf 12953460905)) (node (lf 16711868617) (lf 9371954888128416448552) (lf 16711868617) (lf 16711868617)) (node (lf 16980599003) (lf 693631313797922828) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426501156891) (lf 837755301926486044) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094124059) (lf 1008893187614048286) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 8265042167208377647162) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 13288128526) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6510092319) (lf 1008913530189774888) (lf 6510092319) (lf 6510092319)) (node (lf 17114325179) (lf 1144031962760986710) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720617126) (lf 98415686582284) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277083) (lf 129753378816036) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (node (lf 3288702989) (lf 1144016569262653498) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 783713199668428830) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 630578719991365640) (lf 1859795) (lf 1859795))) (node (node (lf 9961593105864873598982) (lf 109964250185800) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337380) (lf 1135030260728823904) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117010369560772760) (lf 864793387331960876) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889361469) (lf 8117360102938608271372) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 4093878299) (lf 1116999920441557020) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 95667175669804) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 9371900862525073948744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249067257) (lf 8117306067439661121562) (lf 17249067257) (lf 17249067257))) (node (node (lf 55528357437477) (lf 109955995164716) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 711654505984540700) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 1466382) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 8707709976285125509168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1135014321366990912) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 9150611968144450551838) (lf 6107619411) (lf 6107619411)) (node (lf 16712114357) (lf 7305649318299359805448) (lf 16712114357) (lf 16712114357))) (node (node (lf 5704491033) (lf 878287699444989976) (lf 5704491033) (lf 5704491033)) (node (lf 1564851) (lf 1144040758518464614) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 1135017065582231596) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 8191246158425383026700) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 1035923581471342638) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821469) (lf 8486511196778003169364) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 10335420442) (lf 3195139) (lf 3195139))) (node (node (lf 810740302977712260) (lf 864786795295408174) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821735768226848834) (lf 8486258964412544385052) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639370194860933164) (lf 1153019921233346586) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522869) (lf 8707854091473201627184) (lf 3522869) (lf 3522869)))) (node (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635823270) (lf 1135017070347386952) (lf 130854635823270) (lf 130854635823270)) (node (lf 12618104422856248672278) (lf 9297996775047603634216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 999873890375827464) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1026927927625547800) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 837755302262030364) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 1117018059967332396) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023726687) (lf 1062934181702746126) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6375596047) (lf 92368305225768) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 1116998270368809024) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 846775145363636232) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 8781713113267584204826) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 954862086377865268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416009) (lf 9150368772665060474908) (lf 5436416009) (lf 5436416009)) (node (lf 110621361574202983892762670) (lf 13289021510) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3522881) (lf 130855172161606) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p31423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282a4ccc6770cb62a7c16c868a90cb19dc32f830f0d150c6e33b80ef06361a2c32d865d10ca12d42588a2891d7185c2cc486580520ae400b867706361a2c32d81e50cba196431680ef10ca23ac4cc8a9715161c7c54d83990e2a18142d38a8e933303bc0f7867706361a2c32d86590cba00a415c801703ca23ac432862d08fa2664567871f15a60e6438b90b320d1266623e86770b66266425b8a7d0e3e2a041cc90b89333038c51183990e2a169c479c605120123ae5438ab30b6629b425b88ea90cb23cc5438ab30b66219453648f391e61cb456781a7213212dc2d98a7c91e7105c213850d148e29345288a5d038213cc7cd4865896e038c84c45658eda2194314431b83de11f421388f3095612c418d831505b60b5c33b841f013a426c2b2909911f61c9c48788f98d3642a438b456581c61592479c31b062a0b6416b81ef08fa19dc077841f0056007c1f788f9094e23cc4cc85ad14d2295454f85b314a129a620f801f00560fbc16c8a69150a2a7c55b872715bd2a7e2b4859c950b16cc5698727156529a616c8a4b034e2ada525c6050b3d266652181a714d923ce477909911f623cc393890f0d361c5430285ad120123e600f80170636025418a88f91331280e3fd87d991021f624ccc09b2159257616d82d7013a062247cc0e30aca291a47bc6a70e2d159616d82d7013a066c0c4895c83df19dc4cc868b06360c3c0f784a709362a1447c8a0283df19dc4cc868b06360c540f7849f11ed07be33b89990d1607bc18a82d701de159424a8a4b153e29a43968727155a2abc34d87150c0a16b455345658cee1a2c187831b0aca253e5038a8711d7038c47d45658cee1a2c18d84bb061e0c5416d82d7013a15944fb88eb0e4e03c450d90a1129d159633b868b06360c542b2909b948e038c47745658cee1a2c16d82d7013a1c9c2b280f101c625748508a9a8acb0c6c2b285ad11e5299650b872d13ed2666077865b0cbe26645018a0b093e16cc4fd49998cb619740778999093e128c514ca29151616cc532506981c623f2514c0e311fa16cc4794a23921e1c7c48449a98052007c38a87170c1a181424490a29333196c32c862d0cee03bc5518aad13322a7c396871f14962abc1cc85a70e2a181455349998cba2a1425a88f981c623e20f7c315063607bc24a84a711ef292c47c81a7153d07be4cc831b062a07bc47b8a85148e126c0d38a8693330c3c18d831511d627dc501849b034e281a0f7c1ef0ce626624d2c1df0b0d07be07781ef1333038c2b2c31b062a0b5c33b88ef120223e424d88fb21321c9c487869b0c0a1c520f7c1ef133215944d282d705aa027451483310d4e1a8455787211559269616b82d5013a127c24d85ad14da288c39383310d4e2a024ccc3151496127c2d68a428acb195c154831b05e60e0419a82d30fc21db43eb82bf01c606f447340ef935219dc85f899d01de263484d86590d160c6c0d388e281df42fc4ce8677013a00a400f83150d1618b431986450cb6196432e865f134226b44ca89870e3e0aa44d883990e2e1c5419885190c1a18144c589a503fe1a54339856505e203bc244899908b641a482450bf803e005c85f50c183f618242cf50bf896a12c44518095216942f632c868aa1770e6434d90b9a1661c5a4f9c9f313b2089c51f50b786de05aa85ac09b018942ce213841f013a00ac014801f002e14e407b8188a163031446850af8cd20b2a856c0c5112d42ae04e809b02cd42a60c48538a14f031445c50a5820e0bc2851c1ff05e1428629a8192a13f2aec213841f14b242043968679213d41161599044a13f2b8c34d87130e2a0e9429c509d856619e43538642858f0ac416342cb85620b2a84dc9ad131a1cb44ce509991f6242439688eea12f3f2435d8fc4a12b09141238ec2a1272b8c573872114b1411635390449f1b3e341268ea6a1231cb4571508f8136032213dc889104909e613c82e504f542360da81fe8f2f21743cb46fb89ba04aa162c2b105891bde37d862d0ded321e15986a1065d162e15983288b0b19ec0fc856d0b350f3e2c2862f0b150f2e1e782d7079532166438c830e463212845c6670b0142263a483990e2d0f0e18b8220877f0f0c1df82f0909b121c1f747658eca2132843c09b0862011c0575085862208843e4c2e5078d120633a848084e709cc16987c9210721cc3f243f187a60fc2840cae715761c9c52c422383ee167a10fc21f05b2088a07bc0f901ee14e4213803294eb07ec2b4859a932326442d58a74939b27342d5897ea0ff00fc12880a3051641f63be887b0f9941be1fe906ea0f721e43de483790ba20da83cc03b041201ba3e2c7650f891ed642287b4a0ef137c32147bf90f61efa83ac26d017541ce05d9053a0a61efa838c4e3085541be028806ea0db171c1358232a0d711fc834c629104e2204433480390f2200a833c5c50bbd419615f82d30fae22243f05063842a024a830c10d0351417e02b80ba8e770e9434d873aa0bb02ec2038232a0b71dec82cc8790f0d415e43c8798a0ab1e6c829c87b0f11414642a88450f05413e3bf87b390d61eca826c57b0bbd412e27986510d91412622d847e8e7719e4299873b0e2d411e33d81f705e141161cf8330a0870e7c353832c83b7074c0ed80328b4307ec2d05041891e03ec261503f85ea0aa40e18349057d40f617a83350771) (ReplayFast.packedGroup 6 0x27404d816a93cb089c4f249df8796253e15188c48fb703bc33f87db097a105c213850d0a1e027404d8165150a0dbc48f894f0e5e23bc530831b130706744ab42cd85620b323edc0ef08ee11e43ed491f8e461c9452649058c1a09e2473c98b136219e438a860d10eb089c4c147b9813a0acc3dc48638d361bca3f0c09d01363cdc09e8ea88f771eec43188748fb7027404d87e102ca1f6c48f88e7013a026c0b28904923f027404d816505620b24184891f134b1cbc4dd47db813a105c213809b02ca144c01480170fb60ac416682c903c60c2448f87230e5e298434d85e90de5247e47d89a512611f6e04e8417084e026c0b285130fb6241650388fb01ba24c23edc029002e077c04e809b02ca1c8c39789df0fb6247c48247db8dae1f6a48fc3cb013a321c04d81650de629e40de85571f260d561aa833d123d29e650d86170cf20e6438a49df813a026c0b289df11c51f863b3850b0db61bbc3f088e3133a277e0d189128fc31f8447389c2934b068452648e7922e068c473490591de068c49147e1885200ac01487e105620db41b38905149a1c9456186790c86269416582d70e2a18141e78570934b00a400b81e30ad216ac55b4905856200a400b87230e5e298450f86790c86241416581e30ad216ac52a49058cf20b5c38a860d044e277a3f0c029002e077c3ed85b1079e2aca3edc5b1079e24d40d188fc8ecf109c20b851303de1b341b5818e8d9b267439489ac8607281c3948a1683df07bc55f872b149907be394872f14b9063e2d585b1031e1ca455989a5156d063e56789a515b503be04e809b0052005c07781ef0606284c15482f70fc213ac0c78a7915262aec482850b02ca2b8c19986530e5a29641b089d103be28dc0de8695057e1f6c3b388830d9a175c2ed83cf1595241655d8905084e105c04e809b0a1a05941b78dfa95272414509850701c62a4a53cc18f013a026c0b287e115ae07bc1818a1315c6194c07782f70552109c20b833313a206f415f87dd0ed22084555850d08f229e2555c4eb095212745498aab08b611d256bc1ef0fc2063c04e850915762b5c1b78a592102067c4b990a381f242861d2818895af063c543c09d0136059253cc4ad15ae29e20c7c1ef127a1f841818a13013a063c5438abb034606640d2890512e6296407c9099872e0622543c4a901ba24120c7c93d084e105c04e809b0a1e15640c58973032e2a1a0c5c18b05ce063a56bc5ad0b662b5c56589a58ad226923f0c1ef0606284c04e809b2132059c49e80dd120a12a455d809d013615543f0509f8cf242ea84dc22713d542660f78303013a026c0b38a931426039449e49a58052005c4d2506983521df4556c87b0f5129a633085e90b02124e31d86f086370e94534430383de027404d8493127a059c0f78493127a0c6c53c8303013a026c0b28a8506e20dac259855915c62964482872115ce2ab404e83a5031d37ee0d38a58955f199437a4aad833625ca3ffc76b0ffd124e09981ef063629e41818427082e026c249850f096624140d08a8791a22964475c2a30191124e0f7831b14f20c0c549809d0136124c3f0c149026a3a82249c4f5157612cc06f8904863707bc077801f002e0fdc2498905061a0c6c04988eb157616cc56586690fc22b8c396871f14b22b9c151839907992a162138417013a026c0b3816506e21432475c1ef01de124c482831b07ee005c00f80930056107c24e83ef211e16b42d98ad7159619ec2b4866911d6160218dc1ef06351f862d68ad70bd21db62b485808927005c1fb801f0212025418dc09b21610c0e15881ef01de107c04e802b003e0c6c252849114f20fbc2d68ad706061db42498a370f730e4c194476d86be28dc249c67b218223e44f5430383de03bc18d84911556129453c841f003e00ac1f784a9120a01a42d68ad70cf619d4079866b14b2124c5738721070e2b8c860850513d607b414383030de217a42d98aca860719ec181863b0d42167451b82d905560b4c3f0876d0f72083c0dd82ca892707bc0778491094a29e420f801f00560fbc2d68ad70cf6124c30287150c761662249c67b05ca292a18dc66b056207bc0778abb06362aac33e849308c229e45428a5921021cb4571869b0c8616b42d98ad70ad22b2a542c1ef06362aac24b890515762994571871f15ce0e64534819d12e529a604e810321412996184866b056229a218dc1ef15760ac4213841f013a11f418d82e90c6a19e4198853715ce420451b871f0a362b8c6ed836d063e37ea18dc1ef157619ac15880ef06360c245328ae70e3e2b8c534c36d059129961cc8a650e2a1a9c51b88f913d60a6413c4a658c1a27ac514835f13a2089c51b4a29861219ac511c2b1059123e611389d0863711f452c9081213e181456b831b120a12b42d68a788637069c55d41ef81de107c015801f0cee07bc23e831b10ca23e4255865d094e0fbc4fd868b140e0b6418a85ad13ee283c393859f0c0a286a47cc865063607bc23e867701de109c20f809d1446281c514865b0d160b5c16d831513ee299439388f9143528a64328a0708fa00ac013842708da19dc2148029141628a434582d505ae0c544fb8a650e4e286c34d86430e2a18142b84a298cee18b432c8a65142e1c7c50d83990e2a18142d38a0e9447219423e841f0056007c25883ef13f616b450789990b66)) (q (ReplayFast.packedGroup 6 0xe544f289c286370c44391829f078e0e544f9418f8cc60c0c3798355141e063c50387231435063e04e8c870052005c18d8723147e17a419f89d903ce063c569431b813a321c0148017145a0cfc18d435581be0c4433c83990e2a185c1e343038606281c39789f686071d9c34d86f3013a321c0148017060628b44988a4d066a0c6e2f481e71566063c4e14303813a321c01480170e5e269449183550bd22944153c1e7031f070c3f040ef9376209206fc0ef031e1cbc3918303054e037c2c1831b136216ac2d88adf15a615a433083898bd2160218dc31307320c6c1b783c886370c4c21384170cf2427c1cc869b092e0c6c38a83cd0712143c30b86f08b071b343b3418f86060a9c0778029002e26740c785ab0b622adc55985690cc217a40ef8582831f0c0c48080ef054e267418187670d3619e42d585b1156e063c55946cd8d361b323d2c2d321061e923b3c91f13dd1c4e014801703c60b2a181c30301de0a9c389816d12621ca44a04713860642aa1c4c679084e107c31686330e2e26a429c430381de0a9c0f789df0732037c1898427082e143423c876707910a9e06f80ef013a026c25982a702ce14241c4891b0606238a1c4c09d01360594389838891c726b4395898c8e27007c00b8093211e0a8c1ba87130e4a1cac57587df873e25823b5c76b0fbd1c4e389898c871342d41c488a28fcf065c45c43898b6a22f2181c9050e561c4a153c303054e244a181c0df096603bc47182a7826a027404d81491d3505b604e809b0de9037e077816d054e0c0c1c487e70e4a1c7452e89ad121e24ac4a080df152d24ae04e809b02ce246c2838a1701c62a5a3f3c38913622bac3958a610fce2a6c07180df1436251448dc09d01360dac0b2490f894a24162da8a7c8713242438e890e86070c0c1c4809b11d6225a37ac149026a05347504389860605b437a88f3120211bc07183888deb0c0c0b686f5120a23ce28488f2920b24ac48080dd13fd2406158836d06121f6e33282c88deb1bd4077830302da14143ed88f3813a026c85b47db894a1f6c471c5b5124d1f6e2528a6501ba16d44fd46f5860605b404e809b132a141437a8a6502d61f6a43ac67b153d1f9e25287e686070a9c0b6830301dd1f9e2da8a808e2716d452143038606027404d801f002e059c389892311de037c52384a5012a429a389c09b013a059c392890f03422512181c09d0ab214240c583030e4a243c0cd897a860702740c5892311de06544ab42a782da03bc15383028deb238c1b7836d0fb50e264ff80df12350a9e15389870d3619e41c485590a121c4c30286f5120225bc0cd819512451da62d5893887130a9c4c383890deb1da4471438987121f9c15386f48fcf1c442b046f587460b9433c809b0b6a16ac2d886230c3a17a41528a71158e03142008a4a87130a9c4c3869b0cf2258438a87170c0a183428c852f14f20c1c37a876907120aac50f819b12a51da64c6819b12910a9e4c3869b073224144b082a712fe21d44c542a78cf2422429789050732258428c87150c0a29e437a830707120a9c154894f061223ca1c4c66f0b5627a45198aa703da0e2416987e70ed220ac82485b5151e12944c849bb911221b2181c9bb060529e647189018b5624024b7c5ab12dd0c0e0b68303121229740cd898712ed0c0e077872b131a19e418185b50b5616c431d8a4314aa29443028a750c46166415284012169273646a872b117126ee04d89bb11d6229a4ddc9bb139a24144554a6d879a28ee16c8274937726ec4e6c09b11d526ee1cc8961044e22d24c3c09d0a66062a4a7c679004e007c38a87171352253c29990a492c3027415986a706611f6e4c380dd12251bd607980f112c105b60b689c302da03bc39189d901de1ca43ed86f51212027404d81a302ce250237ac6f5073219e434d87150c0a05b44e680ee8deb03bc39789bb02db03bc0b6891f0dea27be530872f15851bd6077816d03de1f6c37a899d0b6229a455948e78ffa21c643988708deb03bc0f7869b0e5e1b364c683038cf216ac2d88a5514a2063e30285690b360b9438a416d8fb603bc0b686f513be063c39488e713be24144f7816d060625041b082271475063e07786f513be1b343ed816d0cfe29e42d88a6d156612f4333818e94f3277c473c35f0612239a536c6790b6a16ac2d88a6d156e2acc302856907ce16624efc9df15861c7455f49df8e521c8c57548e791ce1ca451d8905044e27ba482c2991209239e1cc88e6929f00a400f86050c1a07fa473c94f07990c0e09986cd02da0c0c1bd8a7911ce0e4c33c86a70e291bd607787db02da0dbc1b686f513be29e65078a790e4623ec06e8a0694f3243c06e8a1a941f24c4391894493bf19e41cc869b0e2a277c47385ab0c0a24e24efc60511e716ac50748e78b56037447946f581de1f6c0b68363133a1c8c4d883990d36239a0b6c09d013600a400b87b913be1ca43918a79135a262c4d886f70d3617a437a816d03c626843328913130e0d0c0e18a8494f3277c39487230f7229e451d8a3f07322aaa53cc9df0e521c8c014801714f22a4c1cc8aab12820d0c56b83c70612077c18181bd15092b5e15188d4950b027404d8a84955719e437b869b0bd21c5430285ab0b622b1a549c09d013600a400b894515d60d0c37b85e903c62b4c0df8a859f2a3cdc0a28ea894f3) (ReplayFast.packedGroup 6 0x1c5e33c871692130c6411042c985620c3416448fb813a0ca6159832891e7424c4798a5d0e3a2982479c7250e562baa3c3c78710f21dba0f7c9df03de424455d48cd939a2342408c8110819221e22987e78f0a1fdc40e4329873a0ca23b9c399078d167e435877281ef03dc84788d50fce167c1b788cd07951f9e3f3908f0b3e23cc44388cd919a167c39e894513d523ce46680f7084e105c4c58940919b423c07b88d50fce423c2cf8753110f261c44f47e7a11e27a43f38707033227942ac88c48fcf27a4847859f01ee1f9c4a288d506de1cf41e547e7a11e167c07b88f311a91c1e847889a8b3f03dc213809d083e260c3f3818b12ae14dc2cf8a5d157e2424575872711f626a22cfc7e7013a109c0c58983083e255c29b810303120e741bf82e50cfa269428c8429031e26a4243908f12ee167c2f986130e962a7c46488db116a234432486710d321c1c18086831376221a2cfc09d0fce062c2138983083e255c29b848702060624172867d0b3e23324bbd08f1171233684787e71306269446d88ab119a17dc7e549738f12259643d8850831f1c6c0c749578136032404e87e7031603dc46a855d031e26a23f3c98301ee1f9c4d4895712e626a407b8427083e25944f485410136032424e897e92cb063c4bb49578fce26a44c18427083e14f44f4896512ae1c9c4bd47e79306109c20f87e70a7a27aa3f3c09d013603244f587e70ab6059a484c90914b9260e07b809d13061ce43a28a5d157e067c48490a312ed260e4d480f7211e063c46a4973831e297247dc4a30eb523be04e839702060622470c8e1149a25cc47d48e1930623844774983834e260a4cac65d0b052516213809d083e14f429b84892131225e1cc8747079903de4a2809d0136032446280f7132a27bc44b819d13a225741cb83c503120d8417588a7116a09d411388aa93df27ac4ca80f7128a026c3578427082e02744f784970a1a059a4f7c427083e42cc1cc853693d702740c589ea932b026c06489450d5e109c20b889b1317144c4f240f7928a026c06488c50d5e109c04e841f11721cb407b898b034e26543ad818b112e128c29b4945813625144f78a0f13d227cc4fd855901360324855889a93f7026c0ca80c9112d27ce4f98427141e27a420f89fb14260f341cc8a17893a1502509c9fb13520c4406f4a0f93e62742503c39514d927fe16c83cc93f7251404d875913dd279604e809b13ca3a5c0a88f4886430aac08c832093ef0aac19049f3813a062c2ae89450136261c4f7c0c91171270e16d82d70311261e04e89c2928b026c4f789a90e4225144c380c911b525164a289d092a70e041c389530fbe25ea4f7c945013a27442ae818a93cb04dc09d8ebe91132224443494593ca0e9c04e809b02e203244a249e58ab227944f5c9e913a3026c4e849e9813a27a47a581751e1d27a604e817902fe3be24f2c09d0136261c0c5855b019226a439088da93bf07bc52c49d9899e060408e42e785ce0f324d8c0d1023926a604d80c9132b027404d89a91136059c4ca889f136202742ac818a934b02744d24995813a26524e8c0c9113d26c604e908f136222e44e1c397079a0b6c0c449b1a11e02740c58427083e03dc29b810303120e741d088b51156089c45349ad823a415c3bd49a9813a3d4404d813d1d8926961d0827505d606224cec80510d61e2a4cacf5102ea3c524c8c83d10f2204a4c6d05b017103de04e802b0052005c00f841f1316062c29a83a5031203dc46281a7112d262e44f819f118925fe44f819b112d1f6e04d87da8fd722243f548e1833e23824b9c19b034e2592484cabf034e24224b7c1f504ea0b5c10e4961874209d24a2c1670fcd063e0c780df013a026c4a285590a12062c4a789610fcf1f9c44d4961853e0f2c37786248fcf1f9c44f494f854203224a2c0df128a42ac48d4949813a0d9c64349458542423a49cc285115524ae2d485af158d248e45c88d10e4a236a48fc1f70b391d9e1ca8766923705b444d48f985ce04523b3c1f5052209d2345c6772179063e0c7868b06da037c14f83110052005c3b385e903ce209610e82e507991d9e06f868b053e1892345c0df0ece23e417282d70d162092487c4870a7123e648780df0d9a0a9c34d86790e2a037c36682a70c0a1d9c47c85e90c49243e06f87670d170a8434548f991f21cbc52885a314a923e655985a3156d209606f8767031e00a400b821d0c4a1bbc2f481e706e205b4498872f12451d9e06f86cd104a0a9c3f089eb0fbe23e43b3490588ee190a471c6610bd21bc2412c0df0d9a063c188829f06c628dc4e883cd072a426a3f0c3a30c1a07d413f47db8116030a3b3ca37143e1cbc516418f81be063c158830b0fb5063e06f818f0d9b19dc18c90bc867f0b9416b8220831f037c19f8355031e109c20b8a870a1e05b449889230e5e24f2345c8c50e5e22e21aac31107320a7c1e3433f81be0a9c181c29f07950a9e3b39080831f027404d818f0a1605aa0c7c663013a321c06f8029002e063c181869b0de60d5451b8a13127a0cfc2f48acb054e27421aac67906a90c0e06f83032102160e33b835586321a2a181c0df06220c0c18dc6770d150c0e1888427083e027455d8a37142624f4573833f053e0f1c1cb89730a7a147c08c8f58831f037c331830306220274643818f0d360c6c516829f078e))) (q (q (ReplayFast.packedGroup 6 0x171c0d890aca1eb008c04750f38b5e2f82878d0b10f0e01aa871c44521c543be01681e2933b11042c8827107c6267482f50ed8f121df4875c23f0145439e216857f0afa439a874c4e50c853d4637486d71ede3d4432150e79ede144c28786d7120943967ac80a0a1c7060405c50e1a0b6417a440c7830ef61f1482c8880a1bf002405d50dd90fe1e243be80a4a1b7416c05350d98ad2166a547c447151d424e21f9092a163111c85850d78f3e103286ac4cd0241434e26384faa1a3002405b50cf808e02aa866c70b0a6d432e06881018282047207ec0fd020200ca864d0590171431e3cf878d017143163c480b8a18702fc8298232a183199c23d50bf8d76179285ec1b1046541c62269070a177017c01950b98d76178285bc24104d242dc3c480baa16f1efc2e282691012004411950b58b8a20223e3c7c7046542ce81d808e8f8f1f1c40850b1809641d2856c271046542ae0ab803d014d42a62f090a7881613f284dd057099a426c08e50a585a6223284fd057099a048484dc00f0fc542662668abea12716441f1504987c617ec403c85f100d41060228215011d40f601b80a09f27012c05c4aeb84b2290a549c44b07dd2a3e02582710175295602580ba9437000405d49ad84d202f2353c6a7073e0caa44ac26d20bd224e0c089d90bfb001c05c42198b7e09b42fe421384260864178488181760024119487f84d2417a43dc269017518d631a8aea90f319f48204873807a26b2435c4351f25026621a80988e270c243894869889a2a4a433c23b21292136224884c88ff19d423f485d8cea4122341c66f0d051c1633887048e0319c438047038ce21c0a1f2c3d107c90f7e1e883de87c70f441f142bf85520afa1f0c3d107c121661c0903c90930acc547480180be286a3fbc44d14a91fc640087f085a721cc16947f58fee1fd23e3c7f70f8d1ede3fb87b68f471fdc3d147918fee1e42404c87b1011004e43d80128f6321ec3d8482b909220aa410c8491041212e440886689ab220426a4845910221fa3f6c8810fd920f64228894905f2174449476190d61d82407c86b1095201643588048fc721e43f1475d90f21d72406c87910b1202e43c883c8c5321a431444d5905e1352206c80d08192026405840c8fcb203c20647e390121032169c7e505a51d7e3f182d280271d7c00947638ec6004a3b0c76100251d763ae8012a12302740c5505f8882417a3edc2a10fb5247e33d891e86ab1d1c1aa46fb813a1bea53ac67b14e9088e33d8222825b02740964129813a04a2097c09d025d04c604e813087eb0f4c1fa43ed87a60fb2198c2b306610cbe159832e8e2b19e438a412b813a04aa236c3d508d902c604d80b08167026c05940ab813602aa38cc6790e31036615b80d88b3b19ec2ce45a18cf616822ccc67b0b3140fe32a903e8b3719ec2cd43f387a60fca1f7c3d307dd15c61eb857083730ad40dc40af813602ba056c09b0159123e33e848ea1131d2c3664953870a254a06fc71b01bd210642e8840935b04f406889ad014d420e225842a9edf136c7b7490f8892243a840c40f0836143a42fc84510bd41f62e2824d10a9414637f85fca077016c81d5043849a028a81dc05d05e11de63fb87789f2b20543be80a09f270fe422a409987f6115204bc097002a02620f4c6c509f907860f4801b03c13dbe26c86429eaf05ac57d4aad8f8a1e823f4c2d310021fa23cdc87b0f3520ce0d68aad10653a667ab8e9902763b2a7abc13702a23d5a7acc7710efb21ec3be4f5187aa10aa7a4cfeb0d763fca79bc2b32085056e5278a630e46296a0a1c1431dda051c75141438286056c7bc4f158d4a1c5a762c6c50bc13aa601b820b014641f41474cad995632743918cac865b0acc1ce832c9d2f053c09c81531d4128ee1ca8a3b078937ee35f8b8095d718ec2ea859d0c252b9e5c18b790e462dfa571c55509f92b7e159832c95b70eb414647d58fee1f52433c8670c512b5e07c83a103112b1e09c81531edd291e01181e2930f1af44c38a4695372a6c22084351e412b0e530881490a3214443d88148f2b1dc4039c87b0f2901c6039800100e12afe0688120905321cc4144abb83ea09da195c2b306551e663cc88790f4d29663858a58956f157c2894aab835a20743d7c7f70f5d29761ff8a5c954f0eb40d54a9f86120f1254dcf1f08763fda54bc2410bc12a4e388853c951f1a841954a8587ae190a540c10d00d529f6134828c94f3138c29e47f390f61fca536c31307891e163fb878494cb10144d847ab90ba1eaa3dec7bd10f21f2a530c87b10652976105806e94b3157429e4a5589ae1c2c2ad853c949b0ffc22c4a4b876e0a32523c14f0149290e01b80a2947f11641478a378fa6206a519c67d0cf21502516c413081e287e33e86790a6d286e208840f08022132509c5572075277e2ab89df08763caa507c2b903c927ee01b806e93e715ec0e649df93be27be21a843b1e3d1e7e42e879e93d7121c29b49df930610e421d854313bd27a613a861293cb081483f49df8826103c24385370e163ca24e8c411082e26ee15b82b50065262e0508987a0a217824c1c43712ff10ec792497b829202923e9c8450fa525de0138019086202ca4abc03d029202824a0c55308b1215601e80a720a2177a29fc84510a914ee29f841b0a75180e3058603085523de33c839f11ed) (ReplayFast.packedGroup 6 0xeb41474101899a04020f4c1530a92131c0f452838482171422b921390a2177a8bdc4c7101641642a4911902fe01248bd43e19006416402b83e1017211f490945e7885a10942f38514a50301441f1527f880e097c2ef484d87a621328d2c42d234949f607a885ca4f70bec341511d80c2447293cc03d01421f9c91051cf82be473a93bc087062e49cc93ac2eb044149ce0438317022949c621d8f26a4df155c22c51e1809610ec036859f23c149b61ff9006a4d7135c2248536a4d3012c21d91bda37a01b2933c0890199499615183caa4c70e5c1e44887910e0282841c3d3210549861508624a4bf052c0d643c986260f2292ec7d314f9496e5869259961216c457c5257808602b247cc31311f20f2292ac1750235494e22083e0a4a310ec229524f83023e4a926c5a31711492e37786ed0b0149263258682a48f141433186f08e3314cc1d28718998b3c0c2bd8f26997f10bc0b180b2997b0b940fb83cd0546024a65dc04b219201ba62bc181063e315a65cccb919a632f419a8cc4997332e465f8341197532e619d834d197149167f382571f81490e21d80baa45748a49158e6ca483204c22a4893a0ae41642228892a47f1e7c40c523d81fe00ca91dc67b0cf2184a91cc66b059548de34791e30d9248d6422888aa467146c42e5231a0b248be21d80bc991715ec645522d80ae110405f522b87fa3fda914c3f907fe39aa913c43b08a948667a180d1243148963b58884a4471fac43e5221886a115290fc04b00dd48761ff804b23bd486e1468a9b233b1f4c8ce52199f8e3c2490bd0fd13b341544ec52158b7e10e43f1498d80962632909c1710a71482e2ae920aa423133427e520f80be0fba906c4c7086e202228bc05707c5144628884130a2d482e24390cca1a30904134828d0f9a1f2c3df905921a245da8a6c135229948063be905924020282196c6a1065947de02191f6a413058c05843e180ae0f82865c4cd2195481e3f38456a40b1e0c3c792038146480600080b8a3ff171411b51fd807a46fa8a7c05107c11e4e086813501a203a43c9905920ae453a8fdc01523f3057c05951f7886244a28fac401012a128c1f751f390ca077a8f8c60903f6166a8f7c1f504391a7e271812c8d3b1a7434f842aa3db0e3c38151eb802a008c0f351e984d608d28f3c69913ed479632884f90d91478e3478702a397017c1f7849d0121354e30187149a9b0dc41644d4b8c961c948e58682991f1994164432d824a0cb2646cd4b191e32342d18c8a9a9735342d885ab1a9535366a985a71a99149621b8451132214928f0c81708a9477e21d8455236a02ea8eec69b0e2d476e26b844d0855476601f825f0145475e00080a0a3ab10e422a51d3a36a417a8d2c55f2349474602380aea39f137428751cd884a143a8e5c8e7077147262ad90cca38f00e488451c58f0e3e4a8e1d1c10fce46aa8e0c037237f054405051bd8ef2114a8ddc31d2373137409750cd889a4332864d0c90edd46de2a98175087646bc22951b58f2220728d9d09b102546c63f18812a35f204c82c8f92a353091c8d450c581a243128d6c175017146ae2a98452a35317142bd85df230e1ede3db8856a34f00ec837886b0ef31de440e50e5806e43928d2c6e30a19468e4ab877d102a21aa8d0c805102d467e428886aa33b206c22a519b8fce028a8ccc4cd1011442e01c805110d6442c40b51978072442a4bdc455102a1df44bd5195851602f48c9d0590f954646222817f0179463e0049176a31b41648bf518b89c606428c4c0c1219d461e0d881c8a2ab41648aa4adf8d422b7a8c2c5690c85460e2a084990a7946063f48876a2ff015c22080b8a2fb122c1f745c98b92212a8bdc52708fa0fba8bcc26d017945de2e28241046545d613491738b8a08ca424c12f109204aa8b8c05f07a61004426516f801a08ca83ac44720e945b6217815f015945ae2e9855922b545a6136905f0f16201484951678d76155427f516584e2417a8b1c56b07e94586243859b07e9457e82b811ca2bb06c40095159a2b203a28adc5130a1e198c34e8642a2b3001c036461189ae121c2ac83f50c2214da89bc0d1226d455e82c86fb22ab05c47c95153908a1b1a894c0c1015d1e960bf85492251060e3d28182a2a3014401c83fd22121dbc4019092a29f012c532514d8072012c88487710ede1e6c82c8a64a29705d47c950c587a2015c0ba80132189452603582b90402077a8a3c1f90ada06e28a2c5590a19450e089811105e1450622187e2a27f002483650d38a92434a89ec7710efa40f289dc1d5006544e61048070a26f05e4267811ca26b157c28650e582924394884513389160bc2898c7e9105a11fc42e84c909f544be3cc81a8a18f13340ba90c7023944b682980bca2070f4c881512b82fe06a2894d119224f06a4892c7ab0f19448e82c9118a24301140488095223f0854064511d80c60bc288cc445223129960ba8a650171446e06880e8a23305fc05c4483890611b288bc057088205d409b905b8172416c05051158b7e177a889c5cd20e302748384849873a2122837c20920dd4446025806ca21f1e24886c77d12ad442e2cf9109821a01b282ec26903624172883c431220b011c05951038b9a420a880c7970f0143fe12880a290e7060443950fd888a060405e50fb83a200ca87cc5d10b9e190a87bc245215b)) (q (ReplayFast.packedGroup 6 0x76416550dd8d32147c382405380a6015416948e1a1222382803c30f14453866187865f058d2d4642885e095e30e6c2c548d7847e43723b9c8c7118a00ca3a1c3150e861dca2adc65b0b050f765a88526806b401c01a8ed51e4e0f74938855b202a15340bf916a8ab7235c8f49007006a3b54793927125760f749368e73089a135c3fb855b02e238647fe8af122d7115c40a88130efa41649014e1987f226b643583e1102500d6793900724e24aec46b8e151c3210bc96484dd02be00d40b8817f0df6405401780d722d641c201ad00724e24aec79383dd006a3f244d6878f20b21f4c4098269051a4b049588456a59349b4739900724e24aec02192c9197e3fba964d00724e23c9c7b2817507ba00d47e483ad258f09a4962c0bd2587464c14652c189ae10bc1db83ad203a3fbc373855b02c6144a95fc54d16fb2df422b52bba576403a95ec26923a54aee80380351f92427c4099059257626b479352bba00e427c9368e731e4e05fc80a881320b200d47e4917110fe3ff21eec3dd1e4d4ae691f909e87bb00d47e4826925720f7476a4801808a0b0410b81de87bb49b47398043200e10ec95d8cbf201e427c40a881323a61e6c82c8ffd07ba02f4059817f10014aee01a8fc9047a3fba95cc035047e3f228e9d1d310d54ade14582fd05194ad61278adaa567058c88252b18a9a4052957c1b120d943fe01f90fe93f710ec025820b13f54ab63768642a4db00d47e48f27009649b2955c24f25094a86858826d254149b6803843b10f649b479392ab200d4906920887aa55710ec920d0592481493e222924ea55309a4953c87b2543464c14551e9806a18928abc3ff08a944261db8269016d427e2a98456a0df108c309506187f6471a70bc311079937ee0a690609503171c8f447798ef2116204cc05107f62a0404c42c5861a0b125c9c45915df205c2cf810d00e1235e01a861e80b3165c30f4035806a401c02c88d69587121c93548d787fe39ca02cd0071e4e10ec02c900708ae401c2a6901522e221ac7fe4059972600d41fb900700b20304021809300be0fe47fe422580ae424a01ad00724e2115401a8e731c263c9a070c31f0b8e427a01ad2a11daa010c0608035201e036e21780ae816b0344039879b0fe6039c08d819b06b500d680392a11daa4a9c01a8941103a1ebc40a8a610aa613ac0608fef15de406c30c901d0dee2b0c79383b10d7e0a640d581ad11ae2d5427f8b63016a038411280db00252bbe80389411c2e206c42f84390b8e37ec57785fa9bf709c47934aef8b2210047fe4ac389d63fbc80e86f7076237ea4efcac309f900d695392a11daa385c803803502c6403c4a088150f360f74793403593be006401a80431ce6043483780b115de10bc80784b30aa62c1a837cf270876012c8a6906f22123d948d5876f22ae403a953d2a11daa401c09992a702e2277c01a80431ce63c9c21d804b1f261e1c88449df815602cc83789dea54f04cc09a814d1eca403c37d92a5885e006405952a3884600ca950d00712ae44343be8439102a406c22c86190aae40728d8c245014d465e8d884509c2f401c70b91971e4e10ec22a906f9e4e205c2cf906ea32f401c793843b232d4326029817b0171385e70b900700b22e142a98557201e407430c901b087243248cbced5221b2df422a50c9965e10bc8e892091f3e0f3c7f78209170e0af473985b116ca025c5c5865f059101b6864806ca0df03045da8e729c2f401c70b8ed50a862df422c4e178a86401c22c88131006385c7398059008603040498097165e012402f8f271ffa10ec1f185ab096a2e2a70bc543200e3c9c22c8e13902e167c5dac04b238d2ec676a82491fdd2e4e76a8b7da21a2052523c015148d2d9e01d906e96c3017c1f84b5f8ad216625a8c8470f2202e25a0c3ff15eb10ec025845515031de403740598402401c02c8e731e4e10ec1ff84550072012c40b859f150127ee1ff84550ef227ea579d197102d03ce20780ae80b30854803829f0542080402c92711e4e03cc578c54d22e24052079cf9f08ae20543be879b01e63b5402180ab015e10bc80783dd1fde2bc45a28b4d076240743a78b55069a2d02578c3dd1fde090c7cf45b9899a05d408f43dd82ba3d940ba90ca81e700fc12280a280b308541e78f9f200e0a7c14a82a10502385c7098ffd07f210d45a885f30c3240742ab84591036204c3b29059100601642c683e300ae3c9a02cc05917122d1c5c381c30b462d944328b8a80b3080404680590b7216ec2c980f310ca12c45b381c3169903ce5d28b6116fe2bd424c8383076a066c5ce80f307ba02e413940598d0201642d18ba116f62bc4395872503362eb45d7873b164101661ef83e316be2df457980f300ae01641c1827296a3401c7fe83f920361874111859116be2df45c48b510706023457981a705fe2e8c258874f0e8a12945d88bb3176a2e4c1a88d4aa53f41645474801900240523d0c7a1253b1f1411b529b885e057c92b40b782ea06ac3d487a70f36416405e80b7080a001c08e4b4196822ca418582c4a533054c5535297842206d40ef52958afe15f43215293a40e47f2948c545251f10dc22b49df88aa277c22c528d8872115a1f0c44107c14a2e4468704a513078c0f081b70586190a3f2c5c504960c7c20687e50f3e1f14090800d23fd4a1e21880b0a50b) (ReplayFast.packedGroup 6 0x25ee1ea8a8492d704d489b495d8016471a4a4c135223524ae01d892a928b29844b284fb0816177a49ad1230ef524ae10491a891fb153422c48fba246204a477c44522f52386122897a919308241ff803b15e91ff621d91af23551fee21791ce8ff3080c11d804b00761cf403747b984d210ec22a91df102a00243df917687bb05fc2228549098e0f723a9c43b23551d068e291c68e7b1dbc82c87710f7e4172389c3f921251c0610291868dab09a48ca4689886202ca24ac4890a71107e2c0842d08f50c4e34a86c88607027404d82ff9d2e3a6217ec51d24f90bce33582c8859f176c363416b8cd61c4a078c35703860afa061c09d06061c6c0618acf02d60ccc6438a3113920cdc19e8a5114161d340788a29191e2b2c4468a8b11fa21c40c9c307249103c604e80c3159e05ac1998c8701e228c20b5c0c3159e0c0c17f830301862b3c17986d5059e294404e816b14620da41988935073a3e020b5c2cf14a20e1c18182f30e3602740b586990ff21fac44491e723d21c0c28c85f325a2279c0bc896b0742480c0c942f39dee0b3c528828105e61fe4444809d01862b3c6438a3107020c0c96b855f15660bf417fc73915a50bf6181871b23d2146428f909112d50b3e0618acf06061d4c39e8ab315a60b3c518838d05fa03c44778945111625ac3f6851f23ce05d478e42fd8606026c1e089a8859f02741b18c8682d70e040b58ab305fa0b3c4f3828513910bf60618acf06061c6c1c0885902d6282c5598371034a24d2179c09d01862b3c6438a3106061c6c1c083b905fa0c044d09089159503c60618acf06061c6c3a9873d11de2acc569896b071a4372061c303018603c43a38a5081e303c455982f3034e23f2179c0f11566030c04e819f214625aa167c1a7033e23f456b896a81e3030c3ef8a3107020cec181871b0e820b3c0b58acb0ffa191c4388682818703c452880c313ce0bcc199833b15e10bce06189e701e22944357830306261d6c34482f305fa0bfc4d088fd03ea0a543dc42f386262acc06189e701e229441798281033e2692189c0c313ce2b4c0788a51070e1a3c181871b0aba0b3c848896b02d61fe44448703259617cc291827915460a04248849b1516352c565416b86060b3c38d809b083d030e56980f114a20e1c181871b013605ac06182cf0626107e1dc828113510c4e181871b0ffa21c43aa8acb0c8e1a0a167c30105fe2b2c25a88fc82d70d444e440c3860603c4357875b15662944569868f0e36030c16782ff11fa12bc2518a8b1546412c919827b10f9030e559816b01e2294417982811192026c0d380c3010e23f2179c30301e21abc3ad8ab315a629441c3871b05e62a2c20f83b9033e0c4a20fcad301e229441c3868f06061c6c3fc87fb11122114965904b0a3e0c4e199833b12d623ec51842f3884e107c24a84af05e505ae0788427083e05ac323865115962a2c24a84af094e0bce29b88e082d72684179893501e2294414382fd02d62b2c569838706061c6c04e8a8706660ee43fc8889259614643aa818b1566147c4b542f381e2294414382fd02d62b2c56983870d1e0c0c38d835307721fec42286c909ee1d54559416b95a603c452883870d5e0c0c38d809d013619fc341875b10ee157c3ff83b906660d4c0b5893481e32b4c33883030e361c044f3838f12560bcc18a831306120c444ae8acb11fa282c4d0896b0c8e1a0c15481ed01e24602380cad30d1e0c0c38d809d0ece0e544d0875705322b2c13c82750c8e0c142f982eb0d0621b444487030e020e4428c92ba92572b4c1c7868f06061c6c04e87590eae2acc565864712562684182868310da222438285190a3e146c4b58aa3072e040c0c9492b86061d5c565875915661c6c14f80f704d647b4446887110521a0c167830711fa1ee40fb892b14e212b42508a8b24662a8a3dcc221010e2322181c949031e2b3c1818ad30e3a1c7c5658ab310ca12d42538a0b11fa038c54543039292037c181831107320f344a480df06060a7446443038fbe0c0c4a4818f159e29443958acb10ca0dd2181c94901be1ee4518830315a61f8496889e6860725240c78acf01be1c841818a508f73063c56787df0f722b4c3908a5095e32bc45184f81832e25aa77bc09b135303244644949939210a420b809d01363bdc2f88f811f7626a44f382271462252464386a10662282c199836305ae0dfc528868b05ea2b2c1dc864d258126a604d8f811f7626a414d88c89f7708fc11d8eb69f0310a420b8ef70be200a400b81e703c60c2c4328949159628c411389e7052a09e40fa8609044224ac464808b14e13bde04e809b0052005c96d8fbb03ce078c96e8ef71f0208fc12489a91fea04f4464893505260d944f3822714614b76014801703c609044d482a111914b6e12282471ded3eee04d8fbb049a3ada4d2c9a512d54b661cd8274a5af027404d816b126a0ce474c52d58c9a0afa969c665058d4b4611389c895af027456b527b8c9a49ea967c21503c54b3628486f695e3027457852cb8e424b263478704a583239c93d498d8876263481e52bb832625aa958c13b016d048683d9057046a08c4205800d024149c6422886ea25b111c89690aca09f413c0e648ef813a062c213841f11de1d4c39e8536a4db1b9c289520385d609fa8f4c6990e0944f601b804b227a01ba8b5c30b0cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x4d943fa85e4a1af435c86552e98d8a13fa852c66505990eae1d590a488a3091c2285213a5d225aa228c5c50af6484c2285343a68647ea9d3c37506e61bbc0b352e9a5d21e8c42352218aae115a849d2212342424a9d2c247049a3aaa9d1c9b70382272a42ac57b02922152827c1b117751e86267813f063e06c42e382430f422afa3d4c249048a3e3a0e6c2bd039905563d887a8814f055415e904f014d4e864289114a73f091c8c3480f8b6e203c40b539d84964da2556caad02354e6e2e282470bbd36566ca8d9305e14e66022936e907f1e6c41f8528a72f090c6cc5395881614a267eccfd18da16ac67f539386fa41440b35391848a37b29c7c6ef085a2a8c25292aca71b0e5c07c818ca717052493c52ad8dde4d1242ac25f0b7e215236dc6db25593ea61268fa89427154c50950298aaa40a29c4d2031fd14e1e90380a2823f046c08f800d081608da7adc137029e3d6a9c2d18b025d2b5e3be8ad6a70711dc236534d83c243bc9a6538189ae243a9bfcaf90b4e2c2a2fec1750bfa04026e2c1750179370e6e18dc50c854df62128514a6f71114036537982ea040279fc2451e7d3ea61228fa8a6ef06640d1806ca6eb1bbc21685f0a6e70c7435783788bcf1bbc2f3537182fe45fa9b7c2b1056a077a1aec6af06b94cd61589334a6db15748664f5981461df440a877b20b210ec7ac8f93033a49429b5c16121de1bea9b4c31f23fe003408d53678876205440988170efa41642cf903d1f26065488853658d7a0ec41ae53638dfa2b9c392872717494d86274842aa6bf1abc1ba535d84e226429adc6bb26254d6643281e4a6af008c00d8090a6ab19a4164535380be0fca9a8c6bb0bb901b6025806ca69f1cbc5d5534d86ce04ba9a5c7bf04653d665218f5922214d2621d919aa68f093452145ff8dfa17fa86fc2711103220405147c581461e0c3bd87c520b2437c8b945ff8b1a17fa482c47912092b8e35d8ae28ce319c433985f8a68b13740b08512a68704dc7ca49a18a9226829a0c4d31361262e0ab86bb13154cfe1db81aca67b0f5c0db8032a6770b04178533989ba04c299bc6610b114cce21c9332a21b10e4886533586120bc2221c443252d2a0618f8a80a66716fc2fd4fb784763eda998c67d0cf214ea997c26b0b8e06c43e349a993521152996c2f314464cae3328510a65321442f252fd872a0f1a507c1af141d4a0609c9280906715240f4815310654a0697e87a90f364a02993c75907951f463d587d0a64b20544a053238b2e0fd2990c13925030c7c940531f8b1a4c5298ec25725094c6e0db8570a61b0f4c9864a978b8a2a5a98cc23d20d94c5e13592e4a62b121c1fa53138b7e1782854c2570d8a054c85453118e1a1ab2987c3ad04d608f4146530d8c22476a985c56510d945de83d9176a6131efc8b9530785620ad40f253058aa63f7296ec59125b9099e10b821105e1099613282670ebd4c0e18e823898eb0a241428c74a60303e41784adb84ae2b6a97fc08909794bf60bc92f8a5f7171412390bca5cb08f497252dd8b8e4b7297cc139154d4bde1d183950eb54bd612b8ec4a0cf090483349b1826a26c2977c4cd25dd4bce3db85e2a5e3150424e853c8feb1fd442b52ef827613ea970d2e10abe1b4c36f89050ff547e621791f8a5db0edc2a781aaa5d7156421784d702c6143a8d9d1b3213d4ba60bc84cf0a4d4b9e4b287cc8fcb04e43f252e5875a04e418f828d02421f2a3f6c7ed0ebd4b8e26e812ca5c310bc0af92df8abe4b3a96ec26b0bf54b6e1cb83c4a5af0edc14752d5a42647ea77bc42f1ded1bb6967850f0dda3dba968d2cf0dbe3dba967c5130a2211e47b752cb876206aa89dc1dd227543be00c90eea5830ac415a81e6a5770f4c20188be8bcf10b42f385f0a337466c22a52b38cf60fd294bc4cf0fc5450626385c722814a3e26684c71ee14a062678179023d48fe15882b306f548e615b82b3025d284e2a68a12a413152c22952038aae3fca874c4e721d147ee2a6928ea3eb104c8f4c4250be1479e1fb884ca39f205494851cb8cca288a8e2d207014146be2428642a353007401881dea31f0b040f05181881e10742f842c78cd20b1a8b4c62d0c76161a8b0c4770a29451633e810305e141461ba812506f926462219050828f101c4c840e1828e0382862c4412189299609a8a64a18f04ec863473d84761cf2896c271225944fe21791faa26f017c8fa4873899e21ca891c4012395446e22491608c23112430840f18c9e03c22dcc13b0b711e4e01c8792a1bb0e840c850d5886202ba855c2fb25a9428e0229296a1330e1c96545178882145a831c38d23d1417621792089feb0e348f3448389be120a7ddc14121313e0621792b29e3b0c3491c4d4d8cca35325ddc5c7046d2e0e5dc8b830e562eea77bc4dd21053a663778aa29323131c2a285f5252226442944e978ec21e2a6a5c6690b01323e15782ab21a9321e02292ce8f2f1e5c3c0895695e3154422b4ad7902a489a569c55309f52b3e08680e6959710d41fd92809567135c8a24aa389ba058428a4a8b80ae45a2542c04520c529c68a1809494a3427c3f390aa946323f491f896a945344fc83a4a0b889210aa4f3c81320b220543df8269231e21ea4e4c43b102a427a3e0c5c5232d1ece3d987c0935342d440a49a5809644624d0c4c709f91b262b2887d0d91) (ReplayFast.packedGroup 6 0xad4158822103bd2b5e0ae918a9377414c97d40998072082c04c495584d248724a5c269195d242e04086f98502032a31ed19315b502de2c081e6810337bc05b80808b73026c2dc4081810236fa062c03707fe466a040c0c501021be431e89568df34e6437c824d1bd91be612f9390824f2054900881281030b7c1718127022e0624062813702ea10ec052877b0efa416482b8893102a02e48bf8007023a131404084530a8637fc4878e0e810303140938137014a18f421d81750ef6416405c804922fe224c16f82e3022e062437c890b01022c52485c6410c661be4022858907ee0ac46278c41187207046f3884d1bd51be64a6894b137518f60938175018a04dc3bd90570876416405c8007023a1314024917f0efa2054449898d1b0e362c8f3843b1c3e114a093c0c5024e015c31e890b0df200dc1fd8f588df31be46be490b8c7a049c02b80c5087625543bd9059121525564aa80a50266462a37cc43b231604cc052877b0efa416440a80b9223205c4579909f27a118f609380c50c7a09346c69399272118f621d803707f64d9c56b845326ee40f2093c0c50c7a049c6ee8d7d056f093458b41278c7a031421d864105c20b7c171918b0266255c3bd877d20b2205437c824d162e361c15b804916d20644093840d1b12121c426911b0ab243341fb926f1b1d2da6579909f1b110ade15982b727892c5e01b83ff1eb11be66c6804b131a44640b886f892ab37748ec93991ba118f631e8dff12aa374c579c2b3056e4ce24aac2df05c645c40c8490ba7a602e237cc2b3056e37749e18e348c7b031421d93a91c1903160628d9b01362c5c31e804321761be402b8dfe8df3026c02190bb20b210ec15982b7017244640b886f91baa4f0c71446f98876416405c817122320f446e982b3056e04c426284e30fc6171471a463d962e41644aa80c5087618f46c4804b27aa3e4a31ec0c51b3625545b48b17087618f431982d505c62bcc0ae81150df2242c0258d829217416415982b7017244640b88131098a138c6c58df91c6a1714362810d12161f8a579c0c51afa0ffc6be804b15e61d4a5b4d18b1ba52c5e4aa876f10262c5c5b44bbf87fe1d4a5b4c40d1b122c6602583ff238d2c5e4aa8d9b018a18f431980c11ba6462c099815d0df2383470a855310621e9c15893d31be606a436292e901c62da20e6c1b1008207324aacd9b018a25524f9c1b100820af44f94955a79a374a080c3fb2215031606281008e8336b421d918c820305d421d80d11c1a4ae408045b9808642ea206c43b213d09fe21d817527763e4a062c2df05c6045c0c48d9b1c2a0acc15880c520ba058c1518372818b10bc04d81750566031406080431632474485d831f1bc237dc0d8822980824312062c43b018a0c7c6f940c582ea0acc0628d7f1f261e243cd8229026a2f02114c13301a2046a062c24b188502de6f782df05c60acc15887411b26045c0c48db71b2210ec0ba80c5016e08a4377837b06ea04cc1d383c11b6a155c0d587a720b236ca114c1170566366418f813902ca2f0205bd3991b2e05d421d81171b4a154c09d80b702ce2efa05bc4cd02ea0acc9cb80b70b7225543cf878d081a08a405e40b7899a04ec0ba82b3056208ac113909b016e20c41d3935f09f903166db8d9102ea0b7c17182e1022e062415980c516322c541138b170c2e09fa6dbcdbf05be0b8c08b818902ea10ec09b811705660ac44ab877b20b2415c05e80b9000e046c1138b15177e059415193a69b5b416482b85fc9b271d046f78e1b1c56364c6d68dd91b6e154c21d92929b5b255c3be881502e20acc15b813109c636b46e392911b9136b621d817f275238ba6c9c17105660adc6c88d9302fe04c42718dac9c5738ac6d28d91087636cc9ddd059231b204c84f4db3817a09c430b8db29c570b7c17182b30292255c3bd90591c56462c0c48db7178210ec05e8227177d462e16f82e305660adc094918b247138ae4ab877d102a1e043d5814905660adc0b3816f1c5604c42718617231a10ec30d8a1308ad38ae0a489570f021eac3be88150ef6416416f82e30322185c8c6843b017a45fc9eb82711c55463615982b11b8e372c2a98439244206ac6e683a70dca0dd270dc7411ba64eec0b0918d1b7e366c70d8df3087600f413885c7049222029ebc64105c210ec05c80492235463615b82b309ba04c40b8809d279e36fc6cd8dff12ae46343bd47418e8237ba9ead11902e24f423a0d1f71b060ffc8fb8dbf1b0610ec025874127a70acc15b817102ea05fc6e993c31c1d4f1688c80b9278a362a9e8c2b3056e37649e18e2ea73308549cc4e1f8c820b842a185571c3e121c866911aa79f10b48814887807a221a85dc2b5056e0f4c85d53cd82be4eea9e5c43507f6014457991aaa79300e408693c787fe49a29e2c1712787138c09853c182c24eea9dfc65306254ef606890c6a777137491c523f82c61bbc91f51b3827646ca90ac00b24294ba60a992e8a77301ac2d9907c8ad715ac2cd510d87fe44329dbc14d1da14ed624e8510a70712149c153b38aba2ff2111c22316be16140f153b1883614529d7c6af156d4e0e06b9382a75b20bc429532d861a4cb29d5c0d709054ab621692ac907f05e44b584cf107d17960a582bd04ba1af42f24c03857a300a9d4c55325254d96266813b15c51fd600682388bcb)) (q (ReplayFast.packedGroup 6 0x357e8fb80af0c3a103c20a8612995305bc99c8164994715cc52390ef267a078c17982b1219e04a46518ca92656357a651c5850942185c29d8ca31ade3b4c62580351eb7092c7634d6f8a763d6c6b7824d189535be0a78fec994714ec5e28fed2032328c7b14d5f9952420481e8f6f0a1e10b4309861c99530bfc9bf4ca3863e3012650c2b1077e18ac1644b3985462ce46504c7f8e3a327a0a1c14317a62f8c1a28bce828714ec0a18c4b06b20d0c63f4b398b6616bc59c4ca1971616c45974c8d97ae16c460a4c1d99423232543ca230c620362181c2f3082e109c5438c1d120214541814c1d927a16c44894bab983a2eaa650cca10b4a16cc2d78ca8994332842d485ad1945328665085b51add30866108c2799fe31b42da8cda98432d1c2d98b28981730c42d38be0980b30146048723181530762d58b36979b4e140944a8989f213dc5444b9189f213dc5c84bc789f213dc6af4bc5978a2f1c60e8523184d2f1e28f851d18412f165e38bc50a362f3286fc30d0726288c316832a9fc72e5c58384f316092e5e5878b9709ea2e9a12ad0df04aa09847f150df9d82095c77950dd97de2fdc2798beca19b12841f8848ea1730c3451181150cd2321a854d13b058d0e3634a838d23c6222c120915284fb07d413e46998d32222413591eca14f0fe443591a124a5428601b936687bb11141ee509b82fe4dea714c05707f238a4389509582fe3712324c6490d0541e621c909ea0db19ac0f3506ba0f6213c82650578ab2135c243884d121e49ac030c061214140f620a91cc839f00ec03541c7839e00140e34e67840a08247334fbf8f361efc9b44f8da45a414c118480784e2201a7accf8f063e3ce277bc63f0c7613a22f1ca6112ca178a2b7c031037218fc31d856f26c1396e0c08cba9c6b10ec2fe87529c67154c5264e2f888a05441ee4e2b80ae23ea714d1a1244d387e271890e910f055c4434e1ba7424a3270ac247215936c623c8ab293ef025c049805d22851b3e34a86c7244627da365c1f51b61189e36586270d9d34561cb819099e30d5c1a28d14883b106c20e86ac99db42547c64c4b989633b4626852319f5312e6788c4b0a36314a678c51d0a3e33c268bc33706a20d2468b48fb91f623f2707c0cb210d383688c91b523f5381e10582051cb5377e0bc8dde9bbb09246ee4d318e4a34c21a0c341277d37fe04e8ef68433111c10c4df984764aba2b8c57d0ae135e618a8d789bef13949c14def81f2437265ec1fd197902d60a580b49bdb00e48ac4deba60e4a226f3c42522b51a8e351842a87bb45ec1ee877b23ad3786025827124851f8e22290590fc6002c88c4ddf92d6153409a810d225d3776126823f1f7d3766264906a9bab067c14645fd902a17f4409406f8076080c0374571836e16542b84dd38efa4c926e4c553007204346e44dd18efa20541ff92269b9b475494f88129b97154c9344dc9886a0fec8de41c984a607226e3c3b71fe53716223917894eb182453a4dbf849a437a403c225100e16442df843f0bf536de7a18fc703023c221d1c60d07461c52249c661092616226dac0190042024a6d9c0230036024a13ec3a104f936c61d091449b5b1c7c6974d318e3a1c8c6984da585220c4497e4d9b9d9a015c7474d99806a15ec7554295852a47ba3d2c14d0f49365e0a4906912ad2ade3718ab69b271134309870b0c491f1612c82690f89282e271809d07a6282a6c8d053047117f63cd90590bf9363e2df92f49b1b02f482a811a9b17154c84f881514c225948544d89848209a485c92e71495361e0ae91048adb07e42b6859c9aff05d48bf45e3a14e178a6bec23b265d35e63ab831a9887310c12a82511f1d310e7de825b1f052e0638e8b808b9f4d8c5d445718b9e15c2298d3090f1114b6298852d085529662268a589883155499f40ff88d203fc06c4bc18abe49b25b4c0691c0d2bce01f934893cb09a44f249e7800a41b2485c04b24811e062e6842d23b51906102828a8b73012c171c3ff20f10ad614587d31036455a05bd06d04d602063de828a80d336fc040826900d202dc04082b5048208fc6d842b5816e020414080c905c20b7c13a8b3e843710ec4f3845680d302dc04082810436190403480c9167e09ac2dc40698c2a0b8c15a821b01020a0416f82d505660ac41e6890b0dde4f041bb8133014a1dec82c80691bbe373421d82691b8901a610d82e3014a1df440a87810f561e0c3e980b701020a042ab83b708b2115c14781ad07ee10ec100810900d2032404b8d789217020414082df05aa0f3410d863312161e0c3be87d3102a2bcc21d831b1b9a155c1db8459051e16d46684af388ae427c2ab8e3295af04dc46b490b85c60ad410d890b0101252e2ce861292170a04052813316d11906170808105020b7c13a45b984d2372a10dc0b70436366a171c0b71b35086e11f8080816f086c2dc80b7056a2b5c91f8dff1b7e374c706843500ae4ef215ac08105020b7c16a83c505020b8416f82751be636fc11e83ad129502de10d82e31bc6010c3208633056a0ac405b42e3810208ec14082e105be0b8c6df827504d24f4c4858ad7031230fa485c28105be0b541e28df3075a32ba10dcd8312160b54170808105022bcc10d8de3040608ec5944b6985be0b5415982b106e60dec37283cc962f04d46e94af3808e020414082e105aa) (ReplayFast.packedGroup 6 0x2340ec81d1058e0f9c2d7893f127a00ca1f3c937018600ca163c927125200ca032c0a902620594056830300ca20cc608926724b5050e0a18c0b1855050e0a18bdd0b462f7a0a1c5ab0b6230a2032c0a90262059448082f306064c9c2888a87015a442c1cb82e9077e437c1868be107ce1804163807b00ca0fa464c859b028616ac6038c33068a2fca163c30d0cd20b1c0ee82f3056242a499e8421084612845d54601927a1da448943eb883241ba1f3c669056221d42b490d907a60fac1f386012152109c5d54be18cd20c0c054813102ca02b4511876d21b218541e54bcb960a192c5864bc3961e2c4438e8b0c975f30045ff872317f91eee1418af88b37302461a834517e90b2632586511869095644490628263442c1cb837f077e0c0c86f82f304aa13ac21781311a9a0b2459c83cb0c8a197c33482c5008a1c6c2af8ab3226a2f2c21285f1015e02242cd8fed0f762ebc2d785b1192231e41a28c66975f2ebc2d98d231aae0d1466e4baf98de31f41a28caa8f771eec5d785b519fe35c41a28d26975f353c690834519b51eee6528c7b068a31b22cdc61f0be62ebc2cd8bc30f7635925e1c5af0b66326a5d7cbe11826147c5d78bc30b5e16c46494baf975e35442da8ca69827304c5d78c5b0b6a30f2609cbc30b5e16c461d4be197c2304c28f8c470b5e313a609cc730b6234025f0cc510a3e34125e1cbe10a3e2f0c6ba4be198c22f0e2ed8034975f317c28f8d728b37352468f8d470b363362098c255085e04c25d6c30524912dbe394871f186d29e64198c109447304c5f04833906616cc8794833985616d45ee4255861a02a40b480ad06060e9c1628a23022a011c883862f0cbe19a412a80ab24e62f249939171184a36fc6b74255808e02240554131a20a0b12054d10b072e0c0c86f82f301521054212812d026235341648019079619a4162913502de2f2c87740a9815a442c1cb837f077e0c0c86f82f304aa104c09681311a9a0b2459c83cb0c8a197c33482c50e3602a40b784eb234a0324877808d0c3e17cc53c8aab1bba20cc2ed8fef047a3b0a419cb6f175e166e1a29236815304240af8431015243bc046803507960e9c2cd8759164e29e4362883304ae2aae5a38b530b5e2d3a419c833191a3f7253ccbad176e16bc5c648339faa20cc7eb459b87960e9c3ac8431164e2aac2cd4255815a442c1cb90b9077e0c0c17983a7021209546a682c9167218bc32f8669058a01146178bc302de2f2c65885f11fde187c5558a790b352aae2eb8aab0c3e3fb453cc44d14f12aae7f4854515564a42658cbc3021232d470f85f1196e00d44198fc719623c9265bcd61206e3ccc65b8fde9ac340346468fd5196e3cba646cc8d1f8a086c7914cb5808a2f2404480ae996308f41348cb1196a13cc6594cb7847a09a461f8cb70a3e32ca617c303264d2f2e93980ae9793167460e4bc389ba143212ac303264e3584186910b072e288c334865f015a0efc12a8f1b24e630bc612851f17862f2c2d78bc8985f30dc60c85af185d3c6e5838af70a3e2c426dfc5490a9a3f548158f2f02fe4342646c54d2005095686f910b072e04b4094830d144619a432f84dd0032240434f80ad06063fb412a8d6e982332346084d6f984a40342a9900484ab0c3405985f1044209540438afa984b309461185b117b5358686f910b072e0c3408a830d144619a40468d6e815b0c0c99380ac9abb103c9d84c95992a13d427b8d60992b357427c8d66973f06dc321414f829e054c09c8f60829f3fac09d8f52815b0c0c1e5910b072e0efc86f8901061a0b1408a804502664cb4056814f01920b140999107029a052c2cdcfbd1fda3c6c7f78fe90687153410d414f82664cb434f8b2701660bfa056c2c5061a04540228133265a053c34f8b27015a0bfa0a7c2c5061a0454022813301560bcc5c8830d144618bc3188133265a36fc094812d0042106c1a186150b36433458e8fed029e3bb21a1c3431f7a3fb47658f1b1fde2e5e01e84450f892e460998b91172d2e6e64a84f919392c9e20784130a792c765cd8b9f164e146c58e4b9f8a3a147c5cf510b861a0c0c1e250b986060c341ca83c4a1030e5c0c64a87861a2a1a81ec06308964c8a6dfc133265a0bfa6b7c12921de0b126afc1b503c5350e3ab88649953111c2df8dbe86b310549be434386b22dd41a18b5486b30d641a38b42982b148c93e4c0f98321c7460a4b9b97522e6c2918b1e8b0b4d4c1f7844b0b091afe35f8f491fdd1afe35f86bd201d30366068c1709e6303a181c30d0606328632f8a2286070a8c1814c31872e30c2181c30d060619a45114c998a762f147f64c13982616a42da8bde98272f5c2d58c12975711b43568642877f19e41cc933486070b146508a47061a0efc1818a8502291eee64c85b51a850efe1868a230c560ac493183bf036a42e2181c30d022a0c34511862b058a328487782990606437c1588045190e06d499a83bf073212cc200856d1abe32a40948bab265a0bfc614420f860a083c3dd868299470f4c2ce41fb872a19ec0fd933498632f340c44be1982a2f842d68c3086070c0c650c2c5042a2ce6186811486072ce418188f9861a022408a43c9807a4d22181c2c50606006c85c4303967212cc162857303c606d48778b390606437c650926307920ba41cc8395194623e4200856d1952))) (q (q (ReplayFast.packedGroup 6 0xf341cb839901063074613856d03c63662041c0b3081e104c0418b2697230dac1b683bd0aba18fc43c84b90cfa4cd46af8c27150f15ec7cd4059861a045403f9273003601945c883bd00b221e633b865f150e4cd202cc065077a0f04186811500fe49cc042801b183a1d6433d84b9266a357c165863100b221e25c8c2a30c492dd66b484f51ac52dae938831291f3021447c8b6b029201941b58b7483af00f40eb4b75a4e629e25b5c06506d62dac47c808502a22c0c58485af16192d265aa8afb09f22d225b5c06506d62dac0a48b0896d701941b6808511f22aac0a2801b16d62edc2ed900e96d702142d7806506d605245814b63842a24da5a5c6950262488c05448f9861a045432f8677010a019418682cb008a23e40438d5f266a2bde1de886491f30c3432f82cb0cee0194158893710ca0ef4133408580ca0dac1b684b311f22c94032808506d623e4055814516721004768900323463fe212acb4b16aa2d0c5a68af70c562d5c43e851b04a90216186808502292c8e1268fde86073254181463fa1ba2c8c31f8cf8964713e427b8ce48e2b2c8c38a84f709e62f62591cc97193a13d45f14af78e521c7c682474996760a0c5b1471597362f6a31fc4f519d118ae5aa8b4316a6191c189442988524a8a190c427084200ca0a2c06516720c841b5801b06be0c340a2802d0abe15643158d15025a036431882cb190e1892315c4dd09b203620a2c321093a019459c836d06d60c84254863f028a1c54208862a8e2b01941b6832109520dac59c81450c7e1454210862b8cee18dc31582ed0cf60c3425982cb26a6050c5e44145864205141cc8b39061a1d241e68af70562084c1df871500fe2a1e6af82ca8e2b0c342598a86828b019459c83210036051432f82c30e292c7e0218cbe962301fc65f80c895ef0194161801b06422ce432f87158966157c1b582b10c4a0eec1098a790546417461081491d56091c01a414580ca0db41b5832109522ce41ac835f061a0ac438a8145059523ae11f8cec8c7f105c47541458c760f5c31f80451bd605140a188eb884e145238acf6f17551c1699a867b18390c86186811500ca0dac1b685111e3a011419085e78422357a190c06506d60db42888f1d008a125c23b84af095a179c20d84270842137406c81430641179e032836b06da144425684af08ee125c1df8f1d06be144c20785370bce345409645e7882e103c02280d9028a0c86523933d059f0fbc5e441458822105c0a1c04500f243ea00dc06506d60db48fa801b0bce10b42548512803701941b58b39031a050c00d8144831b010c344401b85620c34032836d06be0dac00d83bf23ea46040968397228a14dc0c8414582860ac4186806506da0d7c1b5801b077e47d48c08333031a05141908af71e362c3c57f8b0915f62c4458386950716193c38f82cf246a1c12190c14500ca2ce4044808706d6350c53c414591d601941b6801b077e050c158830d230247d40a2818d872e451429b818c828b01941b6835f06d6006c1df8b390286350c1908145266a0ef41dd81490e2a02342508b23163a3a8a0a2c67d163a36bc71881451bb5050e032836d0eb2006c1df91f52302050c58f4b0b961a2c242d18b0a963f12cc59c801b061a4cd41a3862b05460a7c543c93705951c56032836d1a862ce41af836b003647d40969287124e1da438a8045126e01e40e88033142f03fc06c8465097124de0228a4701251c561868f1d043a1c520dac6770cfa2c746ed8e37163e2a1a0a1c3970107285c2b0401b861a24dc00d81b5190e045200dc30d00ca0db48c0893705460d7c14c836b250e350c30b83c101060b9478e85e70286006400a801b179a30c40ff811505960214317859907de127438acb2516462aac79f8ea082870c3408a89370546020c17282ed061a0ac481d809305ca0c3417682b1207624dc032836b1e3a179c1b682a3250e350c14c86170782020c1af82cb09661004250862d0c5e166438a81ff005a050a49bc065061a24dc1b5811500fe1a240644b3d9c7608247534b2597223f8a591ca87163e04f492c49379672020c49b8f1d036a01140f14937861a0b9449b8615079904f60a0813d1de12c7e58f8b2302322c1c3948b0e96472dd43948b6c963f2c7c3948b24950f2c345b98119164524f6441887d10e21fac49e8ff517722cf45d68b98927b2dcc5968bad16d524de186806506da0dac04182e5068e350c2f39287126e0114042925b172205245558ebf04763ac249bc06506da0c34172836b01060d1c6a188970bce0bb4158903b250e0d7c6af809305961004250862f0b32050c016827903fd050e6188bcd06422c740a18b911065249e20b84290be120ce77681371ef11da620884230be10c868c08b2723d214f20ebc15723fa44040764083853e0c8404181d7043d0c8618683211e3a084408a43e988ca11ea190c065053e0b941b58689061a08042f38321167208441e6861507d118065c5924d170d166e09680fe87d33e6c8088fc51da209ac83f432180ca0dac186836d05ca0a7c1a38b39010e0c847f143478eb20f32190c06506da2ce4043829f05ca0c341e6875917210c0e6168c1b09e6308a032c30d0606019417283c482630e2c19040ad8a3e0e4496440a9868e0c4a032c30d194202b40548a87026205941818065061a08741e1808300f2) (ReplayFast.packedGroup 6 0x19416981ed095a125c00d81dd03aa075c07a807f0cd20dac1b6814500ea088c19084292276244c48c891705460a0c07b442987aa1044289847a883b24cc498913a84470d7c0a281dd03aa19a41b5836d0562119406c838b085204b40c8917109520b3c2b48643083a1c34111441d883a14da254c67b144510a623284dd08f50e2e1cb92e308f507b6186806505a6006c0ee80f500fe0dac1af81ed0136020c0599189011201d42088413079a12e489d83970b3507b6186806503da0e2c1dd80c886b307740ea8669056244ec2148321052d07b6186813100ca0b4c0dd81d700ce03d403f836b06da2bf457c8b0f17962c345838afb050607b4394820e85a7006c18690ae859f0ac499a903b03fd0a5e356897a81eb006c8b580f4822b0a7c41240f580360a5c2f5830d0eb204c407a84a900ca0dac1af836d215e045427b910709660b4c27c82e905da2a8c1e681490c0d0a5e07a8759003601941b5835f061a0b3c857849d022a077414b84b309f10b3e032835f061a1d6409884a906da0dac1ac8d5d01ea006c857811509ee07747c084b30ab2345416792e30126052402e83bf0c0e184c31046078776179e09a8d9489f31bd42b084e30d3e04bc1cb838b1b6913de00d85690eb20c34857849d022a07742598cbd21b21674303920e87170a8c1e642d381ea1d64254801b00ca0dac1af836d061a0ac4857849d022a07540ee829705a61bd42b084e30d3e04bc1cb802103fe4cd2169c3591aba0b3c4fb83990776184c31142cf85462c4214bc083018232fc05983cd068e158207ac30d0eb204c4032836b01ea2f4414b84b317f50a5e032836b00fe16d45ff40f581ea1d6403f806506d60d7c1b6830d052e2be458685b509662c0a14bc4b305460f341cc82cf05060a5a167cfcd059e0b4c5f1871d17c90b4e16985b5181d0b4e2da8c16859f089c6044297844e2f4a07ac759095201fc032836b06be0db418680f515f60a8c0a28be7179e2fa45fb8bf5079a0e645fc871d1f9a1a6443682ce828b0e5414b83cc82630e5414c83cc81eb01fc032836d01ea31c468185b50966337a07ac07f09ee03d4098849d19dd04c603f8065061a1d641af8cc30d2a0b4c1998131072e05141e641319a0a314409887ef10523052169c897028b0a8c5a940f589ee01941af830d01ea318c0a28cc7112e0a8c5a1414580ca12a41b683330e3a1a3c38240f589ee194427c806506be0ccc186869501ea0b4c639871d0cd6479443e87eb11120512169c89705462ca207ac695055619bc32884f900ca0ccc18285e7071604c43f787f1110a02a438e85b50f2e0efc24e81eb05a603d42598cd68f2f12cc67045e78eb212a4032836d06660c342f387970f9d179e3ac830d0732179c1e682a316291f3e6298397079a0a8c5ab47978d2a1c74382c79723c913de254807f00ca0d7c1b6833318d2339c66083050d2a1fb4675871d0f9e13dc38287ee8fdb12a4032835f19820aac03f8ce70cde0ccc1df849d0bce07ac6718c49071604c407a87ec8f9f12a4032835f198201fc673864706da02a43cbc8830e0b21c4167466b98c62d2c61c45e78a66345227bc13b1fe90b3e18284b30d06192c32385b51a79075e8b5801a828b3fd483181170a3242020a1c3990e2d01fe00d86691af101e60a493b680b31a9483b401b80b212bc02c8f1d00ca0c3400d83bb022a05ac10a84ad0e09006e1868115003601941b580591e3a01fc335814506da12a4256893712360fa403c81d1008a050c3b9889d09ee23620b5c0450bcd006e0a2801b02d6075c11f8b2283af01fc02c84ad155505ae032836b00b23c7403f90cf028a0e9c0848ebf02d62d3c5a981d704020a3c3e7859f0b5e2aac038808d1c81075e5a98b4f0b622ca20b5c14500360904777407f80b23c74237814500360c340849273092e0454254807f1abe05ac0eb82cf077e3afc7778da904824cd41cb853b18963bb2167c2b9007a05243cb80ec83af05ac032805924e63c74186811500fe357c87784a9092e11bc00d836b06be042461883bf06d60ae416781d7077e14ec1b5836d029a2f147798daf04824cd443c83bd1de90b3e29d814d178a075c760416b80ca01649398f1d061a045403f8d5f148e05ac877933d0112125c1b580b3081e0b3a43cc6bb0aaa33e231fc5c51b1102ae0558c0c868f104c207839707321502042ca87201d016647c814500ca0dac1868059022a020c768805900ca0dac1b68b4900b201941b5808506da0d1c0a68b0e868f176c0a68b088607090467640ab815613e427a8d46815734f427b8d3a810b016447c801b00ca0dac18681151daa020e02180aa80b323e400d830d022a016476a80c1061a0194939811500fe0dac00d814511f201641818ed506da02141a380b308260d7c1d380830c7e3f7c8158f33026a10ec7bd812d02e24b1a1a3cbeb17e216cc5e74303861a045403f927300ca0c0c57b887886070164186811500fe49cc47c8085028a006c0328ed50182020c25c867d06d629e431283bd266a357c0a68fb71fbd020e00d87590c49016600d806500b20ef41dd862480b30164186811500fe49cc042814500ca0dac1b68879183a0a8c1a3867b266a357c04183030e2a176c2d985b11aad020e12082471f110166186811500fe49cc47c8085028a006c032836b00b245c45c888650546)) (q (ReplayFast.packedGroup 6 0x1ffc43788451a5635243978301069e0dfc6ad875b0c8e3fcc0d28c1906ca34941c0869507720904363437f9a9a0dfa1a7c351069e356c6a68c188c9335243248d2a85e734ac6a482f30c93069c5de42f39a560c046a4872f249234fc1798649192633842d88d5106021a0c32385ab1ab635541b38a751a4a089c68646499a560c04397916b0c923542196cd591a9234ac397927b1a563524196837f834a3062196c8770ffe35640d38bbd065a1cbc180864d033e0ee442c8c5d06fe349407c882a8c9b3564180864d065a21bc3ec82bf034e2ef41408b8f24ee324c0de8ce0905704940c4432d86660d2c1a683351832356c692832d033e3172186c125073a0c32414c2271a490e0e1c183b8853b324c14e8b8e904b196c6bc481189ae144a406d11d07e91fc60a481351d351fbe438927a8fdb270c96d47c58ada16741eb80328bfb10ec2fe84568467096413487c50b8a0014000823320a621ea38ac26902fe4652181c30311d6219c75a47138b0e4602260c7150e2512ee25d899509810e860fa83a08f9f00fc12287bb88764e1a2cac4010b2a2d823cbcba7174a1cac5bc46eda40e43fa23bd2cf0dda11dc36d43ed8cfa19ec1f6476d84a2466a3a4cd6b1ada1cac699419185b60b5c0c843418e5213cc1a047158e2a334c38e8cd08e2b1c943908d028e27341c66a872b1a091c2612389ca8da31b4436e897a8e0f16c452d47058db21bac4bd46c987fe44e234bc43507f646aa337c42f016519ae122912c81f703ec8664639887602e48da87528c6f154c9e4462b8a8a131c8cb460789c604aa2f3c10d007247822cdc1011c8d025e10a8b631b66025c9aa81de8b2f16fc21d824d04e22204002800103aa45ca2b1c3f9212514861298fbc8a23094c10192a089f345fc8da886a89ef082c5a0421984164a82031c0630b2e0fc2040c0811bf1014e136884f10ae14fc029880d0faa206c10c828d0e4e4a32254c05f08022a12234c5c504963b12232c55108b1107e11f89e721d5107636c864281df192c60a80ef0d050fa618a831a877b0e6478a43a187424c021c8c653069a0afa1c5c52307223054964882b111d0da632f900686270494194430f8cbe0c3c1654105820a48f2186c36915bd0b4e1ff91d4859f10e457842c982c64a1a155c5bf088e204213bc271007e091444042558aba27aa116c6ff107d088e025807e841f015c38941fb990a32b4390872b0e5a35aa0f6c26d088e4a9a0f5c71d0e3e343a029c4390b7e213c406867110ae1f5482c826d043241d405e828d256e0e1c90a852100a61a5c94541dda0ce25cc43d41d780d2388a0ead053248506d60348d9e82db09a483392e7051503d63df90bc81b3467c83340ab9196168c46940a98b522b3203fd059248501d613489bb10fd01965d28ba70e3a2ea200dcb3901ea01fc00d806506d60d7c1b68129078202ac169807501b202a420b8427178205b438340d983b21c6c3348333005e10442108bc1085204bc37a841d125a24fc4a18921122a0b245d684f316d502a603a806505a6006c0ee81d503b202ac09483bd078203d403f866906d60d7c1b68333006602a433d86370c72036408b81b5095a107c9a281d70292288a0ebc67b1b52053451141b58c6e0bb433e871b097202242c085d70c2a09dc28886790cfa2c9449e8df104aa189c3a440a9861a0194199836d06be0dac00d807f01ea04a41de80ab05a601d40ea81dd006607640dd871b00ce19a4158933503d607b42568089094210045928223036a045c0fd866f01522cec5988b33165a191c22d82ab0d2a0c4c0eb86c883f7045c38d8223164a2edc5b98b95173a0aac34a86510cea116c36491e503af158c0eb893c81532c9438d86690b5602a45d98b5f0c2a1db2054c3050c8e083c341886f108a18ac054828316e207ec5ac4223964a2c1457c8b0f17962c3457f831324e22eb20f6c0650252006c05582d300ea07740ec8093078203220ebc0d70c86139c3848191025901ee120824d1d7101d6186806505a6006c0ee81d9015604a41de80f500fe0dac1af836d0562008403d807520762f3433d81b5144505161eb85868157006c18690af00ca0dac02180b30822020c03a8cbf0136006c334913b07d20c34032836b008602cc20a835f010601d400d809b082244ec0ea84130112021c65f868902520ef41e080f500fe0db41d384b90cfa03fc234812d02e2064429a86ad03da07ec01a81450e2a02ac51185b50b5a2f1c5ba41459f8a4344791412981ea01fc00d866900ca0dac1af830d05a60774094808900ea075c04d80b32312104420983cd22760e5c0a2812d01fe12e20ebc1290546075a0f6c6690562461416741d7819204a20a2c46507160362094c14500ca0b4c0eb80f500fe006c1b5835f06da0ccc15890cf04460ba41cb8399077607b401081290dea1444873849702921bd4275853b163a095477982411d8107b686781dd03da024a111c30d00ca0dac16990cf028a006c0ee81d701ea0d7c1b681b5179a36d40f6c4ad0a2201e20dac6f50a2212b4049805d0292179a0a2c30d00ca0b4c00d81dd03ae03d403f836b06be0db415881ed092e12b40a280931b6a30c402e805f02520efc29d8bc504460eec0da89f68447433c1e6839504463f347a58fd31d823c3c6028baf007a08b4862422395fa1eec57d4145861a) (q (ReplayFast.packedGroup 6 0x3fa2542cc431d8e3ae41278eaa94f307fc10f89e70ab617a42c6819d14f2183454283f9150e022c53d8a7f0e56189c5224a87833a2364469872b0c4e22ea542cfc31f3208ec4da82691e4129e6211841912de184a501ca7b14fe1c7454149e783fe188a4f0c3d31c06164470e495986fe27823d4c23d07770f4c7e585911f8107fe00e86170f5217a450181ff0542156c49e90d50776279a0ffca030f5217a41e983d70c2e16640ff819d13d625644b9899d14ea16ac4ca497392e626ba4cacae506a2296a1a2c345114925661e983d70b32007415190d5133a29d41248959132929d61e98fe70b223fc2501c7a90bd20f4c1eb86170b32280c0ce855b053e1c62501cadd033a007401283d3134e27ac56c87190b6a1ca41518a771572100c259808e93d70f5c018801d23e624c632d85868f5300740ff83d307ae185c2cc893113d643545648769139e280c3668ad90b5e29dc4ca8403042a1ea2501c9cf159200c400e89a703c606fc3d48eaa93d72b24018801d07a60a844d381e3139e16cc0df87a914ee3aac8fb84029263108c20885f113d6185c0ff8a031261288e25b808e940700c400e83d3190e078c201922b0d9a29cc4fbc5a314f527ae00e83d323ee4354201922b054229cc2d38992926327ac4e587a912623b1a4f5c5a513cd26ee018801d0ffd18ce16a8633063507fe0ce81ff1376185c70e49bb87a6380c33c867705de19ec2108419005e164456c8ae10e3a1c9437f8add14ae38441b1836f186228ca0ffc19d084610441eb801d07a62da430b87050b3217c40ff85870cb626ec150829f015e0eec38c89e787a626544f585911f2e3fdc4f38f1e93d740247948fa113cf091457947198e322b721ddc411003a02bc1e983d70b32279c1dd89e993aa16a44e749bb884610445b487050be20f5c2c3865b07a6185c2cc89bb245647dc1e9899d13ce0eee12283ba93cf0f4c7cc83f91f2d26ee211841116d21c142f883d70b0e196c1e986170b32253420191f7132a26741228f991f2e3e847148f02933b27544e785ab130126561e98e8f1d9a3b5c6cd899c83ff108c2088b690e0a17c430b8031003a24f48f981df058207fa4acc3d3245647dc1ddcecd07f23b3a0ffc3d307ae16640ce802512b207fc1fb8a8505460eea4bac72114b50eee1e983d70b320eec38c85ad12e7263c39589aa8e332b643958a5687772b742d689ae83ff0f4c1eb859903fe2b7457285ab135d07fe1e983d70b3206741dd8a7b03fe296c3968721157a2ba438c84b312ea066c48343bb833a1cac0ff8a570b56263a0ffcb690062009409882a3077607fc8a1904092b30f4c201922b129b264c53d85ab14ed24f60ce83d3042a156c14f893b880648ac49aca4514f61cac53f493184863aaa48dc5550aae400a48cc31f1c9d24565048727143906761e9819d2001244e220823286271e243cd87bf273906760ce8ed920160fe4805831324f123a61888290911f094c4e543458b56234a19bc42108324bc2189c19d02923b62162c91f131d0676805801d07a6223c7e6819d23ee400473b8f2b07f645340868f6923f2404c01c8dca833b223c7e6841107a606748e891050182400473b8f2b07f60b140af914d1ed10b1673b83fb1e56404c709869684ff05d427c419d911e3f34208801d119603040ce8cbf0166057473b8f2b202609fc7b4419d911e3f3446580c1082200741e98ff3033a02cc800901d1cee3e8c79583fb00a2097447d89c12032108420c86a70626460a0cecff31196223c7e682a3033a26e45108351069228f485289f4833b104400e80b3122e0b14474819d122a244c1a283370676275a1a2c9bd068a297a0cec19d033626f41a292cd14bd245e48b89bd067a27e248bc337066a26da48ac94d066e2562474c8f1066e23a20cec19d0336293a489c6f725a6057c4e1488f8502244c447801d197e1a240ae90131ed2154c2fe8f2a92270a0431248f988461064475c67b05d20bb433c89e89197104400e80ae911f0f2c7f983ad047a26f2442c5530bf9220e1e9922b257521e6330858090ef164449d42e785b60b9a438c81320b2219e138922e907f3a7c0a08ee29057027426e93ce887b10f402b817f017220a68928aa68fff156c8f9474d886e48221a7c14b069d1cde27092948907241424146959f961a1e1348f288c9b111426390b68c9324d44ab43a1887e412218bc3170741191634d86590e6e1bca168c51b111209ec96482d12465189e188829f112d14ee38e868f23c90a661b6875106120a6497e438394060e0a1dcc65b0b010dfe4f8872b13d90d3e0a4814d1d950cb632387290d050a461ca829085ef1d341f4429d8c4e03e691282be81e3197c68d80f1177a19740718d3e81e312d46a480f918ba03c40cf8d2a81e3197469f865f1a3603e462e86591ab61a1425a8d49094635040728c1905fa209c3ec851d0a76196c6a8832d1a1a03c415d834f1fd903e634286870cb6354432f8d1b0cba34fc32c8d5b06fe03e46958397079a03c417b829c81e303c467040f98cba34fc1bf80f90cb2356c32f8d1b0cb6354417a83910382324c9398b8e86ff128c6a0845b0cb2356c25a8d4909e619143ee882108e90d3e1b0882919c10cb61ca831507d218bc32d832d19260a4614883cc865b35442d391f11aa90bce67086491ab20cb468d82f310ee) (ReplayFast.packedGroup 6 0x1974488c0e31259238e1f384b5127d0f9e490807b124a0674018801d004a00bc395872f0e4a250c49989470e761a6c471891107ce066c46f84b30b5e24a2490c07b124a067421083d707aa00bc4c28a75127e1cbc3928933128e19e439d869b16d204ac48886db12f63cdc3328921123a0cd47a981751e2d29d603d8925130a02ac0ce83d707aa19dc53a89330e4e251c542cb690db6191253ac07b124a261433b83d707aa141425a892d11be2da436d836901c624724c2c19d0842104428989430a2a1cac253893e9197104400e80af1d9e0934454429f872a09d203dc0ab006a2a144c28a75119600c400e807b053e26640f193a5155727544e5c9810b62272a03dc0ab006a2614465807b11512a9e29988f6950b0fa432d8865130a232c0558031003a079c5428aa3a74a00d2542c985115129d62088985003a02bc0558a75115116761eb83d30b390d161a288ce94eb2ec41268f5a93ff26bc53f85b315a12616151898493330f5c018801d079e160416181de930b02ac312495980f600d2483c3d31f2e3e641fd8e5c8b430f5c1e986090b41046608c8f528f934e8c0de81bf14191c663828aed0e4e2b02382c72d0e422b1234ac72d0e5e2b920f2c1e515ca1cbc560468795d21c8457243eb8d2a0f1e138826b1e110a661d883b71f7907fe3948a4e83cb1cac3968abc81e3269c1ca8399130a26cc1f585f70d0d02ae0ff83d707a602ac07881e50bd20b141e382990b6216bc33dca77123e264a162c3d7006200741e98ad9159a27542cc891f0c1226ac0f189ed037e0a0c7c1429983ca17a45b480ab03fe108c20883d700620074015841907a60f1c2d882990cf21a6c7a88705155e079c162859d8c0a1662162c411003a269c4e7821f150a022c05742998bd22da40ce87190e4a0b142ce89a705320fac3114299862200c400e829903ce0a522cec3d707a619ec2ce87050f530b643e4471987ae0f4c570891f13650b161eb83d3058a295a1e3c5e916d206741eb83d3159219ec2cc859d0c0a1c1416c82e515aa0f1c3928a528d1716cc2da8acc83cb0f4c1eb81ff015603c40f2868b0b3218142ce819d0f522b9457487210e32296a3d4c3d307ae07fc05580f103ca1a2c2cc86090b3a18140ce85b50e32256426082831f861ea42a183d31f82116447cc8131006145c78447a99a621d24576872d14c51c6617289fe8d17067456c871915ba16d438e872914ee2b8455c8399096612944818a91079a038c1848a1083cb03c405581ff033a079456c871915ba269c38e8311112e2b820f2c3d707a607942cc429187ae0f4c564891f134507961eb83d3123e18144d589af0e3a26ca078c1ff033a0f5c1e982910b32247c2ce91f10c0a266416c82e50d160c6c07883cd14be263c5298a630b661c7c52284b1149d03c6432801d006207940ce87a901e22b444f882871f06070450c40f1833a1cb43908ac515aa12c42d980f08f5326bc39089b28523219433b8b69015600c400e8a11052217a436686590e0a078c4e789a705ee06f447c8a56852302ac56e842308220a4452b88250be10a464328a11033a1cb455c84b5094e240c0718a9081570674018801d16d20a4448380ab0ed2079c36686650f52280c53a85a30e4a2b5453cc6790d3625ea53ac291120e1da43668aa29407296c2d18a528f530a4448387690d9a280c0558031003a079c2c681ff06da29e43d48a74954702a454388d287230bd41c84a799b4a0d541f54a0393aa168c4e540ab83fe241c10f8291140602a404580aa93ef189c18881310c2502a64fb80a914e527de2d289f6940707fc48382910632087417282950b061974316908910ca16340ce84110c460fac38b8ab3140629e455189eb096a246c55a4aa38b4a27f407188f5096a246c5374a7994ce16945464a038b061974432821f0116023444c88b301c623024f5ca0d129b253454649078522241c2d385ab0b5a2b3453988650956283454684b7129b038c47f4907934616942d18993135612ac4328989132e12dc50148f986923e3a148c29113d60d1414889eb03fe0f5c1e9862311f2161c3348667129a16ac4f38a15152a100c04480e3120d25362c683d3135626244cb85a9129a100c0448a0381c623924f3c5ab0b5a29ea47cc57f0b1a0a444f5899d0bd206741eb83d511f20fac84e89e712e625642d582271471279e8d481ff0612225a4dac4f3126526567e08975847e3b3247cc291235227ac2f481ff033a18344ba830925fa0d7c47c497592e616ac572897515d123e60158025005e23e41ac42918bd216340ce84230832156c4f389b50afe076453c8a03132a0a4430949958b1a2a1c4f483d707aa42743138375132a24d2501c9b50afe279c2ad85e90b1a0f5c1ea8a0307d6427445488af044e22da501c19d0c1a280a53cc9b513ce156c2f4858d03fe0674211841907a63f0453c86130522280e46e88d90e3a234a148c19d07a62a1c501922b0b52085c5728ae90e420a4452d4a7983b215fc2f483d707aa0f4c84e8a79150e27a411e8fe70c4e0dd24f4c9e913812a1e1e9808b080529e61e990871d9a08fc45449b593ce156c2f481ff033a0f4c10f8a791f2e3f04543860d047626d41348f1e950f0f4c7cb82010b1a108c208801d0832184c131829520fe0c4476680af0116280c1db85a914b526562d483f9132a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1604330845d037e0f9c39588e287730ee42ec81be896b0f5c6a543b987721a540df43b9815606740e083e7092611742838035037e0764471872b0aee2b3214dc3d70771070638481bf83820c3c0e0845d09260f9c055819d0822007425a872b0e4a141c576803513ae0a6c1bf82851546188465f80af02be1a9c1508a3d135e06fc7ac4507833a14241b88524896b070422e849307ce02ac0ce8507096a1424292c66510c6126a283c1631546275225ac19d015600d457286bd1f1e091c4ea41c1815614940e084b5006a141c57285778bb62752283c1c10a4a15cc25a83e70926067422e81e50a0e19b403d83d707aa1cac3928a1915da427451e833506ea3e3c0e189d6896b067422e81c107ce124c284849b0cf214941eb83d516d21b6c25a872f142a15dc0e189d48aef0ec47c744b5957a12d42d8899e896b0f5c1e9891f0b462ae224dc49b158a1c9455e449b8e5e1c9c57441c188ba124c1f380ab033a126c2848659038212d43228583133e1c9c4d944b58cee124c1eb83d50c661b6a0e0c49b07ce124c28485250ae61174055819d03821f246f141c18cb219dc1eb83d50db625ec32286a1122a07047c78335145e1c9c520449b8a4a15cc24d84b513fe12d453f83d707a6247c44844b58926108420884ab0962143224dc52508ba124c0ce84210822126c25a87050a1a169c2d9859d095629da25ac0ab006a14942ed84b1138216cc292449b8a4a193c22e819d0e5a124c27583e7015600d42ed86b1096a26244cf82a90a0e126c4cb899b0cea116c23a881f104615943b58577072112d605580350842104400e802507a6160c32e850d096212d431282a11196270404892288a4b117424983e70156067429285890caa2b44506872d156a141c25a894c8b130f3c568872b159914961eb85090a4a4cdc55a872f159914961eb83d50cee195455a8727150a2b5222ec0ab08ba0f3c03d83d707a6294c2c48a5f0a4a263c48f90891406295a292c07b14a6162452f80ab006a2da422e849307ce0f5c1ea865b0a4a1b6c3e48de48cb701ec383845d00f6162452f83e709261424527865b13f207047c780ab0cb21bcc35089171441196e03d80ab033a199470c86f314b61a6c3918a628b1302ac01a807b0b1114961b8858914bd117603d845d14a602ac2928a5f006a16262ed89bc8a4b117424983e700f61424527807b14a600c400e852514b61b349ac452580f606743918a630b3a168c52b445d892602ac1eb858910f201ec0dd80ab033a297c01a86b90d7a13ac210841107ae160484586690cb6292428689f914b6150c38e90ab14c61f742ce88210ab2295c23a8fed1fd216a422e845b0a4916261f3849302c201ec05583d70b121f5c16185808faf297c0ce8031003a0dd40ef855b14b61c748228a628b130f5c925449387ce01ec0558031003a16243eb8a5f0dee0dc448e807b0fae297c05586f7137a0dc44fc8411003a124c5518a53015e05740e189068faf01ec055819d0fae0f3c52980850d7600d23ebc709033a02ac357807b14b61c74531859d14ae16ac4b988df0c491c2605583d7077221942ecc031003a079a2c4c589033a02ac2ec87d70caa00d435d8f9b0af61c223ebc19d0e5602ac4ea80350d76091c7cd45d9833a02ac35f8031003a17644cc81e28bb300c400e85d90ab61f5a2ecc19d0e561abc05589d50d0e00d43f085db06fe2b34142893d212d16261f380ab006200742c486f706e21764488891d94d2079a488c0ab12222a8c4a788a8922302ac208801d24c202ba483cf9f1f363ce412089071f0517662c483e701561bdc01883710bb2067400e81df09262aac551815d123a00c400e81df1312268c0e189111f3d2476208801d015e0a243e48f831f363ce4483c0c11cba3e6448391b71e0516262ec83e70b12238e0ce8ae50e4a2bb4055807b006a275c34a87e106fe0a1446f89590496089c7de8a3d02ba411246fc3d3042a24ea34ac0ab07ae00c400e81e31a96077a2c4c19d15ca1c9457680ab00f600d434a8ac1082200744eb829b06fe0a1455180af0ac214cc4bc8621054203044d781bf120e066c49a84b3121906fe1eb81bd037e286456886690b1118861238f82853702ac208801d0c1a2a8c057829b0c4122462d28adc8cab0f5c32a45d9806200742ec89bb0faf21940f345d981560f5c18785d90cab196c2c445d98bb22b444eb83e70156067450c834903863e7c4888f8e8bb30f9c055819d07aa1bdc32c86f10d420dc446f88e3112217645068ab5096a23fc23d80e3151917661b88031003a196447181e707a6195450489b7096a00d48448aa30bb223b44c4815d0f923ce47cb8f9b1f32066c21a91b28cab0dc4018801d0cb2238c0f3833305ea195401a8911137242244c087c91f360afc2e287d70bc21fac4298ff5106e4842488c3d31546070c0ae8f971e723e6c2668ae3106241646bf8f0291c70f5c2c048918cb202ac378869b07ce1bdc1b88a1d13b600c433f819d003a1cc44488035211229848f989b3274a06f40ae8f3924223e6a46fc91b03390f9e03d80ab033a249449083e7127e237c39687271286251c32c869b0de1237e1f3893f11be219448e48df92660f9c49f892107aa238c46f89291286196423d891092530ae41f3893f124201ec49280ab033a0f5c1ea86af0e421afc4a38377213a) (ReplayFast.packedGroup 6 0x6e077874f003503be08b88bb00620074012802f0ee603bc00d82e10e5e064a077c15b00360bf428588c107ae0f540ce86df0da60c1445982f501f60cd445b82b3061a427432188a111ba19f433b88c301de234a07dc01b02b61b4c36f86e701f50bf60ad801b0842104444e850f0cc60bf40ce86e70da60c14459834b01f72da407d43058036056c36986df0dce0f5c1ea82b10c860b748e5415b803a1044057801b02b60c1432c82fd0e960672182c031005e00740128773022e22ec469872f033a129c249430385a249ec341864b1401056e182815b05fb0b84463415b833a056c00d874b11a5056e182815b05fa06720adc67f02b50bf600d82fd022e141c1688d4d118e22ec38d801b0602067c46088b324922284437830d0fb222dc19a90ab037605bc3728302860b006c32c830511a6231c0ce81170e5e22ea182c2fd00361b840b7415b822e006c1f3815a85fb045c018801d004a00bc45d889d034a1dca170c1171176006c39383e711b903ee018802f003a00943b9801b08420f5c1ea841914f2190c46e8a1f01f63fb2168c66307aa142c23d41938cb2234a08bc07b0ea2006a07dc51d0a29039617682e10da1006e07d88a501f6220c00e8025011e024c25984b700f6006c3ad859d0689006e07d801d004a220c04780930942044408984b70966236403d871b09361d1c00d8193095a117421084190a6e0c14341886d10de1fac422811701ca28141688a1c822f108420c853715422b141c58969072e4e341e2811706663fd429d8a2f024a24ca072c0e506820bf4515892f07260d8453642fd84f60bf4168897d1482251c092938c895b03ec00e80251106023c04984ad1181162656685ab159116163ab829b14a514964d585a31345147628c851b0206230a22ec45d11a5145628f88a088bb03ec22e438187021b3a282c9bd069a26da196c3d7194503ee07d88d8862f0b6c93a410387aa0f4c081848e860f0c1c34141938ca6191c50a40fb81f6149419685070a0a0cb445d838701f6149444c807b0e36126c21184110eaa129446988c1032621b407188891166478c8b585f30be2187a07dc50507ae0f4c48f8b690dfa108c00e802508320f4c46788bf1106024428a80fb062e184c45785f7066f3ffc1fc900881f7233c37e83d5004a10641e988a1066e03ec46183db0a463fea28ac6770a290cb603d83d707a6247c3ab832d0a391606054829114ee16bc56c432d80f61d643ab83110a0a1a3c38d83d707a6247c5b4849b00620074012802f0a4a233c469877311320c1c196886d111202b42bb88a1115e0e5c36588c30a36418c0d188b7078a0d8444e45778bee47b2282c07b0a0a01ec1eb83d3123e237439f87450a0e1474292c3d30a49141e018801d004a00bc2834525811a100a28ec8cf117e14562d488d28a0f22ec3b981a7113114163a388dc86070c0c454449b893601ec253c411003a186c44188a9015e0854551449b8936234c22ec883003a009422e449b80f6124e33f83d707a618642cc834488bb288c04943b98a3a2ac21d1c3d71261029e02080a684c309844c340dd87320372168c71f05a10e7e11e8a8080b319e402c437f886217c21bbc05f0b090dce1a88cf0815b1c7c056435388961652149c559270109f6149827c85ef196417b40638896018a19cc41325a1096e26c9160814f096c0534297807a262a0ffc4151bcd079601c8ace838710e491041c1a79a4b820dfc5a9134d06863e489a31312070c4c0411986be0d6206ec42308420ba41c9829681570f5c1e9867a80f7067403d81bf023206840e080ab03ca0374253839e81bb067405580dd037e1c8419c40dd837e04640e0807b13f2037407288f1095e29220f2c71914c6297c38f8a4e8157046433b81bf0266108420883d7003a0f54017865901560ee44bd86db0d4204bc05981491d8e04fc74d40ab823219640e081bf026601ec05586f70de21a841b941a18232219403d81e5034227e452f8119037e04cc055819d07ae0f540ff86bf06ee427432e83a283cb046432c863314f1068608c81bf026602ac2108411034212bc28a81e5037e0ce60e08119034212bc50c80e5153106860d081bf026604640ff80ab03cb079401a41ff8842104428984a70a2907960df8353038204cc03d837d1e9106860df81a1121907064328119805e06fc0998421023204bc3f8845d037d04660df807b015606740f2815b03fe124c350837f248e04640e041ff833a01ec0f2815b037e02ac52d8a630e3a297c350837f248e0e8c4fc415b8936056a0f2c07b033a0f5c1ea909d0a0a0ce40f28a5b03fe297a19cc1bf02661084208801d0cc6143c19c4505837e04cc8228421005e04bc553812a89271a1c395872515d911760998411003a02ca1f3c6790d362da44bd43b98266108491c8b16874703945244119833a0f5c1ea87250232198c23d8505093619e434d8b69120904660df81330822007408c8339816601e208cc1bf02661084208850f074604cc210802f073e1cec0958f37077204644fa80e5144d046619c811887732544072895e87470f5c1ea839f0cf22da436d439f953a039450e437f8cca1a841b386f283832a540728a14837f070422e849307ce02ac0ce83d7077216043168661037e1a1c1d1837f13aa089c51c86a7073e058419841bf815606740e083b907ae)) (q (ReplayFast.packedGroup 6 0x1152077c025060600d4018801d005e03ba015c02b0b1a0094181899c815300941fb83d31ffe3b5c9c59008805700ac05440ef83c602ca06ec25d0a4102ce12580b3048e3e3a059c411003a2a8c059801b197e0574123890681531634012830506061492015c07b08420f5c0548201005e03740778615033a0eec17e82830eb227b455e92f70056161c3338669234a0d8450a81bd1f3500ae03d87470c2a06748d4830913c200ac1e240dd8b5602a2055c07b0dca37cc6fa86d081531634012807b0e36006c1eb83d3005e2da418180ef033a185420189af13560eec4f080890c8e2394183886f108a02a42c386670cd2265c07189888153175c03d871b07aa46a494a868d0d8e0ccc1a8898f01e22a7a017c02500362a1c017402580f602a408180250eae1d54088402587ae0f4c012891f040216040778025015229ec03d80ab015229ec012820107ae0f4c48f858101ba27f417d89c114fe0d5c323810315061a3c00d82a100f61c6c341886f108a49dc36380fb0985040e05483d707a6009448f801b0542080403d871b0e8e1cfc3a28739148a160453d819314fe0c0404383c30c8e270406e821f03ea0d444fe81bb13c60afc142838281530f5c1e98025123e0804081807b00360f5491583f9010e02a43a3873f0e8a1ce42c084c30cce037484e81a501f30dd47f340a98036009415083d302060fe470183d7123e2da403d8423084200c400e841901521d2c3aa83190d0a25ec35680f9022e187c309829503ce01ec342842108220f4c1b4836508522f041a58ff8822f03e403d80a90e961da207cc07b01521d2c211842116d20f4c08183f91c061a144bd86ad0d1a1d5c00d802505423f04915808707ae247c38d829b0746175c30a80dd03760cdc0d28fe701f20c9452f89d715760a144f840a987a6040c1fc8e0307ae009448f820116d201ec2c080a90da20d0206ec66903b20512054c02504020f5c1e9891f0b02040c1fc8e03003648ac04382a116d201ec210841107aa45ac06e9135098612fc7fc85430eb2157423e81a51ff6123c7f3843705b60bac9d49213043a3b346c38f5c804b00940548117024a16d44f38ad8824b06fc4d540a987a601ec08b80a916be1854017411780f61c6c1e9899314f6279c2d88a7714e616842ce8b5f13c62a0c2f98615071e0d0425a8a7f13fa478c3f7888c804b01ec3ab82d10eaa0094088c15b022d009603d875505a21d2c33b810316d2108c2108411003a009420c83d324560fe404a8685022212bc251897b226a14dc3568ff91ff60d2c15c8125073a0622081c3911f860f4c7fb807b07ae040c01a8615201216642c88a77139e066c4d385b505122b643ab8a5683370f4c7fb83d700f6040c01a86150b3240242c88a772456382c5b486d115ba273c20884230be21c6c00d808703362b643ab82d10746295c57081bb03b20d4434780f883370f4c7fb807b020600d430a90090b220f5c2cc801b14ee48ac04389031c162da43688add139e104421185f10e36191c183886f108a066c2c386670cd22a440718a10833701ec3688add0e360f5494a81d90d1a28441ab86c682070e447e183d307ae175c081802f0536247c12089e882070e447e183b90bae187c70583d31fee2da403d801b084610841eb8031003a10640f181e70402247c18585810e961d5c16887550cbe056c309897b245607d4356808707360bc408185a5139e176c56e410380f61d543ab82d102b6175c14888ff0b0a0f6c0cd8aa512da122408143b98bae0f3c7cc857b111d0e461e98ff700f6006c1eb8031003a186430d819d054240242cc803503c616447cc857b15910e2e0b18bc087130fac82f40538b7e014c2ef433787a60cda1c3d1a107c50d8654a84f315c90d2e1a58a99128613d4560434b951226d449643498546006a1a2c08908050d061eb8878861b069c48143058b1216c42d38ad886072a1c00d42fd94b60a244d542f987a6100a13ec0691bd103e600d80f905c2287450888ed0bee066c4ee827d12a10b863298391244a1b1a07cc9f911e2194c17c80f90d8d06961708a5f034a27e2170c2e114320d244eb42e186a21412163cac71fd1067600d82a10c3600ba08cc15d0d110376211842108220f5c1ea866708f6051432192df0abe085c356875b06c203741e2402f896a00c400e819c805700ac012802f023246a2077c66101dd02a61eb83d30d1602a42c08291123e16bc4d542b985722b141dc897c85730ae44b4851b12c50ae628f85231541069615c83570a0906760ef83ce822f2914537811714f61cbc0ce830100620074012802f0eb606940cf81a7058e256c47a8d4d061a27f41818a2511ce216208bca4505a2045c54142d18e7e01ea0c9ca6f032629120adca4514de2a0c393819d022e29ec3ad815b0327069c47a415b94de2a0c018801d004a00bc0ad8a6705a20694163415b86021c9c018801d004a00bc92481a510da0b1c444819f12b60c34512869920c6278c28c8dee822f1c9c0ce874b14fe045c393819d0e9629fc0ad888b108a1a3c8258a67034e12bc47a415ba13202b428c851b12b6040c53540ab840202ac00d871b0eb21d3c3a28a4514fe2a0c18086470d1e0e1c341886d1112426438185770be6278c13e895b0a4629ac24e819b11e9045e1a889c081f7175c845401b803601ea077c3d70711) (ReplayFast.packedGroup 6 0x7e62c881f885f71d8c205929c845f08ac7b0886b102641646bf8f228457107c115814d045e3d9421a83511df6015c47d82fb2356204c401820f1ece113406080430aa60f642288f3907f64742117ce35099a10d48d5881507a208ba20fc22b083e47dc9e58e4e883f08ac8fb8e35059f4f2c724422b84563d0c20f822b84560b3c7b287b91df50b3e115886b102a0f4421a84cd257a08be85a8f26845721ac409905908420b3c218886b10361f4c40a879b086a0f448cc8fbb1c6a0d2c115822f1e52292c30a8f2a884715ec40a896527350b3e1678f43059e107e71a8f08859f0b3c20f80d99eca036479c441f87a210d4266841f13523e7a20fc86b102a1e6c7dd83d1086a466440d87d3040a08ec20f42cf90d6204c82c82cf084321fc77d42cf859e38d478142cf90d620543cd83d1086a46642de8141191e133421885d710361d943e98a61040a154c71a92ef255613f423884730d5e17c46e085730b6e163c167441f845e0a2a20cc04122b910462e68361089a17c414883710dd6137c5cf81e687f7105402d413f827e03440d8831f0ec21e7455f43e788062cba0dfc057037d0f8e72991f71ef90f7e43f81b11d2d0f6e79581031e490f5e3e9854d1036116208fc175063e04e408f43d59f1e2d9c72343d39c92469c78143c581de3c5a1dfc965048242d454b84f117d50ee61df83b91f1e39741d6820b19024c9c64443bf9f060eee5b38e6287732d9c10292ab1cd10e8e3dc8fc4874305d41048cba873708149554391a57a3f221c5c3cf19150e2695e8fde86c311341b0435789c20a42152c051007204341ab906080bb0a0c684405b842a204c40e90590f5e417c13182a5074e06b408490410046016c02e8a4703be21d41df8612870f418473443838aa610d422b436989c64db21b0c4e10baa0a421abc79512910d460808e4e869b015c6e48e748697154c21a83d11e124a342e38815103646643e98efb261e361c78b42ef8862403a114c2ef05d2062451940f59ce606c407a8fc901824a6c1148f6481eb03d443f43498f361efc08f43458182495a1a0cf431bbe3f1a19ccf251bbe3bea06eccbf01b90cde217838a866b153494042fd85fa3f341d88fbc865b0bbc1748189266101be3bc806e86331ba46d8430f885e1bbc0b18810861b102c571430784ba1b140a985e2860b1aec5a8909e840f03b484f41f38aa6086a041c0c1010503d611d826901ea1e22041c15d0105065634b881320b2417c4018acb03e619cc1fd8435229e205c2cf881514c21ff40bd817d00ae23ec2a983d10076487c88880eb040e065489843038ce619d41ef4301912a09b431e42ff8b96202217ec3ad1b8d0bee9de8f6285f341dc14842e187123ca2168d30f1f1d0b3e530813b099a466427e86910aca21f436382c584764b5a0fcc05703f103f6067875c8037006c07e41058036041215fc01b22250ae600d852c8567006c3c042b180361a72157c01b23b50ab600d8d528537006c83842958036180a0edc01b03b50a4600d842a8067006c01942318b8a41ac97d421da6b6214416741fd8efa1efc20f41f984e2171c1d041f7848642b20eac2ff1ead05162e28243028907362b68612837f2764871412384d2048a077c3f901dd06f6435857b2651067696f83390da624142874123863e133c0c090fd0f121e6c3df819d024503662bd80d8834b205440987bf20b228a20d0c81510261efc82c907500124c620cec00d0461066e355832e83271efc6fc415b88d64a520a2d2f30399049612180fa822f090c0e641118a8a221a081c4d7239103ee13881d5215903c6138921c81df1154076c81512ca11a2040c26b040608ec04040eb855a0abc3ae40e583ee21d2059c8151c6502b63908725176d000e076800301d502ae8da9094815305242a691c481133e540e1407b803607e40fe80328063006c78a86a30e2d00be2bd880f10d500ae21a838710d5009667a8cf30b4e31aa00ec34d05c1006e00d802b0e9601ea00dc02b0cee009403d8423084210441eb83d300360ac432f897b09621cfc35684ab0a1a007401a86150b321da41d1802f06ca4414193834b01521bd443b8ff8805f0da4015401d8056009418185d7053600ac018801d03c60c3a00dc02b004a127c012802b0962006c03d82f9011212ac21184210e7e104428684190a6e0c0c8d483a313d617c40d08035010a02cc7cc8f9d0a8a271a015c02b005e01ec1eb83d301dd00ae056802b004a006c1e98a5701562ae42018089061902ae0158ad9015a295c18080ab15ba191c01785d700f61c6c3a28ae10d061a3c43788450d8e0d444e740ab815a00bc01580ab01ca295c07882b10566284419a8a3481e300ac07280f1157200bc03d86dd084210643688a790cfa287c5708aa90a363842078c74f00f50396017807b01ca0cb2056c07b0ea201ec3a3802500360f4c1a2802f00f60f5c1e980ad01df18542cc40ad815a00bc2eb802b00f61c6c56c8add15c2240c50886470d1e0c1c43788450d8e0d5c4e740ad87a600bc1a485d7005601ec38d83d7061218543ac859915b22b7457089031572191c347830710da21bc4448845015a1b1c4b8833325b500be077802507a600ac181807b07ae166430c80f101f600bc4e582c481f7090401a40f1804a0fdc1e980f081df00ac07789ce81e33f047e1843511f2))) (q (q (ReplayFast.packedGroup 6 0x20544b28a97275e189202dc02100a2057c02d802f07a502be92e878e805f0084028815f005e016e021866e805f0084028815f09ba13e40b8812b0032032c8b64021805e00841fc805b015e034c06082ef23a1034e0108f230042015c06992bd0ac63f82069c3f9045e034c218805700420afc95e88fb1fb9034e1fc805b00420e2204cc87f04d208f4961405b80423c8c1ec802f013221ac4098803044a41649b88021008e02bc8c480c1026647448069011081e104c20a83e10a86016a057c021020239ba04cc0211e460e8c010c021013247dc1fc803500420264017822b010610d41e284352356204c40185530182011c0578415081e462409983d9044a016c0778ff081330fe41158099005e10d48d5881320b2034c78484352356204c82c80d3086a46ac40e87af10361f4c40a8a610aa6011c1e88f271b8236f42188119029a0d2c78b8f29075a08f415f81ad051a3c94085810f1342434c31582650ca21adc23885c881a710d49b88057072202ec21880eb07d5026601783f9045621ac40a83f901323c2421a89650aa60f446c58f1702ba053412090b5152e0efc5f784ef094a2fb204cc86b1026200c82c83f90bae10d49b891d30a2e098c2c683eb0f723f1c0778d931f7a10546c34021813200841fc822b059e0fe421a855308a6204c401905926e208941a693cb0241008604c802f07f208ac167886b1026200c1fc8225069a416421a80570176098c28b858d017205c440b859f102a2da402383d101de42d41c384c51b0e0574095812d081e10548678021005a034c1918613054219e40ef908d2675026601781250132049401780cb210e0e42092c43507a20f641c183f9102a100c11581252796398c6c5859b02ba0efa092c3f927961ee473140998196421c04c40f581824742017c3f9005d02d6263854513be4a42017c0b5005e3c8a06cc8fd201900be05a8051086a00bc06c85532356205440b859f16ce39248fb8083198a3c9c1838f1681b302d4781402f816a3c0c06c8043086a46ac40d87d300a23c24102802f25563c9c08c8f1681b33c0c028843507b2100c10f85532356206c40b87d30b3e2d9c1dc8e6302ba05341028bd681333c4404c8e4a805f15ec2a9886b10361d943e988150f6225941298205217e05340de904d005e0a3c0e385bb128a1b0435a85c10ce60ecc154847126161a0a05ac0b501b2403c07a812523ee40448a88e6e824b3f14545901081eb02d406c805700a20bbc80782bf11f6403206cc0570ac603d406c834d23ee406a06cc0f500ae23ec02880d9032a048601a8431057e47dc73840f5886a46ac409905900ae158c17084352356204c82c805711f601441c8843101d70afc43f8fc681b3015c47d80511f3e10c415f8f9c816b21ac40a896501b202d413d8f9a816b21ac40a896500a203ac13d80b481d7154c21a845103e63e0a06cce1310d502d621a8e5d010603bc7c74051820202d4028822f01b210bc8e880c11c9d036602880d91e8502d605a805110d620544b2827b1e7102d60758051016a45447b340b580a23d9430b80b481d7014405a80eb1c8647dc77f40eb816a08bc028842f0136015c07591d10182395447d85631ca60acc72b40eb816a03ac8fb8051045e10bc7a08057008632fc7f781251efe026c47d83e3055e16f407a40eb80a202d472a861703f2395a05ac22f01b2014404d8f4d1df2015c7158f4b0566158c7a74051820208bc217827f016a01440b183451c910146117842f016a0364028827f01d647440608e471aee35ec125831f10d6205413987bf06b503ae21780eb10d6205c2cf88150f620f54722824713e502d602880d9045e02d4435881512ca2c7c7c082a4816b03647de805104fe10d41e883410b8a1f9426984d1063e092c09a8dbb1b723c4c8ea8815102625943df8fbf02424c4c88a823702ee05cc0f886c30ace001431480b505761fa21adcbbb0012158a1a0c0d91f7a014413f84350be636ec6dc845504e70c7c12585c5026a205440987bf1f7e048411b817702e607c40028273057602d2152ce5904f71714123904c841f174c4824051845e10bc1a0805101d7010c8944051845e0d6c107813501a213ac21a83d11c96014483082a51bbe00e43b8876f00e61e6c40180eb03ca453c56586570cea116c2c78475103e09ec2b2927d2681083e09a80d11afe45340df878b20b23a144028813041e494c9378e8908fa040c745435b868247dc117809b06b6107c04d91f706b610848a88f288843026c8fb835b1c91107e8fb822f01360acc19c8e4886b704d40688d7f229a06fc3c59059100a204c107926f1cea0acc30a8e86868303647e480d90682010c1178cbf1f7a04e404d80d11e1235fc0df878b1f8e2014159820f1f950d0606c8fc901b208bc04d8e6322a20d041598fca86a3082c98e40d9845e036421a835108aa204c82c8421086a3e0422a881b0fa620543f987bf12ca04d413f8f17008e0eb498e82570402419c18f857323fe283c1ad40d986a2175c06c843508aa20543d8827f1e06094c020857b0e010d4604c835087f71be4843435186a23d94117809b1df6015c54588fb1ec60acc7b34351845e09fc1a88f27045e3e0404d8a3105023c5c79292e505660faa1a8ce49008632fc7818f17040a0d4208fc23d023d0d4611d8041250a0af418f80b50f99) (ReplayFast.packedGroup 6 0x3ae051917101460544415818b065e10ec216805f0b9a03ac1fb8a9308fa185c064834b1f3a0d1479c434b887600fc1a58175026e227c82d80a12106001c3bd84c522bd0d2e01f8f631e861534093c2510f7503ae21d882b069603ac30b8fc71e8636dc093434b88763e7479c817f024f23f409b8126865f028c8b880a300be0cbc1fb8a9308fa054421d882b1d363b4c1a2c54d24250cbe051815110563a6c5188ed286070cbc2008c5682a3028c8b883031d1e3c0c7918f2502a200fc2a9843723890c8e0a481268607028c8b88303201a3b447cd8079007e153421d91c4860710ec225805f0aa61004549847d060605441ee8f9d007e4712181c44b1da623bc40991fa85ff154c18142fb82fe365a115c5570a9a409a0fcc2fd1601045671388851bad028e0098ff70c2e004c0518f1f1f2e045404d8431008608bc65f813f047607e209fc43b1fa21d047a24115827e3b32051c6170026173411580a31f0a3c147c88269075a10ec96292e5022a05fc79d843105363e9a051c01301463c7a08ac0c9167e28ec5a240a38876004c30b822b05f63b3401f80a30efa2054910811485f7026c21881f985f60acc0fc42fb9ff207e415f85530bfa3d720fcc43b1f8207e47fd42a5807e028c3be89c884c709a49188812845f010c08c422b84563e1411e8f908457090c11d8fbc83f3081438a4173854a13a4233903c827f27947e041158c2a4002087c2b1155d026602081b1063e090c09f80d105f5004e30b801280b7153c96540138042173400981150136441c21880470266043c8fc8cbf055e18547f4805b1e8e3dc47bb854f087a3bf202dc013022a441c0878047197e18541e5802105fa3fa42e6809b08620abc8fc813300b63cc40c5817302f2311202dc0210132016c7eb4115868a08aa009c10f03f20d1401080131d7a045408fc11f02be10b406580b0823f057c0c641158042004c2e6842d068a3af404d82af1fae3e1c02b8f4721c61e243c5879b0b3e0eec0218cbf26423fa2009c34500420f6408a8013043e06fc06583828027137421680210456010c0af8119156e3fa411e82ff0082015c1e8811f22fe1e240d8826900263e3406791ba823f015c1e881710df6033c1ef4115885a00842e68115043e06fc08f82af0136031c451411f804204540df821f0316032c589817f0699045621683450042173408a82af01360c8c7574115868a008408a8f711dca010c1a58cbf0f123fa43cd87bf023d04560108345031605fc8bf878d0f5608bc30a82631fd22c7c75780c91dd608141db8b13022a2c6a131c24f1e7a3ecc09c92ec845f0d141178b1f0042098a117c0211fd2008411781231e790d161a2810f00423c841c4900500ae05fc88c878d0f560524976861520150e26790842d0b9a0a6c56b8f5e870f155435984fc870748ac1f3435b876e15540d543578a8e3baa1a6c441004239fc7b88fad00760ff41d0434b80ae008488c8d7f1ee1043e30b810f068b00847e1434181964352191c20506450c0e0bf9298821f008480181f90606043c115432380ae11041674303860607e402b844100423e6410282ce8607008480183030c2a07e4186c0570882008480583b7015d0c0e30a804703f2008480583b70aaa0a040de82691fd24ac408c8f5e859f09a416742ff80423ecc1d7809885c3022c04384ba859f08ec9534265a2d2099215dc4c1051234d46d68d3685530dac1ca90a304e90a96274856f08d600ca13fc6a50cf24a542bf84df08c6119c38b856105ae0c6c97f84b884cb3bdc27486310b0d098e757822f840a015c22092a8815f02bc43d422b80423b3a0e3c6150136071c665844d0ac107e60108f20822b0c4408a41f19c0e3ef20e3ccd319922d1453485ed05622abc04581e0837f06fc73282051cc106fe10582091f0d06f611e8fc2832f082c59e41739e1a08f47f4410f82a2235a085d0e112ad040619286ac80430fe49c580208057120c3214021804238a40854021804200ac76b40ef885a3a62015c10b00ae0fe4010802b11f63b4a015c10b07f2113401584d70ab226b2015c10b00ae158c087810b00ae0fe4010843507a206f447d81731b46369c7778eed10d613e48ef802b214e205440d817102f605f40ba82630b1a164c23e883d02021bf43858ef10aae42d422f847f104e20b426a87e90d2603ba0b9c3f9021610d48d588131006145c2c7830324a620544b280570c7205ec01081bd11f60f440b98ef31b5604842e281bf216905ce0cb83f9021610d48d588131006145c2c6925308fa416482f826300ae18e40b881bd0c32040437e83f90216015c31c84352356204c40181730a2d06fe0ca8dd882e70fe421a91ab103620f440a896514c2154c0108ed502e63b620cbc021032d06f60108617032f3ae495e810a832b1b042bc85dc82ef17441ab41738d761cc439985a3032e0c342ee41258e9a46d4927407b80f61f12090c4cb05fd043e0108ed6821700847474101889a1504212861281df1a0439840eb807e1db2069c1492389016e06881be80a348348e7402f8aa605448e24021804200bc02391f900a100be017802102be01461fc8050805f016c0178021085e0d141e9405b80420fe402884dd09f205c4952812a805f0fe402d802f1e11016e017802100a2057c02d91071e4e016c010805102be441c21784dd10d6)) (q (ReplayFast.packedGroup 6 0x5563c380ba824b3f0c3fc8f208247138c03780a3037e00ec8028fc3200606f40a98549075a06c415e810d035a05540e2406f8246004c01f809b00de0acc0928fa70146397c1ff82451e09049609180a30026185c10f922b080639ac30b861504120b8c6334123807e01bc2e68dff01360acc05181231cba0ffc7ce8a311e71048e051803f00de185c09180cb0591048e0cd803f013617340378dff0146185c09282b30302093c7248e710246393a0cdc0a3024a185c7314125814600fc0378617043e04942e693750ae6058c30a861704120b3c1ff8209007608ec8c38bcf0f6a1ddc40d86c903461162092c3ff007e026c21891030b9a01bc6ff819b0146185c10f82b30c2a082417f823b03e204941e58f6320320a6418f8c7683e33fcc901829903e10bfe7de8f4304860c7c63142c58dd617c20e5c71d0719038e355832a80df028c071806f1cb904961d6854d147d038e03786171f062554781406f8146004c0378e6b00de185405180130c2e0ffc07190251cce3f442ab83b7047628fa071c0d9128101be03780a31cde028c01f82c500de185c21882bf068200548f38e4f1c6a3922037c06f0c2e0ffc092406f807600fc21885cd01360b142268291098a0afc30a80a30c2e0d0400a91e704122bd47958f091df6154403784650282002440a881714c21ec42cf84fb09fa1b2435780e323ea15cc0e542c581460bfc73780a30c2e0bfc30a8e631cee39c4948881b0fa60814162432f821a012c3d242ff8c2a185c05182ff1cce284c1ff8b9285ff185405185610c2a154c30b821f041231ac171c23b059f3f341ff8aef24dd0a9602582ce848b012c47d41f187fe28fa0c0ce471fda3ef472681f10876060411d86d4826f04dc641419787960bf45ea41259e461fe47e2403f824a00fc7cc4173a1d2440a09bcc9d0e42327a092c03f1d9e00fc0518e6d048a00fc1048f210096290c3bf859f021a073a01fc013026e00fc75680a31cbe185c17f403f807e20ac09b81731d2a028c71c83ff0c2e087c0cb8e8d018e228c30a82b31d6e04947594173826e028c72e8137007e20ac0518617043e031c0b982a50566228c1058f8282e70ffc21b8455102641641718f35249e3c0209bc137014638f40518617026e398c4f28e48826f05cc09b803b007e028c00983ff04123a4490f859f102e185c10f80c711460acc30a8edf0e9a3b820b9c3ff02e600fc09b8437105600ec1048e8f1cb63a6a0b9c3ff026e00fc0518617043e031c0cb88a305663b043fc8e92826f04dc1ff803f0c2e028c063821f0412228c159824512fe00ec8cd403f814600fc72e803f1f3600fc0b98eaa8607012c1ff88fa85ff3e144fd8f0485c727ec78142a59f1627ec7834173807e0ffc781843b238500fe0518173007e39ba09bc3ff086e238201fc137007e0a9421d804b07fe0824171913d1976167c40b819924a10a960b98f22824f00fc0934173826e05cc12282a482e705cc0518e48851f14bc2b042638a6a0fd20b9c13707fe00fc6e991be82a303342b08b34826f04dc4648e8e81b3036440b4137814638f2075c7e7149903662cf810d0d91028e05180eb1056036404d93cf0086112c02f840116c22a4c07f9147064103660a880a301d620ac06c8f5f026e3b3a0a8c0d902e605447cc417381b23c820a8c0eb02a20acc30b80c901ee0814451826912de22aa0a8c0d91f32028c075882b01b23c847af8ecf200a00fc449877b236103ae06c80a30b9a03ac04d843123ee420c7e18f991e42400c262820502a23d7c0ba813b0c2a402c4d8879906b505468fb8fc3086208bc15f8fe9200a054c12783ad02fe15240d587ad0fa60a3a075c0d91f32028c22580d91d9e400c790803f237e03ac8b8900481d703ac3bd414f88022a4a075c40111dd036605180eb0136010c8fb80d9029e20ac65f82b31df63c5c7928f031e12093c2a68179040a4a143e892f8829f010c8fb84310136017c7818f231e1208140a791f71e1210c411782bf1e2e3c949558a372521036605180eb0136036441582b303161734218809b21060acc0218cbf105610ec26291f700be05441fb8a9308fa05cc131817505fe3fb47ce83ad049e4b1a17fc175065e211c3c8834a84c73d8c17f832f10161f2a0b9c43b1f8e0d147a1415181360acc0218cbf105605440b9817504c60c0a1a5c269245d0c0e93784590a9a185480c41739ec60f5c17f41518b9a10c404d908309b60acc0218cbf105647dc7e38fbd06063d0a06cc0a301d610c404d804300be0364117814fa2e21734841844b04ca17c4158817281b3028c07585cd0862026c84184c523ee017c0a8814f22e2036217fcf3907363d4a06cc0d907ee2a4c23e82ff1ec6221480640d981b20d2c7b18e3520190d2e40e87af102605fc2a6889303563d4c1d68f4282a3028c075843b0b9a10c404d9083098a47dc02f82bf02a20fdc549847d05fe3fb48068f9d1f8e08149558a37213d0bfe21d832f108621043e9881905fe427c7f5839b1f350bfe9488fc482a303ac21882bf23ee036440e87af02a23e6c7ce8f8f05fe3e0a0a8c0eb23ee028c21882bf01b2204c405881b0fa6173404d9083098a017c2008a9308fa0544197c43b02fe153429340d98ea603620a8cfed07363f1a075c0a322e20cbc07580a302a220ac7818efb1e4a00fc9a1432f9d1e) (ReplayFast.packedGroup 6 0x68c2f680cd090e40f411081e1148e0b0c111864305620c9c1b281fa85b71bac20e41a38896123481e822103450a262188413002a05bc131816700de112c16091eb0bda121c17f860527261502131c61700de005422585eb0c2a0a9c5b480c704c60a2444b83cd05d20e5c24382c50a810a2630a85cd05ba0c441629083140e0dca131c16f00de185c2f582a7002a2da406386150afe059c2e68263063617a4243903d0442099488182b9058a02b47104265914e22e445180a305123f32131c6150b9a0b7416c82d705820b1484180170052229c45c827503be24e44848fcd11a217a44e641678c2e01bc00a816f0ae217340b382650be22da437586d904c607c60f8864284c7112c24684df0a72420c29b801f04c5099600a81670c2a185c03782a716d2099406382db079a0ba41cb82c510d10b6e15f844b0b9a0b7418889c3058a14f4841860d06e50a9e707801484cb01bc0b382bf0c2a185c5b480cd054e0cb42f480150b9a0b1484182650736229c45c82e510d23f344b08938854f00542e682dd05b20b5c06385e9054e0b1626f8736854f420c1cd88a7117209d449c8fcc82cf185c037816f002a104c2f5861502ce061c1e6839710d1061e188918e82cf17ac00a816f08622da40378a2d082617b4153826510d2061c1ce816706f10a9e22582db05ae0b048f593150c0a2c9c828818884cb112c88e84870a72098c29b41c590ca0d3c0f0419796f64d3c5d0406f8c2a1584037415188960fdc1f6819680df185c00a8e0f0c2e01bc00a816f02a2185422585cd16d207142f886d906da050c1d381e0838b17a400a81510c2a01bc2bf83e90c2e0b14063818b054e071488183bd069a1bd413243a7862207d2132c2651e36284c819434d8dea2c1a153c61702a20b140b341c5818e23140e2889a80df18542b0806e8147037c4e680a2827b173400a85f10c2a420c00b80290136031c0f3813d06e2226a037c617002a383c0a88617058a0a9c30a806e858b00540b785710b9a027488181f109ca139c5b490e9252a0b12153c617002a05bc0a88615089617341d385f10dd61b6414782a7220613a4233903d069a0f0c0f08a4706e20fd48838605018e0ece57393630b9e1cbc5dc42a7802e00a415381e3067e47721d3c5e90c2e0054065908702ce1bd45878b070e5a2c021cdc01700521ffc0f741518bda05420d1c41321de291c0d1846c851f21942c181e08337066c2a8854b047e3bb20e2c1c5029220fa0e2c13d0aa2152c4194151802a05bc30b81c50582054444b85cd0c2e00540b781c502a20d7c1b5861510ca0b042f58b690862104c22581f521de04bc06681fb8dea496a0a8c615038a21940b7801505820b0c2f5861716d210c42b8844b02a219e4306860511ee07ec19f880d019a0e6c14783a287370dec1cd8557033607e60fc8b5287472d7415dcb4d044e2db20fdc6790896291c84683f509161214178870f0c85054630a8561002a05bc2e6844b16d2185c0e282c103ea1854432843103f6054209ec13d02923a920fdc4c1048a07ec1cd82bb051234c43948d38838b17ac30b8615002a078419f8e1703890e865d285a31745071630a85610b9a112c5b48617002a17ac0b781e10c2a0dd447b81f505b20d3c19f8431019a07147e6827506f606f20fac33f062e088482381f50c250e6e1cd85470aa23f5a1cdcfdd0a963f520a8cfcd2016284c0a843918a9a4c120cdc23f03350e3688e917d05e105be00a816f0862441c1c682bf02d10e360b78015210e0e3488384310136011c2b8844b0b9a18540b4856102e615fc1bf810f0cc619641adc08706b50d2e306834a871b05bc00a90870713185c065437b9426402a1bbc40107dd056e225805f0446011485d803302b6440a133c55b226d04168a1844b00be088c02280951526074c082826682e7112c02f8223013a42ec0b94373914e03dc45182831155028e2ad88d080df402c03780a282e702740b9409180be100404884a306ed0d3e484903d093e018a0b7c617068218540b741f9968a1cac5aa416f87960d3c0b781f8821f17b408781e086b7022c2614357802e00a40f1434d88ce118c25e434b9a520a14685434581fe00ca1a0c61701910b1e84288a712460b1a056cb83015a2e045bf42ff87ea12641f841eb9a2207ac68942e3995a31fc64d42cf8896123426f83f50c0a1502163cfcd047a3fca158c4e12621098e225860504c50a665c5871d171d09965878b6f160d09163a48d311ad21c8469742238cfa4aca0f8c44b11d505462b080cd02a22de41448b4c838b4d8c5c141bd96f22d741428b4c834712941f7419b9dc60d5c7724197a23a0fdc03191331525049601481de8247121c2a0403f807e32e41b98d19067a3472088c2230ef5028e76c9019202610dc088406f87fe39da01fc3a71a2e32e200ac06f00263fdc01f8015013610c488184db0b9a37fc05181630dde4dd4091833102460b5c1c990af06f9048e1bd8379061242ba051c06f1fd2028c30b81bf043e3e64121861505fa0f2c632401580de028c736806f1f3201bc30b8125007e185c0518341002a048c04d84312206112c1fb8a9308ce213413284e9056247d2091c03f0246028c30b815d0303032c943412380de3e6403786170246028c0df821f02d20b1c30a8196824701bc01f809b0862440c30b81231fd1)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9a07cc1e110ca02b4800403f807e03e20cdcc7500b904a62e681e70ece0732092c5cd21de291c03d829f0c2503960728fbd047e3b22032c561034601948004027868200540158617024a19e401383bd073204a42f5827502e70a5431383728253011417582d90422428c09490b2804f004c00a80170afe23dc01390011f8207e40cd85610f2d049600980170c2e0d0400a857f005640047e080f70226066c2b0806482272d4c5aa871d16ad03de022855b063647cc08990f481cb08f41248eba80df03944fb40238afe0114432855b0636044c04a802303bd00ae30b8017245600ac21682a702e60e2403786050c16100c45e8031067e0492037c3890026005c9158403200201bc1c4861700560a9c2e6817326ea21941e58015002e100c07b4173802a15fc2be80170056100c216922b0c2e06ec00985d7018e22f40b2816f8cf23dbc14a4165818e054443283e90039056e00b922b0c0a18020a8c06f027b408c7708e7b1f9a27ec7964131861607d2092cb870706169c5c440f7a45606ec2eb801d971a2d945c78b770d1e1c8400e40cd877a0a52037c299171900ae00a86171c1e185c00b922b0806031c015402790ca0fa401380f8805715840d18b84804f21941f4803e802f009c8b88016804f2da430b806f004e00ac37186ef079500ae01386170c2a112c00b805f04460054022806f0ae217342f983cb06664dd47c0857f04ce3dbc9e7802901ee032440088d511a2229c1e688970c8e0e4c46d81cb1169009e30a802b084e026c013861700de03240ad402b8b9a0054225857100de20ac00b8617004e10b402f82231ea2420c21684db00be088c26c929506fe0114064805f0446448c0b292ce804f185c225801700be088c00a804500de20ac27585710b9a17cc19993750dde3e0430a857f04ce3dbc9e7818b019222e445388d111aa254c4e686471f9a48dc49c860d11b5005e5b4802700de005c159809b0c2e031c00a844b0566007c11185cd0c2a0244092402780de005c2168319026201bc00b82b3002a2da4066844b003e088c013882b0ae2173401582b106520a4a098c01500de005c159861716d2033404d80c709d617342eb833326ea185409e40cd889601bc00b82b3003e088c01380150ae21ba436b802a802f2da430a801500de005c30b844b0b9a0f2c7c080cd0122049416e8131247504962e6861707964dd42bf85711ede04949e7813106e50246173833f0622411c4fb401796d21854037861702a2024400b415b82b64f3a048c015012215c42bf8f6f279e026c064815b85fa22e20a8c61700de13ac00a85710b9a175c19993750dde3e042bf80cd02a23dbc09e93ce82a3112c16e82e90cee19e41118151015a012471b8e2d11f6373a09ec1bb04ca235445c80a303b222c432982f50539005e00a806f0b9a4dd4048842d0c2e18542b8844b0be207145b48f51002e00a404d80c703c60cfc8ee82c681230ba404841258ae20b541848f6f279e005c092409188961734176923b0c2e09d2037c06f22e20242080d2c1086210448834091802a05bc080861500de15840d18091030e04f4082821511d20f345ae8393057504f62e6801502de0404048813d0c2a068c2b0806f223e041209ed10706de0dfa082c6150b9a0784877886512020d7c1b5837f23ea04bc37a8c24812301bc200801502de040430a81a30ac201bc082815b042a112c02f8091008a4b04111857116c22a4c0b9813c82b7005410a805f0116021c54981bd08ce056c2f69103013644820dec015008a4b04225805f044615c416d815b8b9a0dfc0644105889605bc082810100de017c1bb8015008a112c02f82230b9a10045b084851bd6181436c832523ea1ab2082c015020201bc02292c102d6112c0ad8217020904f609e8609037a3f32048c01500de01140b781010c2a1734432828f03c2079c375809106fe253a0bcc64305861bac33641738dd61b648d7413d8c0a0912080c06f22e200542b8806f0afe011408081730c2a158409e83e902f2085410b81d305ce0f3416f8393073217a4225805f044601142e684011526121494a86ad142e0c820bcc13d02b60e5c1ca8393002a040430a81a30afe15842b8806f008a05cc0bc41a386f6155c2a7902882f3059c62a8c59044e31320b3c1671e4a05d47b1416782fe05e477d415b802a01bc022936f0896017c111840100c629c209ec01502de040430a856100de017c022813d042a07640e981670346056c013809b212203243b9889f033e22e20d1c6d9064a0dd20b3c01516d2084410b844b020904f600a816f020215c4037857f008a05cc00a804526de112c02f82230802018c5498093012a121407f9143252a185c36c870f064a423c1ac8374820b017c11184010719040600a806f02de0414022805f13a217bc209844b044617342008063071a2a4c24292950e1e0402082c06f002a0b5c16c804500be274420b844b04461004082406f802a05bc2b885cd00de185c0b382630c2a07140d185f116d21bac36c81f1030e04f20f8c1f1091a137c81e908304420d5a09ec5cd002a17c436c86eb16d20afc2b8844b05ba463c160864323d6123426f82cf07de420c09e85330fb6248a0d1c01502de098c30a861700de068c0c383cd090e0d1a0d1c01502de185c2188b6904c618540e2816700de15c422585cd0512) (ReplayFast.packedGroup 6 0x5dc17c40238c2e009400e8013002e075c00d80150b9a100c91580c716ee04f42f68023004e1b345c54027917a1cbc3928b8505722e3a012c015004e421c30b91070026005c0eb801b004a1b34015850b0a120d6c065402b802a009c88381330c2e004c00b81d70036009436686af0ac20174015922b08060cfc8ee81a3006100ae009801703ae006c3578015004e421c8838133003a017430b802b0ac20094366808b034600fc03d8077006101ee7f383af1a5a16bc697403f802a009c84380250026005c0eb801b220e00742b080470d9a1bac36c837103ce06dc01f40778696336202ed023204e02d481240278026005c013861703ae006c377802501ca40047f38fc1075e253c5a240278c2e004c00b81d700360094366801d004e017407290011fce3f041d78cd1168a33342d7808b19910176009801703ae006c01286cd00ba0d9c4a78561034640041d9860d074501be7e081c500de2bea02ec56100b901be0a4814080bb005c00a801303ae006c0128617004e011400e81e70ada1b344a781a320020e840cb403f810e022c701864305c2118426140319a8a34a439282f2804f1b349158403067e031c8ee8b8b16ee2e3c3929000804b004c00a801703ae006c00e81e110ca009c02390ef148e026c03d910706e2421c2f686170b9a032c01f85030a123f0414a82910c1e00c4012938900ba08ac811405d875e33443918cd4806300c411e9388807f005400e8013002e075c00d81e1004e441c6a68a47008e02541fb86af01360dc409986170ac2068c087860f005600c40e38c6b050e32ca018cc7500ba320a015cfcf1fa602d47e84027802a0074009801703c2219430b85cd004601140f1856d004e4dd48008561034603247e083b3169a2de43068c74804f03948008fe719fa009c1d78fc0804f333c2d38c64804748ac20180c700562cba00ec013002e075c2f4801b8c2a173400d801d0be1006e00e86170036008c22680170b9a01dc0188a07019201bc1b9401d802a17ac30b84130036008c00e83cb030e0f341cb8347093221a200ec015002e008c226801b003a01142f58617004e004c218842d079603248008187126e0f3444b8393072e04a41b58bc30d3e1bd2013c045089a173433b886507d2009c318862d1bd6007e3138128803b00742e6801f0be1009e3d483e90e860c5431792fd1295007e00b8403004d007600d8023089a173400e86170121007600b84030862005491580130c2e009c06381e110ca056c0a8401b8c2a173400f85f1003a023c049807d011a022c00a8211042e004c00b85cd003e0dfc30b80450046113420b8413085a400405181f9015a19e438886050e1a0bc498d848901ca006c29c8107094a03540bc401b803606140e88331007d028e432849f096200fc29b853927261a9a049c015003a023c10882170026005c2e6801f06fe185c01180c92002024c05686790e22450c81d91208127005400e808f0422185c2e6801f008a008c2268017002619dc432803f03ce4b642b693570126184a047c0170b9a185c011844d002a007c00e804511d6004c1bf816b148e032404780f901271c448a1401f802e007c00e80130bd600c480080df0116028a00fc0150046005c00985eb00ee4004018801f0ab6076447987df007d01de15f80150afe15f422680170026173404d82b305220d8426f82c51b860454712401f8bd6185c00a801d008a00c400f80c9012500c600a8023089a005c00985cd0522380c162401d802e100c00b922b0b9a00c430b802706fe031c5a38023002a005c9158b8d16ee185c22681bb002617342eb8077003a18345ad82851f8101de4328131171618343958b5b050a3f32018c015002e48ac2e6802706fe185c063838300572e1c0f088650b622e2a013c015002e48ac01181bb0026175c2be857f0c2e17ac065908702ca016445e82948047185400b80150026185c0158045004e01dc7c091f91f8203dc00980170c2e009c00a807700563f047c083cb0046150c9c480cd075e08f408240238026005c30b8027002a01dc015804523f217341bf8fc11f02026c216857f0afa441c1e581330062140414a8023098208f47aa91091e31008e2588022806310b4066803081ef408c8138ff3066a3db203bc027085a004c00b86170b9a17c48008077019220947e080f7022618340b940f7802a15fc2be8017002603da089c113002e004c4ba40778b9a004c00b8617004e10b400a85f1200215fc2be802b019201da082ccd30e52334207bce031edd033621685cd0be215fc2be86771ede1434255802280ef03dc05686791ede233414a403183de05bc12240278056185c00b801500261734013809b0862421c883837f0ac2068c8008031104a0f2c1738d870552019406681eb00ee0b8c1418cf919f61c7467b4077811601dc50b81da80cb3f3c09f8f0a8063009c0158015210e068c2e6837f0afe10c42b0809b0c2e005c0098031048a09fc14a403190ca156c18d90a305ae09d47e080650c1600c2032c065033604da032ccfb19961c8467c4027804e17348c0802b0c2e005c00a80130682019447b8605024a15840d183cb13ee0412092c03f10ca15840d18797200101960098017230200540b58927008a06f4092812910ca01920e2c23f02833b740a08e9c837b004c00b8561034640045bc8ba90e42)) (q (ReplayFast.packedGroup 6 0x12c0108ecd07fe23ec22a8ed310264554149404f804e013c88680fa80ab0ffc02a40fb804240447948fff01e205244c640f182e205fc149901681cf156456140e19e4603c4808404f809e3a3a05ac7790d9101568509226804f009c73180270c6e3c22014c15300520152026d059009902ce1fc87c0809b05fc02680e680ff171c13b40518b7e09c412381b10f8e002c861404d828e48ba015c32b0d5200aa014c6bb0169009e0598029009a392421c85c7004e13340ba813b10ce1e243cd9199001e0472013ce4904e2171c2a9814d004e39a40288e71098e05fc4e487e3241a29843df87a7002226840d5833b047101461388439213e0144409804900fd01460108e6b089209c42e38439213e206c42f931f0bf5009e72780511ce610c413885c70aa605746c389771cba06c40708e71098e05fc4e487e314c21efc3d3881313422b4c11c81ab0386194401340e184e2171c2718607025e05c418e8d9110cd014613885c70aa610e49468051110a20544098e691c9e1efc82c80e702ba02ec4338e71001205c4981869e81b33c947ce804b01f5014621c8206809b02cc014804d00a203c421c8efb1e2e03840ad405182de0142026c0d90872427c40990591036217c2e38de10ce236f40268f1681b3049421c80d9213d04960ae812501e205ae79391071e050496092843901e2081c78b412582ba0144464812481f7091c07d41258872427c1238815043a25943df8f2b2626413c1e0937280a303c46de8dc1066605340b540298166014473a8e49110a393c0148e5d002639cc21d85c5048e0c1430c8e768053004c7398e49087600a41038e68805339240ae8d87219e104c0098e730b8a008421d909f102a204c530896520b243240738e71029a00a2073c4c70fc500a628c85c5032a39ac6c08d85090e0da473b86bb15c600a42ee84c90ae615d442588270902307c150934c80a3014409280130c6e3c9a028c051024a039c0b9417987fe179a073c6370b8a154c0108f1f1b7a370427183ff1c66205440b881d14c22594039859f0f5e06549058f2b0d7605e42f085dd0992132c2ba86290ed600e40a6810d238e06b4003903f01cd05e60a68ae282e718dc77d8e33102a29849b281598c323caa092cf2902b20ffc709405180a204940098f2706064052028c1730b8a0ffc719881700a2167c4ae41738c6e3c92092d017024a3ca20b7c0d905a505b68ec877d102a1e0c29f857b24fe427a0b4c5b91e4d05665df8f28809f03c476b404d887204342a9815920f20ffc4098817103a03842cf87af238e01c46fd81ad0016013c026820d075245040c140b3816605a471e416b821a154c16983ff102a205c40e80730b3e1ebc6f691c700e237ec0d68473000e013c026820d070a41940f24169821a00e42a993c71d1d02ce8fe877d102a02cc2068e48816747043be80b282cb03c4747415b90260b4a0a8ce490b2e39ca0a7d1b505a5050e6c7826d10ae1f5456d414182a615240bf8829212904fe0108ffe827b00847fd41378c4a004c3114131a2e23f02072c26d088e171c11f81fd11021e24072412988fa0452083cf091c1a002c083412582fe0ffc3fe411580be053a02ac4450a92131c0f48055106216fc3f1405582fe131c0f48153106220ec82c880b0fc61ebc88c90c9017a14a42e181ab00aa47b41c783aa82270ffc036410f87fa453a083c5c500a1041610d8f168203086c74740f98212153417d40ab8a9a02aa07bc05f0abe0d4c2258223033903ae0ee884f001245da055c0ab25190396000907481c7086c78f40df826a485a00bc205002d03563c480bc819b008476640af840a15ec0e440ad888a131c32680090016171412082690f8d028e21d8232812f082c049caef1c65023e21d808e812315ec7ce408f875a171413480af15b600249a587cc811b2a6c8ce8350811703ac5754087a18241b423d407d84da4cca03dc3ad04ae11a442b87d514f901de23e858d07e501be0a5805a80cb0b240b1805d831a032a02cc82d076a1fa201fc0211f8100c60fb8fbc8057038c2c5809d052100a62658386804f0cec1c0402588920952011c2470461007e2168ab6803b10b418c401b885e0bba00bc24102d90056022809680271854009801703ae006c00a8023003a421c883836f24c90076009801703ae006c00e86ef0046185c1e5401d8046004c00b81d70036005400e844d0c2e009402285e9004e0844014836d003d00a66d283550c6a2abc09440278bd201142f68026804b004c00b8617003a11340eb801b00460bdc00a85cd2456100c0638b8b117a17a45c385b1165e0c448428317067e07d437586d9208e17b4156931b00b100760118617079600ac009801703ae006c00a80230c2e0094022801d00520bdc36c836f06da0d8c0a181e7025200b42b6841b025e01bc585402b929e00a600e80150026005c0eb801b0046185c0f0836d0795009617b81d72456100c0638b8b0bd22e1c2d8838306220c5c19f90472499008e012802308621734226809b05660054023801d220e0afc30b88eb020205a2011c0250026005c0eb801b00460acc0c790008047004c00b81d70036005400e80250c2e008c02285ed004e0afc800818f129e019401480e503a900a600980171c060afc0eb801508221bd44ba8afa804f11342e681e103c619944758029036e) (ReplayFast.packedGroup 6 0x840298fc7009e3e0c06e8fc123f615342bd92d51026386c2058f0910163f2c0bf81290a4d01e600d8b6900463b4c74780af01c63b442a2802125223b3440e805f08021ebc8908079021244aa071c01b015e3a3c0118ed31b3a0084766805f08024484084854d23f605fc40a8813103a1e6c82c87af12d606a474d8133029637dc76388671dae0d4c08a86db092e4ed2057c0231d56049476940278f6202ba00ac0c10029008e00d8027004645c405980211ff2154c06dc02101c502ce00d9171007d009e0138023022e036c00d917113de154c07680b7010604ac77d8f1f099a0f44059412b910a04aa076c01b01820ccc00a83f701b203b43a9412b80423d7208bc0270036008c01080db22e2154c4f78f971e3e15ec44284571eba205404183071fcd036e010801b22e23fe203ecf9b02763faa011c02300fa009c04d842f055e174c06d8163004201a400d811722e2380c071854308ed045e098801a81b7006c8b88021248a3f9c7e0808f1e3d01f601380538036030402180da8047008c01380530036008402ad1711ffd014e00d9171004201547c092451f823c7c0108fe7075a37f4136807d00a6169490d405580362c7c02a410382be144a03ec43904da01f4430885f0faa1e4440d828d1b8a067c22b40558b7e006c8b880211fce3e5c7e0820500aa4b9c98e4027803645c40664023804e006c01180cd01d7030421791d0816f00847f3402381b204fc01080231f2d025e9d48fd08127177c046c43b10ae14fc3c2881b240a02940cc8456811707dc3d981168103081405b40378a9a1f3a013d1710037009c0818027006e006c724843b010208cc71e4081804e392400d803701020d0c7384081804e02047248d83003600dc3dc83f7023a415a040c0271cde154c01380370036086c724407184d203ac8334027803600dc038802700362554747407184b22bac3bf859f04160ffc754808b034e01c2013c01b004200dc14080272456100c105809301023fe47c0808d1fcd024e2eb8f97043e0e2a040c01b004e082c9158092804f006c4aa808100360a040658097008e45b4217812b01363bec1ff8a31004e3c9204bc01b0502032c01b85d7043e082c1e78039166e13dc66240818102025c791412b806e006c140812b08720fac120820b056904ae00d89551e51025e1ff8097003504468089291202d00de01b8e73006e0544088812a82a300dc00d80131c9238f40728e74816f06c411d80b68257004c73a801b04d639746fc823b20f61f2c320801a81030ffc21d890b003500de0408037006a04461fd801a818f3e040af812a806f006c14080371daa256479382690222290a01bc01b002600dc14080c707d609e40b2823f167d00de14083eb1e523b5c0259243006e43b2040c01b01023e7c793804b0e7a05a2040c01b0502004c1f580811e06012c921878b0b3e00e452e40818036020410180131e5210ec152412b9fe20cd47b340fb8f7a07da015c42f02be441426e8977025621248dc839d065600ac316863b0e25039e38580e681130c7c04440b9885e009a044c17506921e248d68009000e2ab411b40618fea046a027c43b086e3c3a013c55909ae243c986806101cd006e0448e630112006c0138fc5009e3c2421d804b11923e0c7c08fbd008e3c240098fc9019602d48b68f42811303ec0138e6f011210bc5b48e49087605440098e73017239c48fd8e0d102a204c00589650b8a09ec94b8e5d1c9e05660af91048173008473580b9023a393a05cc42f002639cc0108e6b01360abc21d8175017209ec72e8f811cd202d40248610817310ec427853f20b2206c05c84550092479a0a8c0fb1c9239d40ac81511ce1056607d80271cde02240108e6b02a72da4062c11d018905460bf854d10e24a320a7c2432259022607d808902070084735408981f6009c7378089002639cc71e8e49049a040c73881478a9a383400087ba8207004c739824d007a1eec2ab8487020639da044ce751c7a051c01e81490112186c73b41479c7a054473a413b84f61edc08b402384e2008a092c42323f5044e2e3935c81f7006c009802701f63c9c807843b07fe00e40868bb500da426c2cf8171202a205c3fb926f203903ee013804f003617cc07d81791b8236f41ff892b1e06011c7c091f91e2e3bec139926f02b103ee0bc8f2281c314c405d40b5827205d418991ac8037006c05a80d980423c7a05ac0211ffe48ac6e6401b809e009c5b480d90036038405a8f29087600e4078810d022502d607d815f023a44140bc8f25021a15341ff80b481f703140b3833908723e4c3c5859f16310366070842f01b23ca407d815f220a05bc78140fb9df603146ef8f2481b310bc21d80d91c3a03c47c9878920b2204c910901f0abe03ec26e815f023a070419b9105202e18bc7f88fa10a9a0b340a58c0281f73d9c062818b202e1534267896721690366025842f01f6057c88280d9023b057c26e8df7085e11242438559141644fc50f916303fd03ee21d80c502ce053c7c940d99c1a0362062c42f0136112424384d704520a4c073829113860e94406818905d615aa05ac0b51e05015612e904c809f03ec010804f004e047400980c500aa3c9a062c037056e3c8c1ff824d208603143be8437102a3c94937848707b5047678f8dd1002600849a38ffc81f7009c7688e8f0876))) (q (q (ReplayFast.packedGroup 6 0x5c7d2408d802e3b6a042c0171f9d01fe00b902280fb005c73e4079802e399203bc0171f31016e00b8fac80ab005c7c34053802e3eca026c0171cc100fe00b8faa8063005c757402f802e3ec2014c0171d9d009e00b8ebc8047005c6d0402183da0a2c00480270f99006e2bd808a802f008c00d801700263ca200dc02908720084011801b1e3e45c495f8f24805300c4011801b1d1e3c8c017803f0042205440d8f1f0f361f4c8b880290036005c011822f1df6059c8654031805e008c00b85d700363a3c0218cbf1e2e4c5c0408efb02be05aa017c023002e006c78491f71d1d00a6011930f1e2d008e017809f003600840148023002e004c7ff805f00f100be00b8023005e441c0188021050200a4009801b1ffe45c480b80c700a900c6014801b002e004c01791f71f9500be014801700263b5a014c0310876014c014804d029200bc01f404d806200a404f80c900a6008400b8013003609e409b855f16ba153459f899522e203947e340298062006c0118045002e00a402d807720f22214409804d00fa01fc8b88f630232021203fc0210036008c0228017025604640d08fe680fb02cc7e340778062008400d8ff91f8a45c4055900c80b7005c0119107026600c402980210036011458f91f900ee016c8b880ab1ec64b947f640778042006c7e091712431016e7f392e51eb9014e00b801307d500fe010801b20f247ec01bcff922e24032018c021002e186c03e805b08762df2017c81510261df482c8a1b0141008e21d8037004600c4017807700fe00fc376803d00a501fe0118031005e00dc02a4077802e004c2a9854d2071015600b80131f9640442a980170026006c8088ed7202e0444442804302fe20747b387af02324a647f84053802e004c0548fb8806300dc011802f006200fc00b80131f42014c80b403f8876005c0098fe502fe0c8c8fd4031807e008c01b80210876005c009801b1dae3ffc7d08043197e03c4018403f804600dc00b80131f9500c67f883ad049e0fac962402f8046008400b801300aa006a011c0370876006c0118031007e45c401e802f00ee02340558fb480ef0e44069403f8062008c01b8021007e02347cb403f804210ec04b4031804600dc00d808f005200c4136803f22e202ac8068553012100fe00d8043004210ec00b8ff9213e04ac40d81190fa64ad405b4023804600dc21d807f0042006c7cb8f8322e2024a011c03700360254011826d0052010c65f803f01563fb407d92b480d31efc0fb403f8036010c65f8021087645c42ac80b7075a093c95a82bd02964b143e681750fe600fc7ae4029803603348b8807680473ae400b8069002600847e080c51f8e05fc2a6801b0802017c21d91fb1c1a204c011800b20b21bfc9178fcd0bea1b8c2af844300523d0a04ac0370042005c03480131d563e5c7c180c5012702ac7ce40918876115c11d81a4806310ec00b801b1f8a3ae4442909f00863d0c40a81190f7e00c2047c0370876005c00d8eab1f363e0c0218885213e3ce440d81190fa60b42046c12721fe09443c1877b0fa64164027408583423fb203bceb901563b4a01bc01b002e47dc010801300ee3b5c7ff8fa122e200dc80b40778876016c03f807680fb006c2a68557200245c480c4077804210ec00b801b1f2e017c8b884011f3a15340bf91fb00461bfc30d8fa280b7006c00b91f700b63b642ab80cd00be10ec8b884011da605fc37f81c30047206c409885f10164e54011405b8c36005a029c54d024d00fe1ae8028802f00d401f801700a6006c8b88f2513064afa029c0d9007f005c051803e809f09b46ea8dc4807f005c04f80530036013c01f805f22e2100403b8fc680a7013c01f801700b601f402989570efa205421d922123f6186480c407d8036017c04f8079a2e2100480b807781f2448202dc597002d013e027803f002e10ec7c191d90efa20549108fcd23b21df440a885502da47ec7e58fc501ce3f1a027c04f00a6005c02d81471f39016e21d91d90efa2054910885523f6406430c901680a7006c8b8803e809f005c04f8aa2807f00847e0803f002e00847fd8147049a005a01fc03f0036085400b80210876165c2e2824d1ffe024c5288ff90ab20f242d986192002155c635403f802e00847d48021011a09ec7cb4029885e137408140238bf201dc29540178046006c014803f002e014c200898300b6013c2a691fb102a0d0c79184c70b8a090494190b5060a27144df8f2b0eaa16bc4e9404f802e006c029805b00863e04027854d0209016e792805b03e6403202dcf251f023fb412b808e80a700847fd854d01b5005e00b89830a9a0d0c6629282809f47ec40e87af10361f4c2a6801b0802017c1d6931d04020254084925e802f3e7404880171e4900fe01480231da615340804029804601e4027803f00fa006c06084a9027a0084014403f809e006c2178f8101ea3f1c7de803f23f6205440e879b0f5e3f1c00d8f0902fe10bc5b4896b02963d0c02d815f1f9a03dc30f404f809e014c03ecfc7020e3f12029c01b00420f3c0578029080201f42a292911026014c662857b11de01342258fa080a7010c060805280fb006c06083cf1e4602140bf807d1642020c0c5402980363c7c6fe8e011ff204ac01480831fcd02be00d80c10042010c7fd8091201a154c029cba101e6448a027c01b0086) (ReplayFast.packedGroup 6 0x2d4271800308de4eac03a81191b0e057400c8077025e06c498140038f7e01cc00180e90066033c0068239063a0cf40c2812e816b111c02593bd015d01d61fb8b69026e07dc03b922b089221340bb8074802f032c8438017043e2caa053d1510099029600080288143004c0008131004e42c444a812922e2023204fc4490245026607d82250109022644a878f10be05ca03ad295148d01c62a7822c803b007487c405f84e24642000c0130002032201ec09722e20282000c001007a01dc02f80e300ae01c202fc03d00ee01d407691710312036a01ec07501da052404f8271007a04dc04480e300be10048b8912101b604240bf91910f121e343be879b0f5647f44b581a901ba02bc2a192ac811309c4085403d84e200f408580e2807b01d40768149007a45c406d91910492436a000c001006901d602c8271088e443c52a4071888e09c483990f680db004c09d90b104da045c8c8905f020a45c4083405980260322019c0730f7e45bc07440258412073a009c013006a00940198039021a012c04c402580b200cc04480290072012c0338101021a01b406e814d041601ac3b8876f0eea1e6c82c88030f56299462080af01b2138c3858369004a11f4071922b24a501b605c80710882038a02cc029011200cc02c8405080e110407180b901ba01b430c80d880db0534086803900962b8c41c88350a7e167c0364059809601c406e93bd015e138c0a6810d01ca039c01c844d0b8a0164071848706d2036448d86bb030e05c40be817b0a821bf4052877100ea29842048ae2814b1aec086803900962ed403585b30b6a05bc9a8406da6a22ed42d9806a80b3012c9de80af09c6053408680e501ce00e428c83fd176a01b43b8876f0eea05c40be817b14c2416440187ab14b202ec08780d904de016203ac14d0ee21dbc3ba8a611012048482c87ab09fe132405d81ad08e609bc1d883b50ebe04dc425815d036603f4303407196d2033404d844d0ab210bc03a819d06c202bc2e98070813343940a489570efe167c9dc4089806600e402580db021a269419787890f1603743be879b0b3e25ac03580af041201dc8218029085e056202cc55522ce06b402c885c806700cc0764075813a1fec2ea820e80e3241497580b4806700cc071803500e2040403a8913005101d6038810101c600d40218075008201da038c0e300e200a401a808901ba055c219803d00ae1104324911720b6036c057817109c60a6c52c85bd01b2093414b4089807a015c2208b69019a00d40a489570c92445c82d877b01b602bc0b88803089a135c2ac87f7092a14e443483e101b2084c23e83e5031a16942d68077079e17945ee8161026d01c601a80e307a2015c038809907ee037422085c5008a02bc04181370d8a092c04482150c32178406c86f7109e214c2aa83b118e2200c41787350b56145a04cc0e307a2015c03880dd0882171402280af010604dc00a86c50113051403b4071818203ac82e929b00ee04dc04c80ae80c7034409a9254808b13340ba90d68083015c220824110fe06640388789040215cc3df81e3035e45d2019c0ed006601148b880db006a01dc12f811508fa15ec200844b079e21cc05781490c9238bc00480dd014e04dc0b08bf08067011407683cf006a00a403b857b008200cc0cb810080671004031809b022a0d4c02f80c1037202240618115089645c402f8043018200cc89180ff0106186409b81a30dee03cc6b3408980864a6c1a24045808a02940768035020245c45cb80da808b0294076804522e200d408080ad01b501160229171006a00a406e810101b617147c08241088a04dc8fc8088814b0474076917100be027c20091210212186406d803501b205240bf824d0a9e029208ec0ed0952030401440b98136047405c4197840a065a0cec09b085e0aba0a2c19b028903ce35e86c501e5066e2bd807683330904954419784a606c49cf87b322e9027604e84dd05210656237879283270c34071418f82ba2fb205ac0b5026d029683480a4831b17143fb80d920fa09842b9936b026d062e1e380bc82d305d40b440e1878e2952000c44704e232a41268005000203820c4c17f0cd505561388154830f449c7c9418582ba04da0c1d055017905e68cc8789235901462238050823b4f3408e4173887e4b720b2c44702c905be9d68730807700ec025820321e105b622385c704e206c46c880bc81130224057416b866605d461f87ed195d05a60bf80a082cf02bc8a680ec82ab05545da416584e241cc70a408982720222010c20504a6008400081ec8043081413682530041056e0c9878882a309c483981f6828f0e7c051413f80ee1e840574017802e06fa09ec017251d04ee00b9034826f005c7f44131802e3ba2095c0171dcd04a600b8e3e824f005c74f4125802e3baa08bc0171d01044600b8fae820f005c8104105802e40c2081c0171fb1040600b8fc281f7005c7ed40f9802e3f5207bc0171dc503d600b902a81e7005c81740f1802e3b92076c0171cd9039e00b8e0481cb005c70440e3802e3fda06ec0172005036e00b900481b3005c80540d3802e3c82066c0171c15032600b9008818f005c74140b7802e40b2059c0171fad02be00b8f5e8157005c7b940a9802e3dd2051c0171e79028600b8f70812f005c7284095802e3daa049c0171e8d024600b8e78811f)) (q (ReplayFast.packedGroup 6 0x2a006c19b0009002e09b808b00b100260718003014a004c0a9400380060372003c00301ba0034052800500b204041368007212a002c06c878f015e1f4c26e8adb00110036052800d00b203b402180eb018232fc8b6813f026d003602580a5085e00144d287890f3601644b580af02be44140b280768017034406f4009866e04da003d09504da0022002c0050002004c00381310256002c013800d02b60282006c00101e2004c098800b004e056c84a400b8002003409381750016023402b83d1002604c4138922d0f12034420c400d8016000c00080f7085a008c0da8013001a1bbc956816101de156412d8479089e43e404e400d8002002c0468057002604c42238151026d002e001800101ee008c0da81bb001604dc006800f01e205fc009814f0261003e6fb842d003a282a006c1bb001604dc00080130262049c0069171001d0036000800d0c360492006c00101e2004c098844700e1002e001800101ee10b4377861b024a002c00681268017004c000813104e2002a006c013000204c4223800301ee01c4078917115660654094400b8002008c0da800301ee186c09280130262111c6fb92ad01de4e3c2ac8479092203c487c817f00124dd47c98587025215a49a94007800a000c01a8007001647dc03e804b001a00543c5400d8006001c00591f700fa004c54780b68017000c0038013016e03e4005807d001a001c00180f90026056c05b400b8026000c00380b7021a00ea003c00b023e002c03281370026001c05480810125001e09c80068017004c06491f70022002c076878b00960056086859f004900468fb816302be04dc007c019088e09c40fb8a550f86025c48c879f00c5002e223800b026e00ac1388011029d002e21880b112ee06ec22386ef00160a8c18e837d001e09c40b68011a2ca29548c88175002d003e37780ef268a1bec23c855903220b2a005c6ef05460de2002c00500160004095800301ea3e0409b80130276111c023827123f202ac18f81750306018a005c0a50006002c06e400d80be21fc01b400ba20e04cc0238f8123f204dc00580af00260324223817522961e243cd87bf063e09c42e380608017002c02391f9015e011c7c080eb026e47e48838133000f03440ba801304f20c7c08d879f0f1a003407d83ad04d2001a006c4470315002e7c08137008e47e48838133012e03440ba8013018e111c04b891904e23632004c78d10821e3c42f84470dfe153c0bf93951321001e11e816a800b00140018001002600c4017827d022200fc062808f000e47dc053400784fa004c0008031000600fc062808f00ae15641878137005e015483a87890f7e001c0af8146800f1564187813700aa0eb40a584d7003e0f2c02e8b00800b0444001803f00b6004c0178001006205fc0028055212a1e243c6879b0f5625ac051815f09ba004400f813700de014a002c05b002600bc000803123ee013430d89a500a61e3c42f811280070004014800900b200140038002800b00140574009800a05a402c844704e2171c05790cb0f3e1e3405f800b008900160028021001e47dc01a800f018200340028059001212a400a83f70059002602c80db00ee131c0bf8050800b0164001800922e200141fb8059005b201c071400989c6003409b8059000611a44b2800880430084076400d801a003c140803d00430cbc06d400d801e0a0402c8447000a0fdc01e804b02a9001e003800b088e0034003c4cd0b7e111c0bc82ab000e1e8c9bc400f820200842eb8059001e04dc0a0800301b50086016800f026e00842348102805b003c09b802102060164223884f20b200b40708078805b04dc429883703d202cc427880300b216fc2239171010a0f440228093000a004c1fb809880430084427905900f601b2010c0591b1e05040018104803708f410c401980d21e22007c013001e187c008c15d045e0602007c00f0006016408081691b8a1e243cd800f000605a409e89b1015d003e080800f00420162007c059020209b4009800f04f2090459f400f8196003c080814d002609e4056804300ce01641368077048201045f3815d002d003e02c85bf020209b422380330016003600790c6800b000c052801304e200143c487cd029a00348b89165002204dc0ae808304f2021431f8241009e4ecc03f40118666050c04280150036023a006c00509c600263c48271088e29540244005800625940028469026d0016052800304e21efc97d80730b7e111c2718011048201dc0ae814d008e001411c831d025e04b401680cf02e202f43c5859f007a012c01c8018800b011c0a68005001200340d780bb0f16167c00c803d81da020c0804019821a45240f24011814a05740a6800304e21efc97d85bf088e138c00984eb22e608d40048011035e0c7485a812f025a006406b8171017e1e343d58077010e2f9c0c7827909da020c6fd80ec8007000c01a4017807a0252001c00300b2005c8b881010112038a00bc01700b209c4223801304f202940658079210e22b40268df91afa1efc2628048802f0164138801304f2019c00b80a48007004c06480a523ee000c07640498b8e09c4223878910b602ec8b280bd009202440b88449090e0fd42ff809e806705d48cc80d4800709c4223804b01761e2c2cf87890f7e02942e380cd23ee10c404d814d238e043401c806b0402) (q (ReplayFast.packedGroup 2 0xc00080290016016400384d7085e0024002813702c63e045e0807704a6144407691710325002e0058059000e002400280ed22e20c04071400b8012006c02c40098012001e00380da8013040400480050026175c30e400980120f6400180a50016011c07591f92456059a005c077001a000c26b80a5066e) (ReplayFast.packedGroup 0 0x1a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31423 : (runProg 6 (evenMask 217) (s31423,get4 s31423 0) p31423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h38 h52 h56 h71 h74 h80 h85 h86 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7740 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z989,Z4436,Z989,Z989⟩,⟨(R u108 Z1853 108),Z5114,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2833 120),(R (R Z6535 u34 34) u98 98),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,⟨Z1201,Z4586,Z1201,Z1201⟩,⟨(R Z2195 u44 44),Z5363,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u52 Z3070 52),(R Z6860 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4102,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),(R Z4757 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2359,(R Z5498 u86 86),Z2359,Z2359⟩,⟨Z3232,(R Z7083 u71 71),Z3232,Z3232⟩⟩,⟨⟨Z739,(R Z4256 u86 86),Z739,Z739⟩,⟨(R u27 Z1554 27),(R Z4857 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z5989 u34 34) u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3376,Z7396,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7773 u104 104),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),Z4472,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1898 101),Z5171,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z6568 u34 34) u98 98),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3984 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u120 Z1246 120),Z4624,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u108 Z2258 108),Z5403,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3138 121),Z6926,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4144,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1470,(R Z4778 u8 8),Z1470,Z1470⟩,⟨Z2398,Z5666,Z2398,Z2398⟩,⟨Z3268,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z789 16),Z4290,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1596 91),(R Z4883 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R Z6072 u104 104),Z2646,Z2646⟩,⟨Z3447,(R (R Z7529 u34 34) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3754,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1099 21),Z4512,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),(R Z5209 u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2943 121),Z6725,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z391,(R Z4016 u8 8),Z391,Z391⟩,⟨Z1344,Z4668,Z1344,Z1344⟩,⟨(R u108 Z2274 108),(R Z5445 u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3175,Z6977,Z3175,Z3175⟩⟩,⟨⟨(R u10 Z678 10),Z4182,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,(R (R Z4800 u8 8) u86 86),Z1507,Z1507⟩,⟨Z2434,Z5767,Z2434,Z2434⟩,⟨Z3296,Z7317,Z3296,Z3296⟩⟩,⟨⟨Z898,(R Z4332 u86 86),Z898,Z898⟩,⟨Z1647,Z5061,Z1647,Z1647⟩,⟨(R u37 Z2706 37),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3521,(R (R Z7643 u34 34) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,Z4550,Z1115,Z1115⟩,⟨(R u121 Z2093 121),Z5310,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),(R Z6798 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z474 10),Z4054,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u91 Z1384 91),Z4708,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R Z5472 u86 86),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3197,Z7008,Z3197,Z3197⟩⟩,⟨⟨Z707,Z4222,Z707,Z707⟩,⟨Z1529,(R Z4823 u8 8),Z1529,Z1529⟩,⟨(R (R Z2485 u80 80) u104 104),Z5805,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3321,(R (R Z7356 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z931 u86 86),Z4380,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1787,Z5085,Z1787,Z1787⟩,⟨(R (R Z2777 u38 38) u56 56),Z6358,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R (R (R Z7746 u34 34) u98 98) u104 104),(R u1 Z10 1)⟩,⟨(R u52 Z1005 52),Z4444,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1882 37),Z5135,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2839 120),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨Z1212,Z4596,Z1212,Z1212⟩,⟨(R u108 Z2203 108),Z5375,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u108 Z3097 108),Z6881,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨(R u91 Z1421 91),(R Z4762 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,Z5535,Z2371,Z2371⟩,⟨Z3240,(R (R (R Z7108 u34 34) u71 71) u98 98),Z3240,Z3240⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4264,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u27 Z1564 27),(R Z4863 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u98 98),Z6006,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7803 u104 104),(R u65 Z29 65)⟩,⟨(R u21 Z1046 21),Z4482,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1903 101),Z5178,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2929 57),Z6582,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z288,(R (R Z3992 u8 8) u86 86),Z288,Z288⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4632,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),Z5409,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3149 121),Z6948,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z665,Z4152,Z665,Z665⟩,⟨(R Z1494 u85 85),(R (R Z4784 u8 8) u86 86),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,Z5710,Z2406,Z2406⟩,⟨Z3276,(R (R (R Z7135 u34 34) u71 71) u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4302,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1609 16),(R Z4888 u8 8),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2655 52),Z6080,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3470,Z7536,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u21 Z1103 21),Z4520,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1995 101),(R Z5213 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2948 57),(R (R (R Z6738 u34 34) u71 71) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z4026 u8 8),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R Z1356 u74 74),Z4676,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2281 37),(R Z5454 u86 86),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3181,Z6983,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4190,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1511,(R (R Z4804 u8 8) u86 86),Z1511,Z1511⟩,⟨(R u16 Z2439 16),Z5773,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3300,Z7337,Z3300,Z3300⟩⟩,⟨⟨Z906,(R Z4346 u86 86),Z906,Z906⟩,⟨(R Z1655 u80 80),Z5067,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6150 u71 71),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3539,(R (R Z7649 u34 34) u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,⟨(R u21 Z1151 21),Z4558,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2106 121),(R Z5318 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4064 u86 86),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1389 91),Z4728,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,(R Z5479 u86 86),Z2325,Z2325⟩,⟨Z3201,(R Z7014 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4228,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1536,(R Z4836 u8 8),Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z5850,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3337,(R (R Z7361 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z935 u86 86),Z4402,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1800,(R Z5090 u86 86),Z1800,Z1800⟩,⟨(R u120 Z2790 120),(R Z6370 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3579,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R (R Z7757 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z1018,Z4452,Z1018,Z1018⟩,⟨(R u101 Z1890 101),Z5151,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,(R (R Z6552 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨Z189,Z3888,Z189,Z189⟩,⟨Z1232,Z4604,Z1232,Z1232⟩,⟨(R u108 Z2250 108),Z5380,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3110 57),(R Z6892 u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4124,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),(R Z4767 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,Z5570,Z2378,Z2378⟩,⟨Z3257,(R Z7115 u71 71),Z3257,Z3257⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4274,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u27 Z1572 27),(R Z4869 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2600 52),(R Z6030 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3390,Z7513,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3742,(R Z7809 u104 104),(R u65 Z33 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4490,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1941 101),Z5184,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2933 121),Z6656,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z297 u86 86),(R Z3998 u8 8),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4648,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2266 108),(R Z5422 u86 86),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3160,Z6953,Z3160,Z3160⟩⟩,⟨⟨Z670,Z4162,Z670,Z670⟩,⟨(R Z1499 u85 85),(R Z4790 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2416,Z5736,Z2416,Z2416⟩,⟨(R Z3285 u56 56),(R (R Z7147 u71 71) u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4310,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u16 Z1622 16),(R Z4895 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2662 52),Z6090,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3489,(R Z7544 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,Z4530,Z1107,Z1107⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5219 u86 86),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2952 57),(R Z6771 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4038 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1372 27),Z4688,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2294 37),(R Z5461 u86 86),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3186,(R (R Z6995 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z686 16),Z4204,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1515,(R (R Z4808 u8 8) u86 86),Z1515,Z1515⟩,⟨Z2449,Z5778,Z2449,Z2449⟩,⟨(R u120 Z3305 120),Z7342,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z911,(R Z4358 u86 86),Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5074,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),Z6238,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3548,Z7654,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1164 21),Z4566,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u10 Z2124 10),(R Z5325 u86 86),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6843 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z4745 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R Z5487 u86 86),Z2339,Z2339⟩,⟨Z3205,Z7026,Z3205,Z3205⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨Z1545,(R Z4844 u8 8),Z1545,Z1545⟩,⟨Z2537,Z5860,Z2537,Z2537⟩,⟨Z3352,(R Z7372 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u27 Z947 27),Z4416,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1814,(R Z5096 u86 86),Z1814,Z1814⟩,⟨(R Z2804 u86 86),Z6472,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3596,(R (R Z7695 u34 34) u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R (R Z7762 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z1032,Z4464,Z1032,Z1032⟩,⟨(R u101 Z1894 101),Z5156,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2894 120),(R (R Z6560 u34 34) u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z193,(R Z3976 u8 8),Z193,Z193⟩,⟨(R u120 Z1236 120),Z4616,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2254 108),Z5397,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3118 57),Z6921,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,⟨(R u91 Z1429 91),(R Z4772 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z5606,Z2382,Z2382⟩,⟨Z3262,(R Z7119 u71 71),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z781 16),Z4282,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1586 91),(R Z4875 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2641 u116 116),Z6058,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3441,(R (R (R Z7523 u34 34) u98 98) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3747,Z7835,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4504,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R Z5193 u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2937 121),Z6717,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4006 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1307,Z4656,Z1307,Z1307⟩,⟨(R u108 Z2270 108),(R Z5431 u86 86),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3169,(R (R Z6972 u34 34) u98 98),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z674 16),Z4170,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1503,(R Z4796 u8 8),Z1503,Z1503⟩,⟨Z2430,Z5752,Z2430,Z2430⟩,⟨(R u120 Z3292 120),(R (R Z7310 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4324 u86 86),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1628,(R Z4902 u8 8),Z1628,Z1628⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6121 u71 71),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3508,Z7559,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,Z4542,Z1111,Z1111⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5251,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),Z6794,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4044 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1380 91),Z4700,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R Z5466 u86 86),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,(R (R Z7000 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u10 Z690 10),Z4212,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1520,(R Z4814 u8 8),Z1520,Z1520⟩,⟨(R u108 Z2462 108),Z5787,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u120 Z3310 120),Z7348,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z924,(R Z4366 u86 86),Z924,Z924⟩,⟨Z1765,Z5079,Z1765,Z1765⟩,⟨Z2760,Z6270,Z2760,Z2760⟩,⟨Z3564,(R Z7664 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R (R Z1197 u71 71) u85 85),Z4578,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2155 108),Z5353,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6848 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4090,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R Z4752 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,(R Z5492 u86 86),Z2348,Z2348⟩,⟨Z3209,(R Z7056 u71 71),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z728 16),Z4248,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1550 u86 86),(R Z4852 u8 8),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u52 Z2552 52),(R Z5958 u71 71),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z977 91),Z4428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1824 52),(R Z5101 u86 86),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2827 u56 56),Z6514,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3614,(R (R Z7735 u34 34) u98 98),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R (R Z7742 u34 34) u98 98) u104 104),(R u1 Z5 1)⟩,⟨Z1001,Z4438,Z1001,Z1001⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5120,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u120 Z2834 120),(R (R Z6536 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,⟨Z1202,Z4588,Z1202,Z1202⟩,⟨(R u108 Z2197 108),Z5366,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3075 u44 44),(R Z6861 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4104,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),(R Z4758 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2365,(R Z5506 u86 86),Z2365,Z2365⟩,⟨Z3233,(R (R (R Z7085 u34 34) u71 71) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z750,Z4258,Z750,Z750⟩,⟨(R u27 Z1558 27),(R Z4858 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2589 u116 116),(R (R Z5990 u34 34) u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3378,(R (R Z7502 u34 34) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R Z7775 u104 104),(R u65 Z26 65)⟩,⟨(R Z1041 u116 116),Z4474,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1899 101),Z5172,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R (R Z2910 u104 104) u116 116) 120),(R Z6570 u104 104),(R u120 (R (R Z2910 u104 104) u116 116) 120),(R u120 (R (R Z2910 u104 104) u116 116) 120)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z3986 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u120 Z1247 120),Z4626,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u108 Z2259 108),Z5405,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3142 121),Z6927,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4146,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1476,(R Z4781 u8 8),Z1476,Z1476⟩,⟨Z2401,Z5669,Z2401,Z2401⟩,⟨Z3270,(R (R (R Z7131 u34 34) u71 71) u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z790 16),Z4292,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1597 91),(R Z4884 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2649 52),Z6077,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3449,(R (R Z7530 u34 34) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3755,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1100 21),Z4514,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1972 37),(R Z5210 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2945 121),(R Z6732 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z4020 u8 8),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1351,Z4670,Z1351,Z1351⟩,⟨(R u108 Z2275 108),(R Z5451 u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3176,Z6979,Z3176,Z3176⟩⟩,⟨⟨Z679,Z4184,Z679,Z679⟩,⟨Z1508,(R (R Z4801 u8 8) u86 86),Z1508,Z1508⟩,⟨Z2435,Z5768,Z2435,Z2435⟩,⟨Z3297,(R (R Z7333 u34 34) u98 98),Z3297,Z3297⟩⟩,⟨⟨Z901,(R Z4342 u86 86),Z901,Z901⟩,⟨Z1650,Z5063,Z1650,Z1650⟩,⟨(R u37 Z2708 37),(R Z6134 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3522,(R (R (R Z7644 u34 34) u98 98) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨(R u121 Z2096 121),(R Z5315 u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2978 121),(R (R Z6819 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4058,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1385 91),Z4722,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),(R Z5473 u86 86),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,(R Z7010 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z717,Z4224,Z717,Z717⟩,⟨Z1530,(R Z4824 u8 8),Z1530,Z1530⟩,⟨Z2488,Z5814,Z2488,Z2488⟩,⟨Z3325,(R (R Z7357 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z932 u86 86),Z4384,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1788,Z5086,Z1788,Z1788⟩,⟨(R Z2778 u38 38),(R (R Z6362 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3574,Z7679,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R (R (R Z7747 u34 34) u98 98) u104 104),(R u1 Z11 1)⟩,⟨(R u52 Z1008 52),Z4446,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1885 37),Z5137,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2840 120),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z186,Z3882,Z186,Z186⟩,⟨(R (R Z1224 u8 8) u56 56),Z4598,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2205 108),Z5376,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3100 u116 116),Z6882,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z4115,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1422 91),(R Z4763 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,Z5544,Z2374,Z2374⟩,⟨Z3245,(R Z7109 u71 71),Z3245,Z3245⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4266,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u27 Z1565 27),(R Z4865 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6010,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3385,Z7507,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7805 u104 104),(R u65 Z30 65)⟩,⟨(R u21 Z1051 21),Z4484,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1904 101),Z5180,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2930 121),Z6594,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3994 u8 8),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4638,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z5415,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3150 121),(R (R Z6949 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z666,Z4154,Z666,Z666⟩,⟨(R Z1495 u85 85),(R Z4785 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2407,Z5716,Z2407,Z2407⟩,⟨Z3277,(R (R (R Z7136 u34 34) u71 71) u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4304,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1618 16),(R Z4891 u8 8),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2656 52),Z6081,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3472,(R Z7540 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),Z4522,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1996 101),(R Z5214 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2949 57),(R Z6745 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z4028 u8 8),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R Z1357 u74 74),Z4682,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2284 37),(R Z5457 u86 86),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3182,Z6986,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4194 u86 86),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1512,(R (R Z4805 u8 8) u86 86),Z1512,Z1512⟩,⟨Z2443,Z5774,Z2443,Z2443⟩,⟨(R u120 Z3301 120),Z7338,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z907,(R Z4348 u86 86),Z907,Z907⟩,⟨(R Z1656 u80 80),Z5070,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6162 u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3545,(R (R Z7650 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3854,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1152 21),Z4560,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2109 121),(R Z5320 u86 86),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2982 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4070,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1390 91),Z4730,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R Z5480 u86 86),Z2329,Z2329⟩,⟨Z3202,(R Z7015 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z721 u80 80),Z4230,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1538,(R Z4840 u8 8),Z1538,Z1538⟩,⟨(R u121 Z2525 121),Z5851,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3339,(R Z7362 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4410,Z936,Z936⟩,⟨Z1801,(R Z5092 u86 86),Z1801,Z1801⟩,⟨(R u120 Z2791 120),Z6382,(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3589,(R (R Z7691 u34 34) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R Z7758 u34 34) u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z1021,Z4458,Z1021,Z1021⟩,⟨(R u101 Z1891 101),Z5152,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2858,(R (R Z6557 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z190,Z3890,Z190,Z190⟩,⟨Z1233,Z4610,Z1233,Z1233⟩,⟨(R u108 Z2251 108),Z5381,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3111 57),(R Z6896 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4126,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1426 91),(R Z4768 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,Z5571,Z2379,Z2379⟩,⟨Z3258,(R Z7116 u71 71),Z3258,Z3258⟩⟩,⟨⟨(R Z776 u71 71),Z4276,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1580 91),(R Z4871 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2604 52),Z6038,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3412,(R Z7514 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3743,(R Z7811 u104 104),(R u65 Z34 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4494,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5185,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2934 121),Z6670,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4000 u8 8),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4650,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2267 108),(R Z5424 u86 86),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3161,Z6954,Z3161,Z3161⟩⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,⟨Z1500,(R Z4791 u8 8),Z1500,Z1500⟩,⟨Z2418,Z5737,Z2418,Z2418⟩,⟨(R Z3288 u56 56),(R Z7160 u71 71),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4312,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u16 Z1623 16),(R Z4896 u8 8),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2663 52),Z6094,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3491,(R Z7545 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3814,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z4532,Z1108,Z1108⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5221 u86 86),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),Z6774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4040 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z4690,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R Z5462 u86 86),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3187,(R (R Z6996 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z687 16),Z4206,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1516,(R (R Z4810 u8 8) u86 86),Z1516,Z1516⟩,⟨(R u16 Z2450 16),Z5780,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3306,(R (R Z7343 u34 34) u98 98),Z3306,Z3306⟩⟩,⟨⟨Z913,(R Z4359 u86 86),Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5076,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6254 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3550,Z7655,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1173,Z4568,Z1173,Z1173⟩,⟨(R u10 Z2136 10),(R Z5326 u86 86),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6845 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4082,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R Z4746 u8 8),Z1394,Z1394⟩,⟨Z2341,(R Z5488 u86 86),Z2341,Z2341⟩,⟨Z3206,Z7028,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z725 16),Z4242,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1547 u86 86),(R Z4846 u8 8),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2541,Z5861,Z2541,Z2541⟩,⟨Z3353,(R Z7374 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z954 27),Z4418,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,(R Z5097 u86 86),Z1815,Z1815⟩,⟨Z2806,(R (R Z6494 u34 34) u98 98),Z2806,Z2806⟩,⟨Z3599,(R (R Z7696 u34 34) u98 98),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R (R Z7766 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z1036,Z4466,Z1036,Z1036⟩,⟨(R u101 Z1895 101),Z5159,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2900 120),(R (R Z6562 u34 34) u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3978 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u120 Z1237 120),Z4618,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u108 Z2255 108),Z5400,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3132 121),(R (R Z6922 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4138,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1430 91),(R Z4773 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,Z5616,Z2388,Z2388⟩,⟨Z3264,(R Z7122 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z783 16),Z4284,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1590 91),(R Z4876 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2642 u116 116),(R (R Z6062 u34 34) u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3443,(R (R Z7525 u34 34) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,Z7836,(R u1 Z38 1)⟩,⟨(R u21 Z1096 21),Z4506,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1962 37),Z5198,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2939 121),Z6719,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4008 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u10 Z1319 10),Z4662,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2271 108),(R Z5432 u86 86),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3172,Z6973,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z675 16),Z4172,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1504,(R Z4797 u8 8),Z1504,Z1504⟩,⟨Z2431,Z5754,Z2431,Z2431⟩,⟨Z3293,Z7311,Z3293,Z3293⟩⟩,⟨⟨Z883,(R Z4326 u86 86),Z883,Z883⟩,⟨Z1634,(R Z4903 u8 8),Z1634,Z1634⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6123 u71 71),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3512,Z7565,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z4544,Z1112,Z1112⟩,⟨(R u57 Z2067 57),Z5271,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),Z6795,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4046 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1381 91),Z4702,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),(R Z5467 u86 86),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,(R Z7001 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z691,Z4216,Z691,Z691⟩,⟨Z1521,(R Z4816 u8 8),Z1521,Z1521⟩,⟨Z2464,Z5788,Z2464,Z2464⟩,⟨Z3313,Z7350,Z3313,Z3313⟩⟩,⟨⟨Z925,(R Z4368 u86 86),Z925,Z925⟩,⟨Z1773,Z5081,Z1773,Z1773⟩,⟨Z2771,Z6276,Z2771,Z2771⟩,⟨Z3566,(R Z7665 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,⟨(R (R Z1198 u71 71) u85 85),Z4580,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5357,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6855,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4094,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R (R Z4753 u8 8) u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),(R Z5493 u86 86),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,(R (R (R Z7058 u34 34) u71 71) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u16 Z729 16),Z4250,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1551 u86 86),(R Z4853 u8 8),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u52 Z2554 52),(R Z5959 u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3372,Z7385,Z3372,Z3372⟩⟩,⟨⟨(R u91 Z980 91),Z4430,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1825,Z5105,Z1825,Z1825⟩,⟨(R Z2829 u56 56),Z6516,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3615,(R (R Z7736 u34 34) u98 98),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R (R (R Z7743 u34 34) u98 98) u104 104),(R u1 Z6 1)⟩,⟨(R u52 Z1002 52),Z4440,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1879 37),Z5131,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2837 120),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z182,Z3879,Z182,Z182⟩,⟨Z1203,Z4590,Z1203,Z1203⟩,⟨(R u108 Z2198 108),Z5370,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3090 108),Z6875,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z558 91),Z4110,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),(R Z4759 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R Z5507 u86 86),Z2367,Z2367⟩,⟨Z3234,(R Z7086 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z763,Z4260,Z763,Z763⟩,⟨(R u27 Z1559 27),(R Z4861 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z5991 u34 34) u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3380,Z7503,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7786,(R u65 Z27 65)⟩,⟨(R u21 Z1043 21),Z4476,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1901 101),Z5175,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 (R (R Z2911 u104 104) u116 116) 120),(R Z6572 u104 104),(R u120 (R (R Z2911 u104 104) u116 116) 120),(R u120 (R (R Z2911 u104 104) u116 116) 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z3988 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1248 u86 86),Z4628,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2260 108),Z5406,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3143 121),Z6931,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,⟨Z1477,(R Z4782 u8 8),Z1477,Z1477⟩,⟨Z2403,Z5671,Z2403,Z2403⟩,⟨Z3271,(R (R (R Z7132 u34 34) u71 71) u98 98),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z793 16),Z4294,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1598 91),(R Z4886 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2650 52),Z6078,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3463,(R Z7531 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1101 21),Z4516,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1973 37),(R Z5211 u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,(R Z6734 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z4022 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R Z1354 u74 74),Z4672,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2276,(R Z5452 u86 86),Z2276,Z2276⟩,⟨Z3178,Z6981,Z3178,Z3178⟩⟩,⟨⟨Z680,Z4186,Z680,Z680⟩,⟨Z1509,(R (R Z4802 u8 8) u86 86),Z1509,Z1509⟩,⟨Z2437,Z5771,Z2437,Z2437⟩,⟨(R u120 Z3298 120),Z7334,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z904,(R Z4343 u86 86),Z904,Z904⟩,⟨(R Z1653 u80 80),Z5065,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6136 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3524,(R (R Z7646 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3833,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1149 21),Z4554,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u121 Z2100 121),(R Z5316 u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),(R Z6821 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4060,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1387 91),Z4724,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),(R Z5474 u86 86),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3199,(R Z7011 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4226,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1532,(R Z4828 u8 8),Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z5840,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3326,(R (R Z7359 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z933,Z4394,Z933,Z933⟩,⟨Z1791,Z5087,Z1791,Z1791⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6364 u34 34) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3575,Z7680,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R (R Z7754 u34 34) u98 98),(R u1 Z15 1)⟩,⟨(R u52 Z1009 52),Z4448,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5148,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2841 120),(R (R Z6546 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z187,Z3883,Z187,Z187⟩,⟨(R (R Z1225 u8 8) u56 56),Z4600,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2207,Z5377,Z2207,Z2207⟩,⟨Z3105,(R Z6887 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4116,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1423 91),(R Z4765 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,Z5550,Z2376,Z2376⟩,⟨Z3251,(R (R Z7110 u71 71) u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z773 u80 80),Z4270,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),(R Z4866 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6018,Z2594,Z2594⟩,⟨Z3386,Z7509,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R Z7806 u104 104),(R u65 Z31 65)⟩,⟨(R u21 Z1053 21),Z4486,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1939 101),Z5181,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),(R Z6628 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z295,(R Z3995 u8 8),Z295,Z295⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4642,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2264 108),Z5417,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3155,Z6950,Z3155,Z3155⟩⟩,⟨⟨Z668,Z4156,Z668,Z668⟩,⟨Z1496,(R Z4787 u8 8),Z1496,Z1496⟩,⟨Z2411,Z5732,Z2411,Z2411⟩,⟨Z3280,(R Z7144 u71 71),Z3280,Z3280⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4306,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1620 16),(R Z4892 u8 8),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2657 52),Z6082,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3473,(R Z7541 u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),Z4526,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),(R Z5215 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),Z6768,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4030 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1358 u74 74),Z4684,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2285 37),(R Z5458 u86 86),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3183,(R (R Z6992 u34 34) u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4196 u86 86),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1513,(R (R Z4806 u8 8) u86 86),Z1513,Z1513⟩,⟨(R u16 Z2444 16),Z5776,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3303,Z7340,Z3303,Z3303⟩⟩,⟨⟨Z908,(R Z4350 u86 86),Z908,Z908⟩,⟨(R Z1657 u80 80),Z5072,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2729 101),(R Z6166 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3546,(R (R Z7651 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3858,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,Z4562,Z1158,Z1158⟩,⟨Z2112,(R Z5321 u86 86),Z2112,Z2112⟩,⟨Z2998,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u10 Z485 10),Z4072,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1391 91),Z4732,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,(R Z5481 u86 86),Z2330,Z2330⟩,⟨Z3203,Z7022,Z3203,Z3203⟩⟩,⟨⟨(R Z722 u74 74),Z4232,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1539,(R Z4842 u8 8),Z1539,Z1539⟩,⟨(R u121 Z2529 121),Z5852,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3341,Z7369,Z3341,Z3341⟩⟩,⟨⟨(R u27 Z941 27),Z4412,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,(R Z5093 u86 86),Z1812,Z1812⟩,⟨(R u120 Z2793 120),Z6390,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3591,(R (R Z7692 u34 34) u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R (R Z7760 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1027,Z4460,Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z5154,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2887 120),(R (R Z6558 u34 34) u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z191,Z3891,Z191,Z191⟩,⟨(R u120 Z1234 120),Z4612,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2252 108),Z5383,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3112 57),Z6918,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4128,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1427 91),(R (R Z4769 u8 8) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,Z5587,Z2380,Z2380⟩,⟨Z3259,(R Z7117 u71 71),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z778 16),Z4278,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1584 91),(R Z4873 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z6040,Z2632,Z2632⟩,⟨Z3413,Z7516,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3745,(R Z7815 u104 104),Z35⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4496,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z5190,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),Z6678,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z317,(R Z4002 u8 8),Z317,Z317⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4652,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R Z5429 u86 86),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3166,Z6956,Z3166,Z3166⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4166,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1501,(R Z4792 u8 8),Z1501,Z1501⟩,⟨Z2427,Z5750,Z2427,Z2427⟩,⟨(R Z3290 u56 56),Z7308,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4316 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1625 16),(R Z4897 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2667 52),Z6098,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,Z4534,Z1109,Z1109⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5228,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2955 57),Z6776,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4042 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),Z4692,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2299,(R Z5463 u86 86),Z2299,Z2299⟩,⟨Z3188,(R (R Z6998 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u10 Z688 10),Z4207,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1517,(R (R Z4811 u8 8) u86 86),Z1517,Z1517⟩,⟨(R u16 Z2451 16),Z5782,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u120 Z3307 120),Z7344,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z918,(R Z4360 u86 86),Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5077,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),Z6258,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3551,(R Z7661 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨(R (R Z1195 u71 71) u85 85),Z4570,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R Z2138 u34 34) u44 44),Z5333,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6846 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4084,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),(R Z4748 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,(R Z5489 u86 86),Z2342,Z2342⟩,⟨Z3207,Z7030,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z726 16),Z4244,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1548 u86 86),(R Z4847 u8 8),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u52 Z2542 52),Z5872,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3355,(R Z7375 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R Z5099 u86 86),Z1817,Z1817⟩,⟨Z2821,(R (R Z6496 u34 34) u98 98),Z2821,Z2821⟩,⟨Z3604,Z7731,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R (R Z7767 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R Z1037 u116 116),Z4468,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1896 101),Z5165,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 (R (R Z2906 u104 104) u116 116) 120),(R (R Z6564 u34 34) u98 98),(R u120 (R (R Z2906 u104 104) u116 116) 120),(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3980 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1244,Z4620,Z1244,Z1244⟩,⟨(R u108 Z2256 108),Z5401,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3136 121),Z6923,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4140,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1447,(R Z4776 u8 8),Z1447,Z1447⟩,⟨Z2389,Z5661,Z2389,Z2389⟩,⟨Z3265,(R Z7123 u71 71),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z784 16),Z4286,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1591 91),(R Z4880 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2644 u116 116),(R (R Z6064 u34 34) u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3445,(R (R Z7526 u34 34) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3750,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1097 21),Z4508,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1969 37),Z5202,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2941 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4010 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u10 Z1324 10),Z4664,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2272 108),(R Z5441 u86 86),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3173,(R Z6974 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u10 Z676 10),Z4178,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1505,(R Z4798 u8 8),Z1505,Z1505⟩,⟨Z2432,Z5759,Z2432,Z2432⟩,⟨Z3294,(R Z7312 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z894,(R Z4328 u86 86),Z894,Z894⟩,⟨Z1636,Z5020,Z1636,Z1636⟩,⟨Z2700,(R (R (R Z6129 u34 34) u71 71) u98 98),Z2700,Z2700⟩,⟨Z3517,(R (R Z7633 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z4546,Z1113,Z1113⟩,⟨(R u57 Z2070 57),Z5276,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2975 121),(R (R Z6796 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4048 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1382 91),Z4704,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),(R Z5470 u86 86),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,Z7003,Z3195,Z3195⟩⟩,⟨⟨Z705,Z4218,Z705,Z705⟩,⟨Z1526,(R Z4819 u8 8),Z1526,Z1526⟩,⟨(R u108 Z2467 108),Z5796,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3317,(R (R Z7353 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z929,Z4372,Z929,Z929⟩,⟨Z1785,Z5082,Z1785,Z1785⟩,⟨(R (R Z2774 u38 38) u56 56),Z6282,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3569,Z7673,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,⟨(R Z1199 u71 71),Z4582,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2170,Z5360,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6857 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4098,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),(R Z4754 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),(R Z5494 u86 86),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R (R Z7060 u71 71) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z732 16),Z4252,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1552 u86 86),(R Z4854 u8 8),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2574,Z5966,Z2574,Z2574⟩,⟨Z3373,Z7389,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z982 91),Z4432,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1828 52),Z5108,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2830 u56 56),(R (R Z6533 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3616,(R (R Z7738 u34 34) u98 98),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R (R Z7745 u34 34) u98 98) u104 104),(R u1 Z9 1)⟩,⟨Z1003,Z4442,Z1003,Z1003⟩,⟨(R u37 Z1880 37),Z5133,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2838 120),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z184,Z3880,Z184,Z184⟩,⟨Z1206,Z4594,Z1206,Z1206⟩,⟨(R u108 Z2201 108),Z5372,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3094 108),Z6877,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,⟨(R u27 Z1404 27),(R Z4761 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,(R Z5508 u86 86),Z2368,Z2368⟩,⟨Z3237,(R Z7090 u71 71),Z3237,Z3237⟩⟩,⟨⟨Z766,Z4262,Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z4862 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z5994,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3382,(R Z7504 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,Z7790,(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),Z4480,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1902 101),Z5177,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2915 57),Z6580,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z3990 u8 8) u86 86),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1254,Z4630,Z1254,Z1254⟩,⟨(R u108 Z2261 108),Z5407,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3144 121),Z6947,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4150,Z648,Z648⟩,⟨Z1483,(R Z4783 u8 8),Z1483,Z1483⟩,⟨Z2404,Z5695,Z2404,Z2404⟩,⟨Z3274,(R (R (R Z7134 u34 34) u71 71) u98 98),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z796 16),Z4296,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1606,(R Z4887 u8 8),Z1606,Z1606⟩,⟨(R u52 Z2651 52),Z6079,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3469,Z7534,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1102 21),Z4518,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1974 37),(R Z5212 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),(R Z6737 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4024 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1355,Z4674,Z1355,Z1355⟩,⟨(R u37 Z2278 37),(R Z5453 u86 86),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3180,(R (R Z6982 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z681,Z4188,Z681,Z681⟩,⟨Z1510,(R (R Z4803 u8 8) u86 86),Z1510,Z1510⟩,⟨Z2438,Z5772,Z2438,Z2438⟩,⟨(R u120 Z3299 120),(R Z7335 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z905,(R Z4344 u86 86),Z905,Z905⟩,⟨Z1654,Z5066,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6146 u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3525,(R (R Z7647 u34 34) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u21 Z1150 21),Z4556,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2102 121),(R Z5317 u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),Z6823,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4062 u86 86),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1388 91),Z4726,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R Z5478 u86 86),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3200,(R Z7013 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4227,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1533,(R Z4831 u8 8),Z1533,Z1533⟩,⟨(R u57 Z2497 57),Z5841,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3333,(R (R Z7360 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R Z934 u86 86),Z4398,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1799,(R Z5088 u86 86),Z1799,Z1799⟩,⟨(R u120 Z2781 120),Z6366,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3578,(R (R Z7688 u34 34) u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R (R Z7756 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z1010,Z4450,Z1010,Z1010⟩,⟨(R u101 Z1889 101),Z5150,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2842 120),(R (R Z6550 u34 34) u98 98),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨(R (R Z1227 u8 8) u56 56),Z4602,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2222,Z5379,Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4118,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1424 91),(R Z4766 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,Z5569,Z2377,Z2377⟩,⟨Z3252,(R Z7113 u71 71),Z3252,Z3252⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4272,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u27 Z1571 27),(R Z4867 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2597 52),Z6026,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3388,(R (R Z7512 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7807 u104 104),(R u65 Z32 65)⟩,⟨(R u21 Z1057 21),Z4488,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1940 101),Z5182,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2932 121),Z6654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z3996 u8 8),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4646,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2265 108),(R Z5420 u86 86),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,(R Z6951 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z669,Z4160,Z669,Z669⟩,⟨(R Z1498 u85 85),(R Z4789 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2414,Z5735,Z2414,Z2414⟩,⟨Z3283,(R (R Z7146 u71 71) u104 104),Z3283,Z3283⟩⟩,⟨⟨Z830,Z4308,Z830,Z830⟩,⟨Z1621,(R Z4893 u8 8),Z1621,Z1621⟩,⟨(R u52 Z2661 52),Z6084,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3475,(R Z7543 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1106,Z4528,Z1106,Z1106⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5216 u86 86),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u57 Z2951 57),(R (R Z6769 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z406,(R Z4032 u8 8),Z406,Z406⟩,⟨(R u27 Z1365 27),Z4686,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2291 37),(R Z5459 u86 86),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3184,(R (R (R Z6993 u34 34) u98 98) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z685 16),Z4202,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1514,(R (R Z4807 u8 8) u86 86),Z1514,Z1514⟩,⟨(R u16 Z2445 16),Z5777,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u120 Z3304 120),Z7341,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z909,(R Z4352 u86 86),Z909,Z909⟩,⟨(R Z1658 u80 80),(R Z5073 u86 86),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 Z2732 101),(R Z6168 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3547,(R Z7652 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3859,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1160 21),Z4564,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2117,(R Z5324 u86 86),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6842 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨(R u91 Z1392 91),(R Z4733 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2335,(R Z5485 u86 86),Z2335,Z2335⟩,⟨Z3204,Z7024,Z3204,Z3204⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4234,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1542,(R Z4843 u8 8),Z1542,Z1542⟩,⟨(R u121 Z2532 121),Z5854,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3351,(R Z7371 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z945 27),Z4414,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,(R Z5095 u86 86),Z1813,Z1813⟩,⟨Z2796,(R (R Z6454 u34 34) u98 98),Z2796,Z2796⟩,⟨Z3593,(R (R Z7694 u34 34) u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R (R Z7761 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨(R u101 Z1893 101),Z5155,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2889 120),(R (R Z6559 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z192,(R Z3974 u8 8),Z192,Z192⟩,⟨Z1235,Z4614,Z1235,Z1235⟩,⟨(R u108 Z2253 108),Z5388,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3117 57),Z6920,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z618,(R Z4130 u86 86),Z618,Z618⟩,⟨(R u91 Z1428 91),(R Z4770 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,Z5596,Z2381,Z2381⟩,⟨Z3260,(R (R (R Z7118 u34 34) u71 71) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z780 16),Z4280,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1585 91),(R Z4874 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z6046,Z2639,Z2639⟩,⟨Z3417,(R (R Z7522 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,Z7834,(R u1 Z36 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4502,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z5191,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),Z6688,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4004 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4654,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2269 108),(R Z5430 u86 86),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3168,Z6958,Z3168,Z3168⟩⟩,⟨⟨(R u16 Z673 16),Z4168,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1502,(R Z4793 u8 8),Z1502,Z1502⟩,⟨Z2429,Z5751,Z2429,Z2429⟩,⟨Z3291,Z7309,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z866 65),(R Z4320 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1626 16),(R Z4901 u8 8),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6106 u71 71),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3496,Z7554,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,Z4536,Z1110,Z1110⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5248,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2956 57),Z6777,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4043 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z4698,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),(R Z5465 u86 86),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,(R (R Z6999 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u10 Z689 10),Z4210,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1518,(R (R Z4812 u8 8) u86 86),Z1518,Z1518⟩,⟨(R u16 Z2455 16),Z5786,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u120 Z3308 120),Z7347,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z923,(R Z4364 u86 86),Z923,Z923⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5078,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,Z6260,Z2753,Z2753⟩,⟨Z3563,(R Z7662 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z173,Z3864,Z173,Z173⟩,⟨(R Z1196 u85 85),Z4572,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2144 108),Z5352,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6847 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4086,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),(R Z4751 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,(R Z5491 u86 86),Z2345,Z2345⟩,⟨Z3208,Z7035,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z727 16),Z4246,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1549,(R Z4849 u8 8),Z1549,Z1549⟩,⟨Z2548,(R Z5957 u71 71),Z2548,Z2548⟩,⟨Z3357,(R Z7376 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z971 91),Z4426,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,(R Z5100 u86 86),Z1818,Z1818⟩,⟨Z2824,Z6498,Z2824,Z2824⟩,⟨Z3613,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R Z7768 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R Z1038 u116 116),Z4470,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1897 101),Z5170,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 (R (R Z2908 u104 104) u116 116) 120),(R (R Z6566 u34 34) u98 98),(R u120 (R (R Z2908 u104 104) u116 116) 120),(R u120 (R (R Z2908 u104 104) u116 116) 120)⟩⟩,⟨⟨Z247,(R Z3982 u8 8),Z247,Z247⟩,⟨(R u120 Z1245 120),Z4622,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2257 108),Z5402,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3137 121),(R Z6924 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4142,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1455 21),(R Z4777 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,Z5665,Z2392,Z2392⟩,⟨Z3267,(R (R (R Z7128 u34 34) u71 71) u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z787 16),Z4288,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1592 91),(R Z4882 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2645 u116 116),(R Z6070 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3446,(R (R Z7528 u34 34) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1098 21),Z4510,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1970 37),(R Z5208 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2942 121),(R Z6723 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4012 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1329,Z4666,Z1329,Z1329⟩,⟨(R u108 Z2273 108),(R Z5443 u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3174,Z6976,Z3174,Z3174⟩⟩,⟨⟨(R u10 Z677 10),Z4180,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1506,(R (R Z4799 u8 8) u86 86),Z1506,Z1506⟩,⟨Z2433,Z5760,Z2433,Z2433⟩,⟨(R u120 Z3295 120),Z7314,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z896,(R Z4331 u86 86),Z896,Z896⟩,⟨Z1641,(R Z5058 u86 86),Z1641,Z1641⟩,⟨(R u37 Z2703 37),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3519,Z7640,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z4548,Z1114,Z1114⟩,⟨(R u57 Z2076 57),Z5300,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2976 121),Z6797,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4052,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1383 91),Z4706,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),(R Z5471 u86 86),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,Z7004,Z3196,Z3196⟩⟩,⟨⟨Z706,Z4220,Z706,Z706⟩,⟨Z1527,(R Z4821 u8 8),Z1527,Z1527⟩,⟨(R u108 Z2473 108),Z5797,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3319,(R (R (R Z7354 u34 34) u98 98) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z930 u86 86),Z4378,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1786,Z5083,Z1786,Z1786⟩,⟨(R (R Z2776 u38 38) u56 56),Z6290,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z178,Z3874,Z178,Z178⟩,⟨(R (R Z1200 u71 71) u85 85),Z4584,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2193 u44 44),Z5361,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3052,(R Z6858 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4100,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),(R Z4756 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R Z5496 u86 86),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3219,(R Z7065 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z733 16),(R Z4254 u86 86),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1553,(R Z4856 u8 8),Z1553,Z1553⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3375,Z7395,Z3375,Z3375⟩⟩,⟨⟨Z985,Z4434,Z985,Z985⟩,⟨(R u52 Z1837 52),Z5112,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2832,(R (R Z6534 u34 34) u98 98),Z2832,Z2832⟩,⟨Z3619,(R (R Z7739 u34 34) u98 98),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31423 ok31423)
