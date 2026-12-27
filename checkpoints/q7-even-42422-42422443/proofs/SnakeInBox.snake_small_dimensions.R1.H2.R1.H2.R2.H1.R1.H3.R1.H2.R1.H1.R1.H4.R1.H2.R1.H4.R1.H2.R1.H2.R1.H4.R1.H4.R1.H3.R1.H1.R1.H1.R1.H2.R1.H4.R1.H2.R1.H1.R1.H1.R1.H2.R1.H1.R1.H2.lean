import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482937896) (lf 57349) (lf 57349)) (node (lf 2023609) (lf 9150341751067296202780) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 1062970467466051592) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841377)) (node (node (lf 1171595) (lf 1026926277485690944) (lf 1171595) (lf 1171595)) (node (lf 8523341855) (lf 9150611973642008690728) (lf 8523341855) (lf 8523341855)) (node (lf 134705543946405) (lf 8781532962685419290638) (lf 134705543946405) (lf 134705543946405)) (lf 3359031)) (node (node (lf 6241361947) (lf 1117015865977405536) (lf 6241361947) (lf 6241361947)) (node (lf 1794253) (lf 1117024663211278420) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 8781650062872800903194) (lf 140203773452463) (lf 140203773452463)) (lf 3539327)) (node (node (lf 11342766215) (lf 131953476108340) (lf 11342766215) (lf 11342766215)) (node (lf 52232641372183) (lf 2023660) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315284664) (lf 837755301926486044))) (node (node (node (lf 1335443) (lf 1116999921649516590) (lf 1335443) (lf 1335443)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 17181016192) (lf 53332690001951) (lf 53332690001951)) (lf 141304358969537)) (node (node (lf 7600770206283894702214) (lf 1008916277022687304) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1056833) (lf 9371846805035894243374) (lf 1056833) (lf 1056833)) (node (lf 135255434215590) (lf 1343558) (lf 135255434215590) (lf 135255434215590)) (lf 3178833)) (node (node (lf 6375596047) (lf 1135033559263707238) (lf 6375596047) (lf 6375596047)) (node (lf 15906611405) (lf 1135043461646352504) (lf 15906611405) (lf 15906611405)) (node (lf 2007267) (lf 990899676335620164) (lf 2007267) (lf 2007267)) (lf 107215269789760)) (node (node (lf 101166412513416) (lf 131954818285640) (lf 101166412513416) (lf 101166412513416)) (node (lf 16711868569) (lf 135802839941188) (lf 16711868569) (lf 16711868569)) (lf 2072701) (lf 1134992877333479452))) (node (node (node (lf 4764917767) (lf 1035926879670681652) (lf 4764917767) (lf 4764917767)) (node (lf 8254873627) (lf 9372062967922403770396) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918370892693662) (lf 9395896390) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171569856)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 9150485886046581620800) (lf 55531042054213) (lf 55531042054213)) (node (lf 876643) (lf 120959433146436) (lf 876643) (lf 876643)) (lf 3162463)) (node (node (lf 4362330141) (lf 131951597060120) (lf 4362330141) (lf 4362330141)) (node (lf 14966972559) (lf 16577429644) (lf 14966972559) (lf 14966972559)) (node (lf 8121131061) (lf 140746078945350) (lf 8121131061) (lf 8121131061)) (lf 139647641542782)) (node (node (lf 130854635823246) (lf 1144037460319125600) (lf 130854635823246) (lf 130854635823246)) (node (lf 1117015867118911640) (lf 129757271711838) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224653533) (lf 963877533244899358))) (node (node (node (lf 110511187370119) (lf 1008913531397734458) (lf 110511187370119) (lf 110511187370119)) (node (lf 139100905971869) (lf 7379562412976084877352) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589668572) (lf 1153052355886841966) (lf 140752589668572) (lf 140752589668572)) (lf 3326223)) (node (node (lf 10268893321) (lf 1035945571368353878) (lf 10268893321) (lf 10268893321)) (node (lf 4899528773) (lf 9150593976835685220424) (lf 4899528773) (lf 4899528773)) (node (lf 1080994218402152652) (lf 122060555403356) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3424633)) (node (node (lf 125906229436579) (lf 1116979578671136798) (lf 125906229436579) (lf 125906229436579)) (node (lf 1744981) (lf 12013649934) (lf 1744981) (lf 1744981)) (lf 9298276040562678857908) (lf 1026904287253135384)) (node (node (lf 1387172460663054386) (lf 1080990364607496216) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14967070875) (lf 122054918258696) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894) (lf 878304193193394216)))) (node (node (node (node (lf 1106053) (lf 1135014319756378152) (lf 1106053) (lf 1106053)) (node (lf 1564839) (lf 1080966175619760156) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 78074721468430) (lf 123709890928797) (lf 123709890928797)) (lf 70927023611969)) (node (node (lf 918813498284261508) (lf 131954281373760) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 17114341567) (lf 1117024660258488360) (lf 17114341567) (lf 17114341567)) (node (lf 1099004218327990436) (lf 8191345238716696985614) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359035)) (node (node (lf 121508719730829) (lf 1144037463741677664) (lf 121508719730829) (lf 121508719730829)) (node (lf 1794255) (lf 1117024664016584800) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 107763145949252) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 85771571781660)) (node (node (lf 15503581351) (lf 1116994971833925690) (lf 15503581351) (lf 15503581351)) (node (lf 14967038163) (lf 135800021450778) (lf 14967038163) (lf 14967038163)) (lf 8389615675) (lf 900805696709787676))) (node (node (node (lf 1089541) (lf 878304193998700596) (lf 1089541) (lf 1089541)) (node (lf 12953526453) (lf 1080987066340999196) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 999883789067599898) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751857)) (node (node (lf 79724190736521) (lf 1035937878545055816) (lf 79724190736521) (lf 79724190736521)) (node (lf 1153027620231151800) (lf 9371954891426951331886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040457) (lf 1933476) (lf 6913040457) (lf 6913040457)) (lf 3293521)) (node (node (lf 122606218076311) (lf 136355549110392) (lf 122606218076311) (lf 122606218076311)) (node (lf 1695823) (lf 9127223304) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 990899676335702084) (lf 2023603) (lf 2023603)) (lf 117660831580246)) (node (node (lf 876603) (lf 1008922874427998292) (lf 876603) (lf 876603)) (node (lf 16711852233) (lf 990899682174271556) (lf 16711852233) (lf 16711852233)) (lf 1711438235534573660) (lf 756691608145297438))) (node (node (node (lf 11208302727) (lf 1116999922052169780) (lf 11208302727) (lf 11208302727)) (node (lf 9224227824150620029082) (lf 8412616104405159706654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 120955675050064) (lf 70925010329693) (lf 70925010329693)) (lf 3318163)) (node (node (lf 10268893331) (lf 1035944475614822484) (lf 10268893331) (lf 10268893331)) (node (lf 125907840344261) (lf 9298167925027583557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846266603) (lf 140750642741316) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 4362313753) (lf 837755302262030364) (lf 4362313753) (lf 4362313753)) (node (lf 184723389923400) (lf 16577036358) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852564565) (lf 1153042459476590662) (lf 7852564565) (lf 7852564565)) (lf 878294296514854936)) (node (node (lf 532527) (lf 1135033559599251558) (lf 532527) (lf 532527)) (node (lf 8255152219) (lf 1071933686255829000) (lf 8255152219) (lf 8255152219)) (lf 139104664527037) (lf 131951999672350))) (node (node (node (lf 110511187370117) (lf 1116994971498381370) (lf 110511187370117) (lf 110511187370117)) (node (lf 1135011022429913244) (lf 8486403086197690269736) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15504023779) (lf 107761669537806) (lf 15504023779) (lf 15504023779)) (lf 3522841)) (node (node (lf 32437673631771) (lf 1117010368419266646) (lf 32437673631771) (lf 32437673631771)) (node (lf 4899528713) (lf 1080989268317077576) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 15839510622) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 125906229436549) (lf 900812294115098664) (lf 125906229436549) (lf 125906229436549)) (node (lf 1531287651155091538) (lf 135799216062478) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 974935) (lf 131951597019160)) (node (node (lf 134702859460773) (lf 7895918118056491204636) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 738675010411118600) (lf 1810525) (lf 1810525)) (lf 141304358985919) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 900827139535339566) (lf 1597573) (lf 1597573)) (node (lf 2023591) (lf 8265042150715703230492) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1540236) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926620958785)) (node (node (lf 1215997190170861574) (lf 1135012668542779456) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 7449927779) (lf 107762474844186) (lf 7449927779) (lf 7449927779)) (lf 3178821)) (node (node (lf 990895282651873420) (lf 1117018065000661092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1925315) (lf 9372081019704308629600) (lf 1925315) (lf 1925315)) (node (lf 16175186156) (lf 120957285662790) (lf 16175186156) (lf 16175186156)) (lf 92368641548328)) (node (node (lf 335911) (lf 1026926277821235264) (lf 335911) (lf 335911)) (node (lf 14430150857) (lf 135804451323996) (lf 14430150857) (lf 14430150857)) (lf 16980599019) (lf 1008892087766876188))) (node (node (node (lf 13221568645) (lf 900827139937992756) (lf 13221568645) (lf 13221568645)) (node (lf 12953526441) (lf 9150611967044938924060) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 107764757135428) (lf 140202833862863) (lf 140202833862863)) (lf 141304224686273)) (node (node (lf 9731948684) (lf 1135017066589290568) (lf 9731948684) (lf 9731948684)) (node (lf 140750441906360) (lf 9372062977818008420398) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912811049) (lf 1540176) (lf 6912811049) (lf 6912811049)) (lf 3490133)) (node (node (lf 122608365592719) (lf 139654083993726) (lf 122608365592719) (lf 122608365592719)) (node (lf 5436465167) (lf 135798813491208) (lf 5436465167) (lf 5436465167)) (node (lf 1859795) (lf 8191345268403510935620) (lf 1859795) (lf 1859795)) (lf 125357412974692)) (node (node (lf 909359) (lf 1008923973939626070) (lf 909359) (lf 909359)) (node (lf 15101141145) (lf 12013142086) (lf 15101141145) (lf 15101141145)) (lf 141304224768221) (lf 878304192522305566))) (node (node (node (lf 1122313) (lf 864793392365174842) (lf 1122313) (lf 1122313)) (node (lf 106115557187741) (lf 1080987066475216926) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 140746884644944) (lf 8657838175) (lf 8657838175)) (lf 3383707)) (node (node (lf 14429642899) (lf 1135023663659057236) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172895966150788) (lf 9372062987713613070400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091627) (lf 1933382) (lf 139104396091627) (lf 139104396091627)) (lf 3359091)) (node (node (lf 1297089473536049180) (lf 1026906486611935260) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 6107603027) (lf 135804585345118) (lf 6107603027) (lf 6107603027)) (node (lf 16712114389) (lf 999920069864292432) (lf 16712114389) (lf 16712114389)) (lf 900803497686532120)) (node (node (lf 1466419) (lf 1135043455203901560) (lf 1466419) (lf 1466419)) (node (lf 8255135771) (lf 8117206978352254140424) (lf 8255135771) (lf 8255135771)) (lf 9445872513900345131196) (lf 1134993976845107230))) (node (node (node (lf 110512261243017) (lf 900825487919087680) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362592303) (lf 1080980470076440616) (lf 4362592303) (lf 4362592303)) (node (lf 6778806341) (lf 15838855182) (lf 6778806341) (lf 6778806341)) (lf 3277089)) (node (node (lf 102815008792731) (lf 1144031966183538774) (lf 102815008792731) (lf 102815008792731)) (node (lf 5436416009) (lf 9150620998433449492552) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538449985582) (lf 129753379192858) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 131952670801960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510330785989) (lf 2023494) (lf 121510330785989) (lf 121510330785989)) (lf 2023639) (lf 1135014318682636312)) (node (node (lf 1098979476296319140) (lf 9371657643955939688476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057749) (lf 882780298453483528) (lf 68725987057749) (lf 68725987057749)) (lf 140203773386943) (lf 963877533915988008)))) (node (node (node (node (lf 1597575) (lf 1035923581135798318) (lf 1597575) (lf 1597575)) (node (lf 3825639465) (lf 9150485866255372320796) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 14765097052) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304359002353)) (node (node (lf 96217938927759) (lf 954873081494143048) (lf 96217938927759) (lf 96217938927759)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 130852219371546) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 2080595983) (lf 1144039662764933220) (lf 2080595983) (lf 2080595983)) (node (lf 8634058124478226382986) (lf 9372063007504822370404) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1007699) (lf 990899682778251332) (lf 1007699) (lf 1007699)) (lf 107214464483380)) (node (node (lf 92919941079177) (lf 1144019868133081152) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711950551) (lf 107764757454916) (lf 16711950551) (lf 16711950551)) (lf 17114816731) (lf 131951865454620))) (node (node (node (lf 1006706695) (lf 1008905281906409524) (lf 1006706695) (lf 1006706695)) (node (lf 16711622825) (lf 1117024659453181980) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 107761535336516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141303956119745)) (node (node (lf 10403111059) (lf 1144024269602144328) (lf 10403111059) (lf 10403111059)) (node (lf 1614019) (lf 1080990366889197626) (lf 1614019) (lf 1614019)) (node (lf 8120770601) (lf 15973449838) (lf 8120770601) (lf 8120770601)) (lf 3539287)) (node (node (lf 999903581552459918) (lf 1144050654123114616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7449862223) (lf 1466508) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 1153051260133310532) (lf 2007157) (lf 2007157)) (lf 136349106659448)) (node (node (lf 131404458745999) (lf 1035951069262037088) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008923978503880856) (lf 140754065293382) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139105067049149) (lf 900827138461597726))) (node (node (node (lf 9740205152083657170948) (lf 954870335869190202) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 139100906021021) (lf 8264925063722461151272) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838161) (lf 1153042460282191964) (lf 8657838161) (lf 8657838161)) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 1008923973604081750) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98530627489893313900199942) (lf 9371900862525073948744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091597) (lf 14898937936) (lf 139104396091597) (lf 139104396091597)) (lf 3539315)) (node (node (lf 11208532131) (lf 1134992877669023772) (lf 11208532131) (lf 11208532131)) (node (lf 14698602707) (lf 135805659086958) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 1071978764487606352) (lf 16980549813) (lf 16980549813)) (lf 963853892469833752)) (node (node (lf 1532083) (lf 9150395792063801491480) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 107761266884616) (lf 16846135515) (lf 16846135515)) (lf 2089087) (lf 878297596123529256))) (node (node (node (lf 7379454317793297612932) (lf 963875882702389312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228341791) (lf 9298167911833444024360) (lf 4228341791) (lf 4228341791)) (node (lf 125909316706469) (lf 1062934183984447502) (lf 125909316706469) (lf 125909316706469)) (lf 3375413)) (node (node (lf 8043618172539944263818) (lf 1035951072684589152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 876635) (lf 1144046260170244168) (lf 876635) (lf 876635)) (node (lf 140203907735759) (lf 999902481704796186) (lf 140203907735759) (lf 140203907735759)) (lf 3383707)) (node (node (lf 3154452519) (lf 900815592649981998) (lf 3154452519) (lf 3154452519)) (node (lf 134705007206597) (lf 14764925020) (lf 134705007206597) (lf 134705007206597)) (lf 13872528070710259515448) (lf 756690508633669660)) (node (node (lf 1515699) (lf 8264898035527627112476) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 990866690986786824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881518900173848766) (lf 1026927928699289640))))) (node (node (node (node (node (lf 155653) (lf 1116985075893731368) (lf 155653) (lf 155653)) (node (lf 1564851) (lf 7379481341585722294300) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 9530605582) (lf 123709890977949) (lf 123709890977949)) (lf 70927023841345)) (node (node (lf 1269899) (lf 1026927930309902400) (lf 1269899) (lf 1269899)) (node (lf 12953575611) (lf 9371972902526925963304) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260036) (lf 1152999578522927118) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408183)) (node (node (lf 103914386186381) (lf 1135030260728823904) (lf 103914386186381) (lf 103914386186381)) (node (lf 1925325) (lf 1135039061720793172) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 107764757332036) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3309953)) (node (node (lf 15503532199) (lf 954865385248292922) (lf 15503532199) (lf 15503532199)) (node (lf 12618104422856248672278) (lf 16577839214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056315) (lf 878304192388087836))) (node (node (node (lf 1597587) (lf 1135014320159031342) (lf 1597587) (lf 1597587)) (node (lf 8120705081) (lf 1080981568782778396) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 103364428922906) (lf 69825498701855) (lf 69825498701855)) (lf 141304358904033)) (node (node (lf 7600842263877932630150) (lf 1008916280780783688) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 141300197744829) (lf 1080980470479093806) (lf 141300197744829) (lf 141300197744829)) (node (lf 135255904018598) (lf 1343568) (lf 135255904018598) (lf 135255904018598)) (lf 3211601)) (node (node (lf 6375858207) (lf 1135033563021803622) (lf 6375858207) (lf 6375858207)) (node (lf 14832738445) (lf 1144050660901109880) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 999906875724578884) (lf 2007251) (lf 2007251)) (lf 109960827592776)) (node (node (lf 101166412497032) (lf 1117002668415320136) (lf 101166412497032) (lf 101166412497032)) (node (lf 15101239497) (lf 107764152664132) (lf 15101239497) (lf 15101239497)) (lf 70926889607261) (lf 1135014318951071772))) (node (node (node (lf 4765048839) (lf 1035935128759353396) (lf 4765048839) (lf 4765048839)) (node (lf 11585104751532957909018) (lf 7379454321087469649950) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371950412022486253726) (lf 122055186694214) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506746634698944)) (node (node (lf 2080579607) (lf 1026937272601968724) (lf 2080579607) (lf 2080579607)) (node (lf 11953940565910847266882) (lf 9371846814931498893376) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1007723) (lf 122058944790596) (lf 1007723) (lf 1007723)) (lf 3211615)) (node (node (lf 4362330137) (lf 711654512695427100) (lf 4362330137) (lf 4362330137)) (node (lf 16040714383) (lf 107761535320115) (lf 16040714383) (lf 16040714383)) (node (lf 8389566565) (lf 999920069864292422) (lf 8389566565) (lf 8389566565)) (lf 139651064135806)) (node (node (lf 1071961176664227982) (lf 131956697333860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 639588122027474952) (lf 1794139) (lf 1794139)) (lf 141304224653501) (lf 1008913529518686238))) (node (node (node (lf 110512261111943) (lf 1026927929907249210) (lf 110512261111943) (lf 110512261111943)) (node (lf 1135012671898730676) (lf 8265006128515753967656) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1859683) (lf 84671925010446) (lf 1859683) (lf 1859683)) (lf 3375385)) (node (node (lf 12416393353) (lf 1035945575126450262) (lf 12416393353) (lf 12416393353)) (node (lf 40136939708425) (lf 9298167929425630068808) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416012) (lf 15839494236) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3449251)) (node (node (lf 99517145063557) (lf 1134993977180651550) (lf 99517145063557) (lf 99517145063557)) (node (lf 51132995625029) (lf 9530433550) (lf 51132995625029) (lf 51132995625029)) (lf 991351) (lf 1026927927625547800)) (node (node (lf 1387172460663054386) (lf 1117024659184746520) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14698569883) (lf 15838806024) (lf 14698569883) (lf 14698569883)) (lf 115457101795695841518534718) (lf 864783496760524840)))) (node (node (node (node (lf 1138821) (lf 1144006673658003496) (lf 1138821) (lf 1138821)) (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 1071934786035892238) (lf 139103322218701) (lf 139103322218701)) (lf 70926889590881)) (node (node (lf 918820095555379338) (lf 131954483134528) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12819325103) (lf 1135039058768003112) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1062970467868704782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522875)) (node (node (lf 103364630364300) (lf 1035953271707844708) (lf 103364630364300) (lf 103364630364300)) (node (lf 1925327) (lf 1144046261780856928) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 107763146031172) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107212853870620)) (node (node (lf 15503515783) (lf 1135009370343440442) (lf 15503515783) (lf 15503515783)) (node (lf 14430134423) (lf 107764153352260) (lf 14430134423) (lf 14430134423)) (lf 8523833435) (lf 900827138327379996))) (node (node (node (lf 4630585349) (lf 864790093830291508) (lf 4630585349) (lf 4630585349)) (node (lf 12416622761) (lf 9150593952646429409308) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 11007000646) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224751841)) (node (node (lf 79724123619464) (lf 131954818244680) (lf 79724123619464) (lf 79724123619464)) (node (lf 1153027620231151800) (lf 1117024660661141550) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040425) (lf 15973253230) (lf 6913040425) (lf 6913040425)) (lf 3342673)) (node (node (lf 105014032031887) (lf 136355549569144) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436465223) (lf 9127780360) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 129755526070340) (lf 2056419) (lf 2056419)) (lf 123154967126112)) (node (node (lf 1342130966965370914) (lf 1117009265485086804) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295834777) (lf 1112511166905303108) (lf 14295834777) (lf 14295834777)) (lf 1711436586065756252) (lf 878294296917508126))) (node (node (node (lf 10134610055) (lf 1135006071473012788) (lf 10134610055) (lf 10134610055)) (node (lf 1126003273486450842) (lf 9150485867354883948574) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338141) (lf 122055186694224) (lf 6510338141) (lf 6510338141)) (lf 3416479)) (node (node (lf 10671562903) (lf 131955623551060) (lf 10671562903) (lf 10671562903)) (node (lf 7822338331541218279556) (lf 9371954901322555981888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943843) (lf 655430) (lf 16040943843) (lf 16040943843)) (lf 3309929)) (node (node (lf 6509797401) (lf 864776900026302492) (lf 6509797401) (lf 6509797401)) (node (lf 184724396580942) (lf 12013633616) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852433461) (lf 1071978764487606342) (lf 7852433461) (lf 7852433461)) (lf 810731505138958360)) (node (node (lf 4362461225) (lf 136355549151352) (lf 4362461225) (lf 4362461225)) (node (lf 6241869851) (lf 1152998479548645384) (lf 6241869851) (lf 6241869851)) (lf 139104664395965) (lf 131954482855966))) (node (node (node (lf 92919001391241) (lf 1116999922454822970) (lf 92919001391241) (lf 92919001391241)) (node (lf 1135012671898681500) (lf 1080973873006575656) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15504007331) (lf 9530032142) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 10404368998033204142098) (lf 1135024763170685014) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5436416069) (lf 9150611991234194735176) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 15973843054) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)) (node (node (lf 810740302977712260) (lf 954855489643642920) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1531287650685304900) (lf 1466532) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2040055) (lf 131954482806808)) (node (node (lf 846777897163571364) (lf 8264852999531353325596) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605909) (lf 882795696045457416) (lf 68725718605909) (lf 68725718605909)) (lf 141304358887647) (lf 954855489308098600)))) (node (node (node (node (lf 1138823) (lf 963865987097739310) (lf 1138823) (lf 1138823)) (node (lf 9076653869361316282518) (lf 8412616103305648078876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 13154484292) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14167680482238152835136)) (node (node (lf 1216014782356905990) (lf 1135014321366990912) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 17114325167) (lf 7084360467899201519662) (lf 17114325167) (lf 17114325167)) (node (lf 6913024071) (lf 10335338522) (lf 6913024071) (lf 6913024071)) (lf 3195205)) (node (node (lf 990895282651873420) (lf 1135032459752079460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1925339) (lf 1080990369707769956) (lf 1925339) (lf 1925339)) (node (lf 17181843694) (lf 15839035462) (lf 17181843694) (lf 17181843694)) (lf 107213659177000)) (node (node (lf 2751782921) (lf 131954281414720) (lf 2751782921) (lf 2751782921)) (node (lf 16711868629) (lf 135804585541726) (lf 16711868629) (lf 16711868629)) (lf 16980599003) (lf 1008913529384468508))) (node (node (node (lf 11074117765) (lf 954870335466537012) (lf 11074117765) (lf 11074117765)) (node (lf 12953526425) (lf 9371972895929856196636) (lf 12953526425) (lf 12953526425)) (node (lf 123710025097375) (lf 12617613382) (lf 123710025097375) (lf 123710025097375)) (lf 141304224555201)) (node (node (lf 9731948680) (lf 1135017070347386952) (lf 9731948680) (lf 9731948680)) (node (lf 1597507) (lf 9371846808334429126708) (lf 1597507) (lf 1597507)) (node (lf 8121000009) (lf 14765490268) (lf 8121000009) (lf 8121000009)) (lf 3359063)) (node (node (lf 855771350710796430) (lf 139654084452478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6375989319) (lf 78074721230862) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1062970471492583492) (lf 1859763) (lf 1859763)) (lf 126456924602470)) (node (node (lf 7449468943) (lf 1117010364996714582) (lf 7449468943) (lf 7449468943)) (node (lf 16711950489) (lf 16576544838) (lf 16711950489) (lf 16711950489)) (lf 141304224768189) (lf 864777999202385950))) (node (node (node (lf 40134926082057) (lf 878307492936286266) (lf 40134926082057) (lf 40134926082057)) (node (lf 139101174472891) (lf 9150611968144450551838) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 999920072951316572) (lf 70925010313297) (lf 70925010313297)) (lf 3211529)) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 56630687899719) (lf 8265096218100487585864) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639781) (lf 15972810822) (lf 139104127639781) (lf 139104127639781)) (lf 3391859)) (node (node (lf 1297089473536049176) (lf 1035913685866692636) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 14430150867) (lf 16577822860) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 129757136781392) (lf 16712114357) (lf 16712114357)) (lf 900827138058944536)) (node (node (lf 434227) (lf 1144050654458658936) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 84671522357256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124) (lf 1144001176099864606))) (node (node (node (lf 6198790635083801870468) (lf 900827140743299136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362592287) (lf 8412724196293774934056) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 130851414065166) (lf 7852564549) (lf 7852564549)) (lf 3326241)) (node (node (lf 120407194820755) (lf 1026943869671735392) (lf 120407194820755) (lf 120407194820755)) (node (lf 13490495625) (lf 9371981927318366765128) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 1071946881603321882) (lf 140203907735787) (lf 140203907735787)) (lf 3441021)) (node (node (lf 1026919682161262724) (lf 1134999474738790440) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14832804037) (lf 1466448) (lf 14832804037) (lf 14832804037)) (lf 2039929) (lf 1143997877564981272)) (node (node (lf 1098981675319574692) (lf 6420223628153316507676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332555767837) (lf 882780299124572168) (lf 53332555767837) (lf 53332555767837)) (lf 9445881521099734106334) (lf 1008898684836642856)))) (node (node (node (node (lf 1204363) (lf 1035935128356700206) (lf 1204363) (lf 1204363)) (node (lf 3825639449) (lf 9298059818845317169180) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976408625308) (lf 14899314782) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002305)) (node (node (lf 113810124972175) (lf 954873085252239432) (lf 113810124972175) (lf 113810124972175)) (node (lf 8657575999) (lf 9298023799943902789678) (lf 8657575999) (lf 8657575999)) (node (lf 131407143526567) (lf 140747824168986) (lf 131407143526567) (lf 131407143526567)) (lf 3293511)) (node (node (lf 6375596059) (lf 131956831510630) (lf 6375596059) (lf 6375596059)) (node (lf 14832738501) (lf 1117024664419237990) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395718072385586) (lf 1071964476071067716) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102264246198330)) (node (node (lf 101716168319113) (lf 1008916277358231624) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101255833) (lf 135802840907844) (lf 15101255833) (lf 15101255833)) (lf 17114816699) (lf 131954482839580))) (node (node (node (lf 4764803079) (lf 1008913530995081268) (lf 4764803079) (lf 4764803079)) (node (lf 16711622809) (lf 1135039057962696732) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 999906878811783236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303419248833)) (node (node (lf 14161207443) (lf 963886877818667092) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 1117024661466447930) (lf 1728707) (lf 1728707)) (node (lf 1621361843262521384) (lf 17181409408) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3440987)) (node (node (lf 999903581552427150) (lf 1144050657881211000) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 6375989263) (lf 2023564) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 122052099571782) (lf 8389599349) (lf 8389599349)) (lf 136352529252472)) (node (node (lf 104465350049934) (lf 131956428898400) (lf 104465350049934) (lf 104465350049934)) (node (lf 1117015867253227672) (lf 120958292295760) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719085) (lf 954849991749959710))) (node (node (node (lf 84122371432583) (lf 963872584167505978) (lf 84122371432583) (lf 84122371432583)) (node (lf 106115557138589) (lf 1080959579355201576) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 129757271392350) (lf 15101321437) (lf 15101321437)) (lf 3244303)) (node (node (lf 1253401) (lf 1008923977362178134) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 9371909869724328706120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590605) (lf 1933392) (lf 139104127590605) (lf 139104127590605)) (lf 3252619)) (node (node (lf 15235063971) (lf 1144000076923781148) (lf 15235063971) (lf 15235063971)) (node (lf 14430134419) (lf 140746884644915) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 1062971572614840412) (lf 16443547861) (lf 16443547861)) (lf 963877532842246168)) (node (node (lf 1466531) (lf 1080973871932833816) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 9127378952) (lf 14832853147) (lf 14832853147)) (lf 70927023726687) (lf 810740301231980584))) (node (node (node (lf 7379454317793767399558) (lf 963877535526600768) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8523341883) (lf 9371954888128416448552) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079493) (lf 129753379094542) (lf 134706081079493) (lf 134706081079493)) (lf 3391797)) (node (node (lf 8043618171440365453450) (lf 131956428857440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246157188972610) (lf 9372062992111659581512) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203907735727) (lf 882790194058133530) (lf 140203907735727) (lf 140203907735727)) (lf 3408255)) (node (node (lf 6912548903) (lf 1008901983707070510) (lf 6912548903) (lf 6912548903)) (node (lf 1098999269653364932) (lf 16577691740) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249018101) (lf 878294296783290396)) (node (node (lf 1564857) (lf 8412471988117571960860) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 1152996279988043784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9408965512754617893054) (lf 1035920282600914984))))) (node (node (node (node (node (lf 155655) (lf 1116999921246863400) (lf 155655) (lf 155655)) (node (lf 1466535) (lf 1080959578549895196) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 882783601685987342) (lf 139103053766869) (lf 139103053766869)) (lf 70927023808609)) (node (node (lf 702640716170477700) (lf 1035933476740448320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953575599) (lf 1080990365681238056) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 129751902191630) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506487)) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 121506572230797) (lf 121506572230797)) (node (lf 1679499) (lf 9372062998708729348180) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017710) (lf 12617809990) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 83572548526104)) (node (node (lf 11745419427) (lf 1008908580776837178) (lf 11745419427) (lf 11745419427)) (node (lf 12618104419007622332438) (lf 17181892736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523849851) (lf 864776899690758172))) (node (node (node (lf 1597603) (lf 1144009972192886830) (lf 1597603) (lf 1597603)) (node (lf 8120639529) (lf 9371909845535072895004) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 84671791153178) (lf 69825364418591) (lf 69825364418591)) (lf 141304358904001)) (node (node (lf 7600842271574581174410) (lf 1026930679290298440) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 141300197728441) (lf 9150593962542034059310) (lf 141300197728441) (lf 141300197728441)) (node (lf 1108016365720846502) (lf 14765293660) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244369)) (node (node (lf 52228882915343) (lf 1144040758518464614) (lf 52228882915343) (lf 52228882915343)) (node (lf 15906480269) (lf 1144052859924365436) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 1071964470836248644) (lf 2007219) (lf 2007219)) (lf 109964250185800)) (node (node (lf 483375) (lf 1135017066924834888) (lf 483375) (lf 483375)) (node (lf 16711950549) (lf 135802840023108) (lf 16711950549) (lf 16711950549)) (lf 1711438235534573684) (lf 1144000076588236828))) (node (node (node (lf 9597689991) (lf 131953476067380) (lf 9597689991) (lf 9597689991)) (node (lf 138001394393243) (lf 8412471989217083588638) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 15838838854) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 5838675991) (lf 1026937276360065108) (lf 5838675991) (lf 5838675991)) (node (lf 11953868501719538221060) (lf 1080987068756918336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 15839297604) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 6509813785) (lf 756690508969213980) (lf 6509813785) (lf 6509813785)) (node (lf 1513262256791076936) (lf 107761535737924) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566549) (lf 129757136781382) (lf 8389566549) (lf 8389566549)) (lf 878287699444989976)) (node (node (lf 1071961176664227982) (lf 1117018061578109028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 9396355080) (lf 6376104027) (lf 6376104027)) (lf 141304224522429) (lf 1026927928028200990))) (node (node (node (lf 84122371432581) (lf 1035930178205564986) (lf 84122371432581) (lf 84122371432581)) (node (lf 9298023808194401697948) (lf 8265042157312772997160) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 11007016974) (lf 6913040483) (lf 6913040483)) (lf 3408153)) (node (node (lf 101165338640520) (lf 131955757768790) (lf 101165338640520) (lf 101165338640520)) (node (lf 5436416071) (lf 9371954905720602493000) (lf 5436416071) (lf 5436416071)) (node (lf 1135037413930598604) (lf 130856648556636) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506553)) (node (node (lf 125906229469349) (lf 1144001176435408926) (lf 125906229469349) (lf 125906229469349)) (node (lf 64327672045637) (lf 98417297702926) (lf 64327672045637) (lf 64327672045637)) (lf 1040503) (lf 1035911486507892760)) (node (node (lf 1387172460663054386) (lf 1144046256949018648) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16846119067) (lf 130851011411976) (lf 16846119067) (lf 16846119067)) (lf 141304358985967) (lf 878307491728326696)))) (node (node (node (node (lf 1204357) (lf 1144021519011135528) (lf 1204357) (lf 1204357)) (node (lf 2023615) (lf 1080969474154692636) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 10335911962) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590849)) (node (node (lf 918820095354028164) (lf 1116998270033264704) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819325087) (lf 1144046258022760488) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820014244) (lf 8781650056275731136526) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3350935)) (node (node (lf 120956816408716) (lf 131956697292900) (lf 120956816408716) (lf 120956816408716)) (node (lf 1695883) (lf 9298276029010826690656) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 990899681167638596) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 86871083409438)) (node (node (lf 8486285992611741450374) (lf 900825488254632000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14967038103) (lf 12013830214) (lf 14967038103) (lf 14967038103)) (lf 8523833403) (lf 954870333855924252))) (node (node (node (lf 9463472261) (lf 878307492533633076) (lf 9463472261) (lf 9463472261)) (node (lf 12416622745) (lf 9371954881531346681884) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 120957286056028) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751809)) (node (node (lf 79724123619464) (lf 131954818703432) (lf 79724123619464) (lf 79724123619464)) (node (lf 140750441922748) (lf 1135039059170656302) (lf 140750441922748) (lf 140750441922748)) (node (lf 8121016393) (lf 13154877508) (lf 8121016393) (lf 8121016393)) (lf 3375445)) (node (node (lf 122606218076303) (lf 138554572365948) (lf 122606218076303) (lf 122606218076303)) (node (lf 6376005711) (lf 98417297653768) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1071964470836330564) (lf 2056403) (lf 2056403)) (lf 123158389719136)) (node (node (lf 1433647) (lf 1135023663994601556) (lf 1433647) (lf 1433647)) (node (lf 16711852185) (lf 1071964470836232243) (lf 16711852185) (lf 16711852185)) (lf 1711438235534524508) (lf 878297595452440606))) (node (node (node (lf 11208351879) (lf 1144013270727770164) (lf 11208351879) (lf 11208351879)) (node (lf 1126004372998078618) (lf 9371846796239801221150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 15838838864) (lf 70925010329681) (lf 70925010329681)) (lf 3514795)) (node (node (lf 14429659287) (lf 131955624009812) (lf 14429659287) (lf 14429659287)) (node (lf 8412634141899923931268) (lf 9150611986836148224064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846282987) (lf 14764703814) (lf 16846282987) (lf 16846282987)) (lf 3285391)) (node (node (lf 6510092317) (lf 954848892573876252) (lf 6510092317) (lf 6510092317)) (node (lf 184724396580936) (lf 16577036368) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980582645) (lf 1153043558988234822) (lf 16980582645) (lf 16980582645)) (lf 864774700667502616)) (node (node (lf 532521) (lf 138554572406908) (lf 532521) (lf 532521)) (node (lf 6376087579) (lf 78074452492296) (lf 6376087579) (lf 6376087579)) (lf 139104127525053) (lf 1116979578335592478))) (node (node (node (lf 110511187435657) (lf 1144016569262653498) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564735) (lf 9150485872852442087464) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 9530114062) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178785)) (node (node (lf 10404369013426501156891) (lf 1135024766928781398) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 44535120437257) (lf 9371972920119112007752) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538450182222) (lf 90170288816154) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3375485)) (node (node (lf 1026919682362613922) (lf 963862688898400296) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14832804051) (lf 2023588) (lf 14832804051) (lf 14832804051)) (lf 2089207) (lf 1116999920173121560)) (node (node (lf 9002857885867424759972) (lf 8412426952121298173980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398294557) (lf 1071946880395362312) (lf 51133398294557) (lf 51133398294557)) (lf 141304358887615) (lf 954870334661230632)))) (node (node (node (node (lf 1204359) (lf 1008901983371526190) (lf 1204359) (lf 1204359)) (node (lf 1515577) (lf 8486403079600620503068) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 1146950) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14167680481138641207360)) (node (node (lf 1216014783430647814) (lf 1144019867797536832) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 17114325151) (lf 1080966176827719726) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 120956614574106) (lf 7449927751) (lf 7449927751)) (lf 3227973)) (node (node (lf 120958896808076) (lf 1135032463510175844) (lf 120958896808076) (lf 120958896808076)) (node (lf 1794187) (lf 9150621013826612281444) (lf 1794187) (lf 1794187)) (node (lf 17181843692) (lf 130852890460230) (lf 17181843692) (lf 17181843692)) (lf 95667176431662)) (node (node (lf 466985) (lf 1116998270368809024) (lf 466985) (lf 466985)) (node (lf 14430150809) (lf 15839158436) (lf 14430150809) (lf 14430150809)) (lf 16980598971) (lf 1026927927893983260))) (node (node (node (lf 13221601413) (lf 963869285632622644) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 1080990364875931676) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 120958896668764) (lf 140202833862815) (lf 140202833862815)) (lf 141303956250849)) (node (node (lf 9731932296) (lf 1144024265844047944) (lf 9731932296) (lf 9731932296)) (node (lf 565315) (lf 9371846811632964010042) (lf 565315) (lf 565315)) (node (lf 8120999977) (lf 14899707998) (lf 8120999977) (lf 8120999977)) (lf 3408215)) (node (node (lf 999886538786652302) (lf 1135043454868357240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7449731143) (lf 78074721787918) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 8781641078763290329156) (lf 1728691) (lf 1728691)) (lf 16107307147)) (node (node (lf 7449468943) (lf 1144031962760986710) (lf 7449468943) (lf 7449468943)) (node (lf 16711753881) (lf 135804450734150) (lf 16711753881) (lf 16711753881)) (lf 139105067180253) (lf 878307491057238046))) (node (node (node (lf 9740205152082650513412) (lf 900822189384204346) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916399665309) (lf 1117024659587399710) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510321745) (lf 129757137174620) (lf 6510321745) (lf 6510321745)) (lf 3227913)) (node (node (lf 14429708439) (lf 1144030862913814612) (lf 14429708439) (lf 14429708439)) (node (lf 56630687883271) (lf 1080980472223924296) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091621) (lf 17180917830) (lf 139104396091621) (lf 139104396091621)) (lf 3424627)) (node (node (lf 1297089473536032792) (lf 131951865495580) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 14698586323) (lf 130851279847475) (lf 14698586323) (lf 14698586323)) (node (lf 16980549861) (lf 1071977664975962192) (lf 16980549861) (lf 16980549861)) (lf 954846693215076376)) (node (node (lf 483379) (lf 1144052853481914492) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 11006967816) (lf 14967087323) (lf 14967087323)) (lf 9445872513899808129212) (lf 1144021518340046878))) (node (node (node (lf 7379382255801213173892) (lf 954868683447631936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8523358271) (lf 1080987067146305576) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 140747018862606) (lf 130307497681093) (lf 130307497681093)) (lf 3195179)) (node (node (lf 6862900449933387776138) (lf 1026943873429831776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13490487432) (lf 1117024662405972040) (lf 13490487432) (lf 13490487432)) (node (lf 140203907735783) (lf 882808891392950298) (lf 140203907735783) (lf 140203907735783)) (lf 3539325)) (node (node (lf 1026919682362613892) (lf 1144006673993547816) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 16443482325) (lf 2023504) (lf 16443482325) (lf 16443482325)) (lf 8658034805) (lf 1144021517937393688)) (node (node (lf 516119) (lf 6862945485923151052828) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 8117450172732132589576) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099734106302) (lf 1008913530189774888)))) (node (node (node (node (lf 1335435) (lf 131954482987054) (lf 1335435) (lf 1335435)) (node (lf 8120639541) (lf 9371846795140289593372) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1933452) (lf 1826911) (lf 1826911)) (lf 141304358969585)) (node (node (lf 113811198828687) (lf 963880280748900424) (lf 113811198828687) (lf 113811198828687)) (node (lf 532537) (lf 8265042160611307880494) (lf 532537) (lf 532537)) (node (lf 135255904018658) (lf 1540260) (lf 135255904018658) (lf 135255904018658)) (lf 3162443)) (node (node (lf 2080563215) (lf 131956831969382) (lf 2080563215) (lf 2080563215)) (node (lf 15906480325) (lf 1135039062928752742) (lf 15906480325) (lf 15906480325)) (node (lf 2023669) (lf 120958896275526) (lf 2023669) (lf 2023669)) (lf 107214867136570)) (node (node (lf 101166412513444) (lf 1026930675867746376) (lf 101166412513444) (lf 101166412513444)) (node (lf 16711868617) (lf 107756837699635) (lf 16711868617) (lf 16711868617)) (lf 16846250171) (lf 1116978478823964700))) (node (node (node (lf 1543626759) (lf 1026919680415924276) (lf 1543626759) (lf 1543626759)) (node (lf 9150449853405299277976) (lf 1144046257217454108) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194654) (lf 129755526561860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770506747171700960)) (node (node (lf 14161240211) (lf 963886881576763476) (lf 14161240211) (lf 14161240211)) (node (lf 1859779) (lf 1135039059975962682) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 13153910852) (lf 1925227) (lf 1925227)) (lf 3195229)) (node (node (lf 8191210140077751713934) (lf 1144052853146370172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7449731087) (lf 98416626597914) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 15838347334) (lf 8121131109) (lf 8121131109)) (lf 138548129915004)) (node (node (lf 130854635823270) (lf 1117015862554853472) (lf 130854635823270) (lf 130854635823270)) (node (lf 1117010369560772760) (lf 135804450734160) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719069) (lf 954870333990141982))) (node (node (node (lf 92918464454791) (lf 963877535123947578) (lf 92918464454791) (lf 92918464454791)) (node (lf 139101174472885) (lf 7084360464600666636328) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 1071978766501003358) (lf 17248821471) (lf 17248821471)) (lf 3260687)) (node (node (lf 3825410057) (lf 1026938372113596502) (lf 3825410057) (lf 3825410057)) (node (lf 1646665) (lf 8412724213885960978504) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167116) (lf 15972810832) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375481)) (node (node (lf 99517145063587) (lf 963857191340261406) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698569875) (lf 140746884644983) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 8781650099156684619868) (lf 16443547829) (lf 16443547829)) (lf 1008889888743620632)) (node (node (lf 1466515) (lf 9371846792941266337816) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 9127460872) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634747998) (lf 878300894658461736))) (node (node (node (lf 7379454317793767399556) (lf 1008911878976176192) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228243487) (lf 8486529186987256873000) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 103363623043086) (lf 134706081079461) (lf 134706081079461)) (lf 3506485)) (node (node (lf 8043618172539877081226) (lf 131956429316192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1695949) (lf 9372081006510169096264) (lf 1695949) (lf 1695949)) (node (lf 132507191861423) (lf 882790194729222170) (lf 132507191861423) (lf 132507191861423)) (lf 3441023)) (node (node (lf 6912598055) (lf 131953073455150) (lf 6912598055) (lf 6912598055)) (node (lf 1761367) (lf 1933363) (lf 1761367) (lf 1761367)) (lf 16712114361) (lf 783712106397941788)) (node (node (lf 1515687) (lf 8486258964412544385052) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 129751499538440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105473) (lf 1035935127954047016))))) (node (node (node (node (node (lf 286727) (lf 1134999474403246120) (lf 286727) (lf 286727)) (node (lf 1466519) (lf 9150368772665060474908) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 78074721386510) (lf 139103053766813) (lf 139103053766813)) (lf 70927023808577)) (node (node (lf 7526974222789667537028) (lf 1035935129564659776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953575583) (lf 9150620980841263448104) (lf 12953575583) (lf 12953575583)) (node (lf 1062975421309026468) (lf 1071934784022380558) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522871)) (node (node (lf 121508719730843) (lf 1144037459983581280) (lf 121508719730843) (lf 121508719730843)) (node (lf 1695939) (lf 9150612004428334268512) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 15839232164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212585435160)) (node (node (lf 15503515811) (lf 1035930178541109306) (lf 15503515811) (lf 15503515811)) (node (lf 12618104422856248573974) (lf 135800021368858) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615723) (lf 878307490923020316))) (node (node (node (lf 7158066364012550996100) (lf 1144021519413788718) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8120639513) (lf 8412724189696705167388) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 990876589812842522) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358772929)) (node (node (lf 7600842271574514024582) (lf 1035937874786959432) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106115624304824) (lf 9298167915131978907694) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121016421) (lf 14899511390) (lf 8121016421) (lf 8121016421)) (lf 3260753)) (node (node (lf 87421577519247) (lf 1144040762276560998) (lf 87421577519247) (lf 87421577519247)) (node (lf 1062970472097415308) (lf 135799082385416) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 1153029265336877124) (lf 2023651) (lf 2023651)) (lf 116561319952468)) (node (node (lf 876591) (lf 1144024266179592264) (lf 876591) (lf 876591)) (node (lf 15101239449) (lf 990899676335603763) (lf 15101239449) (lf 15101239449)) (lf 14020102025499227619420) (lf 1144021518205829148))) (node (node (node (lf 10134560903) (lf 131954483036212) (lf 10134560903) (lf 10134560903)) (node (lf 1126004373065261234) (lf 1080956280149180446) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 140746884644934) (lf 53332690051153) (lf 53332690051153)) (lf 9482761497348356702400)) (node (node (lf 5838725143) (lf 1035944471856726100) (lf 5838725143) (lf 5838725143)) (node (lf 11953940559313576148996) (lf 9150593972437638709312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726115) (lf 130855037943876) (lf 15906726115) (lf 15906726115)) (lf 3342687)) (node (node (lf 6510092319) (lf 783712106733486108) (lf 6510092319) (lf 6510092319)) (node (lf 1513262256791076936) (lf 135802840514628) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566517) (lf 1071977664975962182) (lf 8389566517) (lf 8389566517)) (lf 756688309610414104)) (node (node (lf 385065) (lf 131956831551590) (lf 385065) (lf 385065)) (node (lf 6241869907) (lf 76974941405192) (lf 6241869907) (lf 6241869907)) (lf 139104664527069) (lf 1035914785042776094))) (node (node (node (lf 92919001325701) (lf 131954483085370) (lf 92919001325701) (lf 92919001325701)) (node (lf 1135012671898730652) (lf 8412616109902717845544) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7181475939) (lf 12617629710) (lf 7181475939) (lf 7181475939)) (lf 3490073)) (node (node (lf 1269787) (lf 131955758227542) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 8486529204579442917448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135039063399366860) (lf 140752253354076) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539321)) (node (node (lf 125905424130181) (lf 837761899331797032) (lf 125905424130181) (lf 125905424130181)) (node (lf 12544308438262509879364) (lf 98415820718094) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 974951) (lf 1035935126880305176)) (node (node (lf 103916265447589) (lf 7379409283991684235292) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 140746616209416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358985951) (lf 900812293779554344)))) (node (node (node (node (lf 1335429) (lf 878307492130979886) (lf 1335429) (lf 1335429)) (node (lf 1368215) (lf 7822320292945868685340) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 1343628) (lf 139103053717661) (lf 139103053717661)) (lf 70926889394241)) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 17114325179) (lf 9298275998224501112872) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 11007115290) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 120958896808090) (lf 131956697751652) (lf 120958896808090) (lf 120958896808090)) (node (lf 1794243) (lf 9372063005305799114848) (lf 1794243) (lf 1794243)) (node (lf 141303419363565) (lf 129755526758468) (lf 141303419363565) (lf 141303419363565)) (lf 107212988088350)) (node (node (lf 1384489) (lf 1008911879311720512) (lf 1384489) (lf 1384489)) (node (lf 1108007568553951382) (lf 16577232976) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114833147) (lf 963877533110681628))) (node (node (node (lf 11074084997) (lf 900818890849321012) (lf 11074084997) (lf 11074084997)) (node (lf 16711622837) (lf 8486529180390187106332) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 15839035532) (lf 140202833862871) (lf 140202833862871)) (lf 141304224686305)) (node (node (lf 79724123619464) (lf 1117002671837872200) (lf 79724123619464) (lf 79724123619464)) (node (lf 140750441922744) (lf 9298276001523035996206) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121016361) (lf 1540166) (lf 8121016361) (lf 8121016361)) (lf 3391829)) (node (node (lf 122606218043535) (lf 138554572824700) (lf 122606218043535) (lf 122606218043535)) (node (lf 7449747535) (lf 135798813409288) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 1153029265336959044) (lf 2056371) (lf 2056371)) (lf 125353990381668)) (node (node (lf 385039) (lf 1144030863249358932) (lf 385039) (lf 385039)) (node (lf 16711950537) (lf 1112519962998456388) (lf 16711950537) (lf 16711950537)) (lf 141304224768237) (lf 837756401438113822))) (node (node (node (lf 747680011046158471) (lf 1144021519816441908) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 106115557187765) (lf 9150539910550412492830) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338129) (lf 130851279847504) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 10671546515) (lf 1117009268907638868) (lf 10671546515) (lf 10671546515)) (node (lf 8412670170696942895236) (lf 9298276011418640646208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873125) (lf 14898937926) (lf 132507057873125) (lf 132507057873125)) (lf 3309935)) (node (node (lf 6510092313) (lf 1008892088102420508) (lf 6510092313) (lf 6510092313)) (node (lf 5839167571) (lf 120958292688988) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 140753327095878) (lf 16712114405) (lf 16712114405)) (lf 878307490654584856)) (node (node (lf 167130062766120) (lf 139654084034686) (lf 167130062766120) (lf 167130062766120)) (node (lf 6107586587) (lf 639585919246123016) (lf 6107586587) (lf 6107586587)) (lf 9445872513900345131228) (lf 1116999920575774750))) (node (node (node (lf 110512261177481) (lf 1144021520219095098) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362592315) (lf 9371846801737359360040) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 120955809267726) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 10404369013426366930962) (lf 1144031962425442390) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4899512329) (lf 1080990367828721736) (lf 4899512329) (lf 4899512329)) (node (lf 13503516619794991923246) (lf 999889287565262874) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 1008898685172187176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14295916741) (lf 13154803780) (lf 14295916741) (lf 14295916741)) (lf 2023655) (lf 1134990678310223896)) (node (node (lf 1098981675520925874) (lf 9150296715071022415900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 990895281242079240) (lf 68725718605853) (lf 68725718605853)) (lf 140204578824415) (lf 963862688562855976)))) (node (node (node (node (lf 1335431) (lf 1008913530592428078) (lf 1335431) (lf 1335431)) (node (lf 4362543157) (lf 1080973872201269276) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 1146960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304359002361)) (node (node (lf 1216014783430770703) (lf 1144021520621748288) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 15838953498) (lf 7449927719) (lf 7449927719)) (lf 3162439)) (node (node (lf 1302559) (lf 1144039659006836836) (lf 1302559) (lf 1302559)) (node (lf 1925259) (lf 1117024664285020260) (lf 1925259) (lf 1925259)) (node (lf 1007733) (lf 107764756561988) (lf 1007733) (lf 1007733)) (lf 107214061830190)) (node (node (lf 335881) (lf 1135012668878323776) (lf 335881) (lf 335881)) (node (lf 15101255881) (lf 16577822884) (lf 15101255881) (lf 15101255881)) (lf 17114816747) (lf 1035913685531148316))) (node (node (node (lf 13221798021) (lf 963877534721294388) (lf 13221798021) (lf 13221798021)) (node (lf 12416524441) (lf 9150620974244193681436) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 130854501318766) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250817)) (node (node (lf 1812127763) (lf 1144024264971190339) (lf 1812127763) (lf 1812127763)) (node (lf 581699) (lf 1080980471284400186) (lf 581699) (lf 581699)) (node (lf 6778593321) (lf 1933500) (lf 6778593321) (lf 6778593321)) (lf 3490135)) (node (node (lf 999903581552459926) (lf 1135043458626453624) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302181903) (lf 1146931) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 8781650085962545086532) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16107724944)) (node (node (lf 131403384938639) (lf 1026943870007279712) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867253227720) (lf 135804584968262) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221) (lf 900806796221415454))) (node (node (node (lf 9740205152083657170950) (lf 900827140340645946) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 139100906021045) (lf 1135039058096914462) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838173) (lf 1071977666989375580) (lf 8657838173) (lf 8657838173)) (lf 3326217)) (node (node (lf 14429642887) (lf 1144030866671910996) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 9298113886230101524552) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057823949) (lf 14764703824) (lf 132507057823949) (lf 132507057823949)) (lf 3506547)) (node (node (lf 811043) (lf 1116978479159509020) (lf 811043) (lf 811043)) (node (lf 14295916691) (lf 130851279921262) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 1153042459476590672) (lf 16980549845) (lf 16980549845)) (lf 954870333587488792)) (node (node (lf 1482931) (lf 1080956279746527256) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 12617580552) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884) (lf 783718703467708456))) (node (node (node (lf 7379454313395251101828) (lf 954870336271843392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228341807) (lf 9150593959243499175976) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 738675010813771790) (lf 130307497681061) (lf 130307497681061)) (lf 3309873)) (node (node (lf 8043492070650799079562) (lf 1035951068926492768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 745551) (lf 1135039060915486792) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 103364428349466) (lf 132507192058031) (lf 132507192058031)) (lf 3359103)) (node (node (lf 1368103) (lf 837765197866680366) (lf 1368103) (lf 1368103)) (node (lf 16443416773) (lf 14764703795) (lf 16443416773) (lf 16443416773)) (lf 8658034745) (lf 878288799225069596)) (node (node (lf 93696104730989123072213014) (lf 7379454319987958022172) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 74772159971336) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099733975230) (lf 1026913083346157608)))) (node (node (node (node (lf 1597579) (lf 1116988374428614702) (lf 1597579) (lf 1597579)) (node (lf 4362543145) (lf 1080980469271134236) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 15973056622) (lf 69825498701911) (lf 69825498701911)) (lf 141304358969569)) (node (node (lf 6420178585566483398790) (lf 963880284506996808) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8657575993) (lf 1080973873409228846) (lf 8657575993) (lf 8657575993)) (node (lf 1108016365720846502) (lf 13154680900) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195211)) (node (node (lf 4228112399) (lf 1117019164512288870) (lf 4228112399) (lf 4228112399)) (node (lf 13758931085) (lf 1144046262183510118) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 107757508804676) (lf 2056437) (lf 2056437)) (lf 105562781081664)) (node (node (lf 92919873962120) (lf 1035937875122503752) (lf 92919873962120) (lf 92919873962120)) (node (lf 14430052505) (lf 107764152582212) (lf 14430052505) (lf 14430052505)) (lf 9372081034554964132026) (lf 1116999920441557020))) (node (node (node (lf 4764852231) (lf 1026927929504596020) (lf 4764852231) (lf 4764852231)) (node (lf 4228341787) (lf 9298275991627431346204) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161129118) (lf 1071964472849842244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171700928)) (node (node (lf 945853788618670227) (lf 1008922874092453972) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 13153992772) (lf 909419) (lf 909419)) (lf 3277149)) (node (node (lf 2080612377) (lf 1144052856904466556) (lf 2080612377) (lf 2080612377)) (node (lf 16040845519) (lf 135800021942298) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 130849266335814) (lf 8121131093) (lf 8121131093)) (lf 138551552508028)) (node (node (lf 130853629116558) (lf 1135030261064368224) (lf 130853629116558) (lf 130853629116558)) (node (lf 1117015867253129368) (lf 140754065293392) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719037) (lf 963857191004717086))) (node (node (node (lf 92919001325703) (lf 1008908580441292858) (lf 92919001325703) (lf 92919001325703)) (node (lf 139101174472861) (lf 1080966176425066536) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 130857722544238) (lf 17248821469) (lf 17248821469)) (lf 3293455)) (node (node (lf 1261038683667218440) (lf 1026938375871692886) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 44535120453701) (lf 1080987069293789256) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399416036) (lf 17180917840) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408249)) (node (node (lf 125905424130211) (lf 1008893187614048286) (lf 125905424130211) (lf 125905424130211)) (node (lf 8043744303020015894674) (lf 9529876494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 9445732885811436437596) (lf 16443416757) (lf 16443416757)) (lf 1008913529116033048)) (node (node (lf 1482805) (lf 1080987066072563736) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 120955406614536) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966) (lf 837761898996252712))) (node (node (node (lf 1155211) (lf 1008913531800387648) (lf 1155211) (lf 1155211)) (node (lf 8523341871) (lf 1080989266169593896) (lf 8523341871) (lf 8523341871)) (node (lf 130307497435301) (lf 1071960074937548814) (lf 130307497435301) (lf 130307497435301)) (lf 3522869)) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 1679555) (lf 1080990368634028116) (lf 1679555) (lf 1679555)) (node (lf 140203773452495) (lf 1062957274534281242) (lf 140203773452495) (lf 140203773452495)) (lf 3506559)) (node (node (lf 11745435815) (lf 900818891184865332) (lf 11745435815) (lf 11745435815)) (node (lf 52232641470535) (lf 1933431) (lf 52232641470535) (lf 52232641470535)) (lf 17249018041) (lf 878300893853155356)) (node (node (lf 1515671) (lf 1080956280014962716) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 8191345235418162102280) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841401) (lf 131952670761000))))))
set_option maxRecDepth 524288 in
private def p23501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d723a5c12506fa0c5434083a9075e08ec11a81ff03f61f6c10c856b061a020c04087610e961d7649a875d0c121dcc3ddc58f1b5617da3a5c2190e9603140e9854b01be1994325867b03c51d862b4887510fa1d341a7854b018a037c33186650ca2192c35986af1ade11241b447518f6e1992340c23b046a07f40fd856b0fb61a041d287510ec212c43dd8885102612dc44047bb83fa1fac3dd87fb102623dc3048924902711a425047fb896e245c30488f28fd7246c2508469096e24323ddc1fd0f76053c47b47bb89ea128a3b0c871029e22823a8c74d126a1d743a886090ed21dcc2c785f509ea12c43b246818026002c11d80790fb61a043b047b78de219ea3b0c08100fe36b2340c00b060a007c16586808eb3166c2fb474b83fe07ec0418081028604cc3dd468190aa36c439141938432074c0c987ea8383194434081f6824b15ac3ed8305003e004c00581c10b0208ec09283a507320ebc1658759113a04f603c8854824b15ac0e08581047608d4092839d0e9504962b581c10b02049411d823503f61f6c009800b00f204f41c9887911b22274307860911d62394477858f0bea13d425888e0827b15ac2c0823b060a007c00582cb027a1d7442a88a0827b15ac2c0823b077208d40ff81fb027a002c182801f059615ac2c0823b046a1d843a6885510e11d860058305003e0b2c2b5858103f618243b0823b0ff612c43a8476181861d8442a88b48ec3163c2fa85f7086e1edc3e484b109ea1f1a09ec315060a020c04089350822030c3b0881311221f44304813d086e24f2409c60f07e2204c438476191a2183c43a47559096183c41541c1803a154c005854f02e215442a687db062a0c140098755073a0e641d08079082207043b088c3096e2262409c05317bd1d864098761096e1d42409cca517aa0fc402988b08fef1dcc300876e8fdf007400985f50bee13ec27a838d1b4d1d562a7854d0a3e15ac3ed88dd11d61d5446c860f0c0221e447288ef051212ac2fa84f511c11d562a7801d0aa6002c0b8801307660ebc3ac8079113a014c5ea4125846a08ec0928393074a1d2e43c8759029e2362092c74b047608d40928755117621d41cc814f117d1d2e117823b046a1d2c41588350732053c41c4125801608ec11a87db002604942b387fb0fde0e7403c819716551fbe0ff81fb0106020443c814302661efa092c23503fa07ec3ed8081024a1fdc43c885b0fde05e440981c509ee23923fbc7db024a002c117857d046a0c1400f801d073a0b2c3fb8871096e2204234880382d612223fbc7db024a07f42b588a70a561282092c7f7047607fc0fd80830102200c09e8124914f07ec0fc8083049a0e643ed87f70ff607f4040814f10be1fbc47d8179102a13dc0e247fb847608d40fd856b0e9a1d943ac83990eba24d430487690ee6163c27a85f48fef05ec3fb87ef0ff6216e0fd81f90106216c126859b0b2a23bc30188ea824b004c005876511c21f1c1ce8079114e014c0924803801608ec182801f0026200c3b288e1073a01e416588a710ab014c5ec82e117b5200e0bd87f70fde1fec0ff81fb03f20c5418680830102216c126859b0266110a3fdc1fb03f2020c1ce83990962228442a8609049a166c45a47f7846a21e41ce84b110e11fbe2a581d3042a09bc3f5c1f70d02194433c81e28fb7200c2b58db90fe61f6c3f18d9f0a9a160411d814f0e8d1f6e6dc87f30ffe15ac041801d002608d42c0851f0a4a14e42a7854d0aa2154c3fb88070fd61f6c30081d310160a242fb85f5049a107427d84f50fbe1fec0c685890ace119410980c1071a1fbc1a78d791add36e6009800b1b7136ee0c484f7094536e61d983af0e2201e46d84db78a9a1602436c2890b1e032606485f6904b20940d2886c9b6b097c0884db38b1e14da6d8c08100fe02b2064c315061a020c040801f003a004c005843b019204ca6d7c55d03e136b60568704979b020c03f810c824b020c0408bcd17c204945e941c1860a002c00f82cd0eba22fc47988a1058207026d5c133087536a606c82129b4f06341094da5820230626d1c07f1789199e32686669b4307642b6859b0a6d07b60eb81ec83e3075c0f84d9f900e1f8c30787f2926b1d743b7860f0e99223649a89390c0622326cec08100fe02c26cdc6f90d652fae2c785f48383014c5f541bf837e08240e04a5d82b206322ebc3db01ed07ae0eb81ea8bab175c28f85d4849707642ca824a891b088c10e8a5c890f15bc0c3846b093d0ac6243852109190ab615881fb055936662ad84829b2f189c14485f68d9708dc0d046498c921b2a6cac07f064a00cc04446958db61a526c9c20905510e1e2b483869acf00d46b34d9180fe00d418f80889b1f24e447f8609111936360ee80cf1ad9068e0c184a2833f067c0fe81a28193032c064843b062a009a6c5c081014536260c48469093d1f9e3f384af114d35fe1748d7e8d7f1b3435f4d87898a0c626c2c3dd0a6d19d637586749b0706cc04a4d8187c20c626bfc03b00a935f611982ae9af70e0c6bcc51b0d6a35de37886d28d2f1ba434b4d7583ee19e437c86809ae700fc04a46598dd219626b8c3f10a8a169a6b7c34f070535b62b78183042535ae1a180a69ad3057c0b380269acf0c7c16644a5831212926b2cb1b09562a226b1c4a915e935861c780cd0781276610b822113b1) (ReplayFast.packedGroup 6 0x1d5600e800b02de07c2382c7050192168c3aa86810f22182c3d04755979a1c1606485a30fb6210414481d104660c54182841106e60dd43aa82aa8b47074406483b10b461c1233fc28f10b5193e327867e8be715b42c785f28e0b36c438287108f4b050438f470589721c8a326c07f1836020c04081210236318a13bc6f10d5d0746064882b03a209dc32686070bfe224440387050f4a1e8418a830508321a023d2c083010201fc00e800b021a1ea422d813502d61f44647811918c91936405893d0c1a22543268083010201fc00e800b0f4a04343d4845b026a05ac3e98c650242329a3d2c315060a106434087a48f53020c03f825b02151e5e40180de8e0b0e8c25c88b084ef09dc040807f01621c1213bc2770f2e0144415874d0106020403f87a90f5e116c0568135027e1c323d7c82b04ee1d343cb86810f530144040807f015a1c220f1c1d303c51d36206874c8f2f020403f80130016368c05880728ee7075c12e82290ecb15640f7474d810601fc6da471b8ade204a326c3a30c9909de0e8882b04ee0322326c4b9116909de13b808300fe043432686810f09193603f8083021a181c3b981490f4909de041808108b6103409a82770c0e1dcc0a187d284ef020c04081350f0a1d3409f87b283a30324415871b10f2074441c858f0ada09dc22d840d0be613d432687650f8e050c09f87848e8f12bc3cb464d8c9a1d1a13bc2770a2617c4230427783a220e42c7856d10b617d42fb84f509f610742178899044e1efc326827703aa21440a187ae8c9b1f8c0a187a883a320e42c78289107a216c0e887d70fbd07462b68d97085e20f4144885b083a17d427a88990f7e089c13b81d103a61fbc114882e84ef158c257881910ca23840bc827703ee1a1432686b71ade12e446383a30fcd1dbe37c86dc8e371c6c3b748998e8e1d9625787648f8f12bc3e3487d869e0da243ccd9d0e691dbe064876f125a1834444476f905621e43b78891028620e43e84879819218343f184af110a13d428948758e7a183438f471b9b3a1cd438d8d9d107a1c52438c2af03fa06ea38dcd9d0e352116086884490db12e4455471b8512216c0d2871a9073020c040843502691fbe2b6801b002617d42fb87ef107210d46d4485b810621560ec859b0499211634087988f7f031406187be9057032441587fb108a213644a8611120d2116064882b109a1fcc42288fa8dc31b8c370484d81921f6c2c786111112212e3f1856d095e12d44428881106b13d4234849f041217d2415c0c9106a2104415822903c921162b684af096a23dc47984f508d21272420c841120e17fc48148418c16181449e483d81021fda41cc01d002613d427d818c90570074005882a906b0ab400e800b04ba20ae0b5882a905f12bc420482b80fe303a40ac1a51029200e33386e483e7075c0f947fb8c0a181c43e47f789f606fa3ebc1a50fad1d5618a8305082e1f6c3fb825b0ea91fde3f9860b100d1fae3db86de8fb71f6c481860d10f91f6e305861111211d5625784b50fb6182c479875511ed1f6e4898755124104e6041807f021504d609a820b02711d5623487548f7715b44364769834a207a3aac01d0016200a2e7c55509aa120c29585ce8e9715642e940c98192020403f80b10e711a06041807f0ca3369460645a38016004c6ce8076853711a424141e18452157c092c1d703dd03263ed856b0192064c09283a90aa20e944178581107207f411a84b11056210430484a3108a13d4426412583260324092837d0ad61f6c18a830d010602040f088390536153c2c081fb03fe08d441587550c121eec426429b832620e41be801f00360c541af856b062e007441e829b0b0207e40fd823510561d543048845109a163c29b85f509ea11b214dc56b0a3e15343aa884b0c02211442682890bea13d4255884083c3064c1d7882f096221040ef84b71079077e2b5854f102607f42c041938ad6154c1178580819315ac3ed801d0026002c0ef86810b02153c0b880c907660ebc03c819717a9032600e81df001615ac34085810a9e05c42a8854d0a72147c3ed81250326078406488d11186180446588d5051217d427a84ab118d03263ed81250ad61a042c085390a9e15342a8801d03be002c0b881e10326147c06489130c02245c0f2c289055d0326182831508220df42b584b703ca0ed44588601116a0a2406441e5843207943fb82890bea1da425584f50ec907960e98569018a07946528679089219443f541e1860a0c54208801f00160b4410c81d30ad222fc4798903069e07946528c9f0cf2168c23886d0832708640e985690e961fec47981e10cf6192c33284b711420ed449a80c501be0a6c0c947fb8e96183c489814f126a0ed425b88b08ebb1bc4332474b860a0c54208887510fa22441f88ca48d031f6c092856906fa15ac18a830d010602040fc81fb03fe08d42be823b0d020ebc1d4874b0eba21d443e874d0a9603143fd8851106a22543dd88750a9621f418a83050106104444883f1192a08fc0c948358ad209ec0c947fb810609342ca859b1122180444a475d86fa007c00d831506be07fc0fd81f90ad21d74062814f117e152c41a852b0ff6217c2ca8da11206180c48347fb8a9615a43fd48358106093442f87fb84de064a368c6510da2146a3f5c6b31add1d866cd86628ebb0c5418680830102)) (q (ReplayFast.packedGroup 6 0x1a7e36b851a8d3b1b5428d43d38d760f4a17dc69f05f51a1634e82fa83ef1a140fb46838d0607da455c3371ae50b3601882cc888301fc220464b8ade192a453c56d17d522862b78dba8e0b189438245d78106175a246c225091922762b78d88834715bc0d140f9810603e207ac08301e903ee04180fa81fb020c07e409f8102027a446c0811ad5029e04080a6849b088c4ec41d983b209322fdc56d0bf517d62b685f481ef020c07b435f85760d7a045c07f0115023603f808c810b01fc04242cb85720b2a2fcc56d0bf102fe0ee80be894315bc25044a58ade129224ec56f0939127e2b7849e894715bc251446d857a11b2168c2b905a10b3e15c82ce859b0ae416640a581020292050c0810141022603f8088810f01fc043438f8ae20e3a3f1c2b91119028e1a180a28a5314a43f148998c52168a064c5fd0191225615c8d6691231a4c329488d806e0c6c1bc848105a121c61ec88708d9f1b14367488986360ae41b982d0910b00c418d82b906e60bcc1654047808e012410946578d1a195a440c2e5069101f6173834880f701ec004807c82eb07dc28d8d770d0505b60ba800f02d9028e040804d036e028a43cc127042521c61eb8536902b205419983351ab11a1e0fb868f0d0d19ae375866a90db308c0808c3490d30aec18c4865857200dc166485f90fe225c302888e90b716642fb4851951e29e43028a90909b17b40dc8508909726644c786051329211622b83fa849307641244841832e35fa41eccaf065632c2369c6d30a3520e600b816e906b0fe402cc6bd0d45015e02c800100ad20be321863d046a0a9a415c17f0379091e0ec8246904b01140548d8a8fff17ac3ff481f808a00b405480768ce71a3433944cb899a132c29b4819857200c417982cc902b1d7469f83391a751d76197832d1a951abe3ae86ae9027008c18c480b8be210fa403c5570a6d200e15e85368d9b08cc15346718d9a19c235ec6eb0d791ffe22e843e8ff7011405a47f380fe011405480a08fdf15c42b684428fcf15c42b684388fc70814299849e8fbf11646af45b38b6616fc29b47db837614323ebc2ff060a1f4e0ee81db004d19de36286768037006c006832501191f4622a834c88830c7c046443d88820c2421e47cd86160c4c21d44f389f213cc18c47598ada0a3c3ac45f78ada17da0f7c1d7045a07ba3e4c88d0f9222442ff88948f93181c306893c8f8f21d439c47bf8d261a8a32ac6db0ca91eee39c860b0e551d063a0873c8e13367438441118bfa04423d9c5510f411ebe1448625055d1e961cd84428e831ce42ff87408f3302043c0c28510e11da60fe82ae8487075407482428df3075412140ab80d602aa37bc6f90ded1d3610582ae8d271bac349471f8d321b6c32d470d8d821ba435046898df21a220a0c17f037607ec0ce411182820444041808100fe1c7c22d840d026a02c43a6870d0e111d3615685cd0a291c363d2870c8e3f36745e684848cf71df40d287808c9b1c7c39c86070e81192e0c184a082830444325888901060204326845b081a04d40a087988c9b020c03f8844828305043e4464b8e9a1e6404180810d02116c09a864d0f91079614281e4890b1a04384424b8c9619ec0f141c58ada10bc2fb820b071d044606481c50222168c2424111838a032411881110aaa1dbc494824b062e0c34040856d05122fac0f285070306204a0f2c17f0375044608881c50192002c12e801d02e608c40f2819c8ecb15ac6db41e5862e0c34104821102fe060c2838beb049636dc49441c58222071412e80c904620074005851509aa05cc0ce8209055d07160e2820903f61d920e2c0c90b4607942c7856d0bea03242d181e509ea07143b4878589aa14523b4c7690c22220425388848ed323cc25388f68ecb03240e28111003a002c0ce85150b9a13540b982610d021e443088784838b03242d180810ed207940e2881f0cfe06943b247a986da14da3b4c0c90b460444118825310d20abc1428768838b0a4c27d817f03891d9643488510c22217a088c0c90222075c11587648223032408885a38ad608e46db45818526141a242c8fb125218444444139841207ec0d04111819212143828111062a0c1409c84130d021e443c286110f39121615681e58f52363a088c08300fe07942078110849723ec302893083cb155c041824b0192007400584850b46163c2e8858103ca24a22c0c56d0b01168e06485a31b1e1e862b58581847216022d1c0c90462168c3b7c56b0b01168e1188315061a020c47f88690f3a24e415482870f9a10fc21180e919f112160648557090a08c4041824b0b46163c3b7885f05520a1440a476f8462181415482851049168e2ab84850ba21dbc00e800b0b4618140f289308b47007400585a28edf0324382c2310d670a2415444858f52163c2e8801d001612142d1c1e511f5121600e800b0c2222240f2c4d502e632720e8c76f0d65032606484850c22181438285a303a2020403f87af0f66079440584b9095e12d445a8925122e11a42aa84d509060bcc05687a08f671ffc498886d073e1eea0f2c23303c91ebe3d787a8890b1c142d180c9003a002c3f988fb0f6612bc25a88f711e611a42aa84d502d612123d9c7050ee603242d187f30e0a1ea42c788fb0ada12bc25a88f7106a23ca3d7c8890b1e212a3d4c7fb10991e8639586050e81) (q (ReplayFast.packedGroup 6 0x9a359c2350c421aca6dbc54f0f41025e04b8428907306bc41c4ac1805e079c0cd816a907336dc36d46c7821223fa2e5c105011903ae2e58536816f02dc06180ea8d370a84342c1af000919be01980888cdb0c44286405580760b9c02a807c83d708b40f5405980b20fea330c4190746105a08ec311004d024e3428344807b00f408e80928caf18245604469801220e219ac3350d3638b217bc4690939025e3638661012500e619880390692015632b805481230c8c0828e12800b04640a8866f0cda19ac32c809701220bdc00280ea9c7b06640ac816a9c7711f423b85369c73111c71bc32d069536ae1808daa9c6b08740f14aab83aa09e4343481380561a8c35086a50d261a5c32a8aab058d091604183e5048a204a6e9c3371ba538ce23e847710e138c60b7816d02b607a429b4e2f864a022a6ecc3cb020203aa405c02d063e202a6eac8251ac237526e9c6970cb200fc6e9809306fa3762268c3210626134420c4e2d80760b6a714ce2919b938ae6ba8a689c530cac6694e278b86137a712c3d51b2f0c846cb4e23818e1b222eec5850bb9388610e85789c3f083c0d04e1d80d608dc0724e1b88b20d32168c03505a1386637183b69c2f01b405a4e15850e3852353c6a7068d119623281749c2b08cc155495192ae254425a89449027204c07d4e13805a021a708c2ed068d383e3f581e29c1b0c6c1684e0b866e374a704c2eb0691267e253899e9c0f14fc2bc4e05886a0a542fc4e03864604240464e01806e0b426ffc421123537f616387bf068d025619880949bcf00ac5c54bf397e2379c5f94dfb8a1e37026fcc0d1004d37de18983091beb15bc2b6850c9be7157c0f84df18b0a29b42d38def8d8a1bea6f6c64f0a3537ae20f86c89bd30cc404b4de785de0ba468f4bf185d60b941788bf09bbb0cc41a44ddb9bba376a6f2c64f0de928d62578a34957312bc55c4de38d121bb26f0c32b0691377e2b7856d0a0537766ee8a89096e2c5a6eec4b9096629fa6edca6b15d212d457a4dd9822e10ea6ebc3c5065a0bea20dc03f05b5105620a83010835375603a807702fe2a3a6e9c03f05b1374601d82d89b9f1efc1624dcd868620923a8c1e30ea2037a273c19302d5137e26f830309cd129627b84a49b9705fc0ce4dc987c203e20c2c0270fa6061410945918b22164c18c4dc7813204ea6e2c27f0bbd2bc6004801702e52bae2c686f895cf15141fb85a694db16142ef4a698a8a08840f14a6784c207ba386c70d14da29a42538a668e1b1c3425a84af15cd1c3657884ab15d5109e19683450e1a109a6e1c3310692369404a4dc1898a138a6dfc58f0bed36f61ea8dbb867e0c626dcc32f069136de6d288aa9b6b111c1a24db180761d746d6cd8900f9365e22f8d968f9b1f3421c82950be936ae18984e09b4f0e3406c48ef89ce13842c888ee86f31324263837906e30dc429b4da58cc21aaa342c6850d41368e22a83468caf195c3554d9f8bd610f2555caab05b5365e2e084109b1f22c42704d898d321a926c1c05907fd36061a0843a9aff0f2c17d4aab895635fa52dca5b09722aaa6bcc3e1027535de26285089ae7168427242498b2a09226b7c12f014135ae23485369acf0f7c1ee84749ac700fc19b80929ac31fcc14888249abf0d0409887f2836706cc04b4d4b867a360a67cc20f0379308e2cd828f0be92fae4cd89b105a626e223dc6c50b4911d623a847b0a6d2f3627786cf0cbd2a4622d8410951f038c070821286730ce434249d98fd212d4457493d836e06e41094939825e04c4109459d863203ec2ce8246926b0584013493182360f34075492d88be1042494c34301412496025804d042521e601b830107ca0f8c23c82d087a304ac43c43cf879e0f441b489218d621a7a48dc34f07060da413b86b4922f19644864913805e02c403a490d86760484049490787120d7a40ac4c50106205211fc23f048205d2481c32511ff00cc04648fb82ba009a47bc335092a0b5a479c4c911df131c29b48eb82d605bc23e812491cb005c03948e189662802361c2fb0d85237615c831d0631236625f82fa90cb0c7443248d5804205ba432c47f10c9234619b8495036a1c7e16d871f1155104e190847d08ee104a465c3e30a6d21a62e385b510e221a429b441390e2105c20985b50f51222601b847f1111231e01b847f05a1230e147859b0bf522fe234849e9177185c2e9475d866a1d7245ac2fd061613821fec5a107f922c626484c711230dbc1bb853691030c7423d84e50aae0b42069c4e5081e0b42067c0cf01a6009a426c55b06f5205619f8d8090170bcc165448191220b1a23cc479090214da3aec49505b51a6e27786cf0d351d561a180a48e07166c14782468de306cc45546ef800a024a375c1af11551ba60d780948dc715c46b046db8656220203ec32b00f91b6611487548daf0d0c42646d5867e202a162c2b505890b0e15a82c2858f0ad416343838ad20e0a364c5691add15e62b18578870b15a41c245e18aca17822eec5650bb9178e2b285e28bbf15942ef42d7856e0b5a16dc2b705b51a762538d6285b30adc16c468f902a0cac3ae468b8d1e1a2a334c68f0cd11a36371869c8cc31a3433042fb8dd60bea35bc6c90d6d1ac636486b08da71bc436946c58de21bba360c6c50e051a6636d86988d0b1ba434246bb8dd21b0228dc6d90a35) (ReplayFast.packedGroup 6 0x3b5a76cc033040a07e40ed81d7034205aa76ac20503f2076c0eb8ed5063e00d45b5866f02d601740d04055832e0152769c0351da53b5e24181729dab01fc15c80350fa53b4e0ed81d708fe05ca768c5eb08ba190a767c5471cad3b36130816c890f157429b41a383460bdc243816e96fb0c2420c47cd845a2df2185c30b08b60e243e64d8187c204b46c043ff8b420ffa2dcc3210b71211666f85a1108937866ca8cc48ebb37846c4875c99d30bac6744b3f85d60b84665404b8682012a59ecb3f167a084a73ec2bd05fe0c442718e7d09c13b2e1358e7f02193b262b883ba9d8f101c2724e678b9a0c8473383a30b71356e14380cb026d16e62e68d5a81d716e407547df88aa1f7a749ce9319613b1657a8aef095e29aa6bccd7901f5367e0b688d51b3d1bbe08c86ef1bb13b0e12880fc96cf2d9c5b485369d830c4c20c47bf8f7e0b1a75fc5cd06421392268c5cd09a13aee1448508972b075c5ca4e638dee17826e7c5d91096181c30489bc9b9b005c0078074938b18444e24d9f84ae03ea6bdc56b0ada19126b0c8cb01f9357e6e783488f530dd43d444ed8aca159c2764d5b87b6041c20b4d078896398a0bac26f02e90556150815499f30af40ad802699d711746cf4ce985c234fa5e0c55509152e5611482129703186c4534b7d9ca204942ac841493870a1415440ed81da336a490c36506c635ea41ec63b055903b607683cd9a7a30741e68ca8879f2de45bb83cf19291f460ad846c879b2f8c41283cd0fa201f46a241a7834e073a1e6c3cd19a120963638cb690270d3c490887c8fe70d3c0ba4751902601f2076cb8101d91a0e547807281db03b466d4535841633e2162c0b9004d0afe0eb81db02e1090601680a906460222076cc1d1a7a03b401686950d4a0d243e8832b107a380c6a240ed81da02a401687f305fa0222076ccd101da144401680a91342090415f81a3138e125467542bf9342011403983b11376113c6744241808a00b404080a90e6e1f4c15f83411abe012c41282410562270c162817f033a08e40d189cb094e271a162c2bf0562270c0398971076a12d44e542419d7a01cc75f8971076a0624093c9cb095e271a076c3431ac202a4051802d008a3b040768b95033a07fc09b80850206341a076c3431d8637340d68d610152028c016804500a20afc0408ebf033601c4076812707a2075c29a85250a661f4c5e0838f09061cc438c87290e0e11cc1c0875081db045c09b80c101da000c64b86db0d4619ac6ec8085011203fc19189311ab503b616382c5031e1b6c3548677039e0a64042808901fe0c8c64b86db0d5219dc75d86a10d2e1a8c33584710a920cac5be8b7f19d2338c34180ed06c609043694ec18686358405480a3008a012c7604ec3805a02a402280811baa1c943e94ec1857e3b046544b9580e62e545474ec1805a3afc75e87d70cdd3afe0398a8f03ae076c2928533090605c2750c4951d413aee14e8195039d1a0e75d868300860b6a75ec19b0332084a75dc49909561a0c14c81ce94b307340e48a589d73032c1094eb780da0eea75ac49515dd3a8625f8ea09d6700840b54eb185421852757c293050a1902756c2eb05c22eca620c2eb18810fe61e583f89d570bac5b94ea988860e6c21f43f982020fe22e5c3230b953a9e0dc813111193a96150845102a13a8e1ed80f89d4306c42774d3d85d60b8469e4bf785c20bbc5fb4c4185c231026eac045015200b46ea4e9f8102011401787d28cc30c2417e8660926b05a449a48d5801a23526b7c1d703b605ca025c04b1add3a7617a87249d370c0418984e289a30c8426f84d109c93a6621a84370775275617e89d4879b0cac19cc03b1025046e1e284bf067103b61e6811b01d938a61978e288fbf113c3ef4e9785be0d2274ac2df1bc13a4e22c8cba91970f944654e37889e38da748c2c50f7f1efc1a64e8f86023a3618984e49d1715640924e89802200940b54e878682029a0f3c1e702d93a1617e830b09c907b62ae81ec9d07147c29584889d0315c406a82129cff098c078826a855708a41554e7d8aaa122273dc5db139d39e616387bf1b691d4610d87509ca7152c7294e778a8616926d8c2f11b61371e1488dc69ceb0c940444e3d805e38f2724c2751c91106e19b841a9c7f09ec71f4e358a8238d2575c27b15d5241e1ee89068d8f0c8c36341e184b60782168c31f05a137ce1168df294cf156453349d58616138a4ccc9d3133218344ea4e7386921efc1634e7184520aba6dcc2eb058e1efc6dc4e6f85d636e2214c3c5085139b62ae84828b0316042814e6b88aa0fe2220c035088139a619582e71c592a461ea8a909ccf0f6c08384189ccb001c16c48d1807e2342200c401063136d61968db49cc70f141fd4e618da2397e37685a690070aec4014d7387f612f46b94917886a17da463c44f06991afe48b86a08d4f0fe419686bf0d4d0cee18e88c6812f048419d844b078a025a72ec3311b45396e172875c8a170cfc24e45058a160c2c2824e59864a023272bc5890b4d39562108e229ca70fcc43e4e518abe07ba36cc55f0db1393e37085788e5f01fc04080b10e5d393614581ba9c97151c0f14e218a823882724c6031c8f16142f04e4582020012721c6c50dbd39062e284169c7f16342f04e13845615740b281f085570a1c155422f845e0492395c72d0e56)))) (q (q (ReplayFast.packedGroup 6 0x27b6019806d0109279e11680e5024a15742a9852103d600cc41e8087128701b43e6469d9e260a1c7868e510d3a0c0c18980f901fa299c0f7800d055a15740f5892d022a20f446a469d9e260a1c5398f0d1ca21a7418080fd03de2c5429085530aba07ac05e88d500e20ab44a189651c31250e31d86e38c96003a34ece510d3a299c0f78b150a42154c2ae81eb005e250c3718115107a00bc3e6806d0111250e34e8b1503d607bc2ae802f0aa60ab431d83b108be04546ed883d9c3a02223e6c4a10e191b8e1ed84108d3b1a7441e86e3045a3c4c14381250aba154c0048a7313f2250c70e8a130f9a108c4f389ef096627b2509ca41143a12cc5194943929e250c211895a93f33c3478982871b9232d24d6ca7d14251f365158a27096a27e2371cf0d1e260a1c11680e5045a04942ae80711d811a767888f0d1e260a1c07c8309045a04942ae85530a421dcc5398509055a18f41d8869c80133c4c1438f1114e63c3411680ff0dc60ab431d8639001203e40928309062614842ae83b10a121a7624f800f8d3a2ba2004c6e3055a18cc31d80ff1ca22a045be807f0f9a0c44181808d0012003c78747cd9ca23c4437182ad0c7618cc5be86391e260a1c540845f0f9a0c9427147cd845a03fc220807f135a07ac01980ed011a021417f80b300d6016c78582fd0f992df607f886d142232dc19084e2936b0bf45be49b182b614da4d6cd19020233d23e6cddb08d201b405380b28dc73c4c1438a731e1a08b4092855303d6039401785231ca226b403683b70dc603fc3e68dc912ca023443649ad83d608b4072802f01fe1f344d68dc912ca021c43649ad845a0494291838f12ba32d24d4c0ff135226b24b2c2fd060210fa4aec9b1136a259420f895c936b108421189b49e2708b41534f11845a0a141534929837624a40de4f0f845a009c0f5802f01c93b161438136950308b45404ec181ea23540f54e7b82b205ba62ccc5718a639ec62c4a1b8c6e064a508c3031d8127062128e22936327044d8842512bd283e5078a1b07e228426bcc55302492a1615c84829433286476284ad09722a126b2ca39146a27fa500c2871401254e2578952942b285425684b913f928564fb84af14292c6e1af859f0a6d2c5e15c8add89aa120a544c30d062e1432539c56d05122e523aaca7309722b72251c061009e1d542514a37850a15bc0c48b9494333b1458d84b1151128065128132864f286450084b1146d0b2626b82c9064d1a7634e8d6515dd2c5611680e4962701b40724a21944224aa543c5ff14f529f64fb84b514311c3653e870c9503049429180be94fb29f425484b709662a1a53eca7d095a12c45404a7d94fa12e458a4ae995d22c4c2568b169acb12cc58d4a7f946e12ac5004a259af203d2510c4b5100127c653f8d65162d27ae1fb83f5118126a61fb83f51351091e141824693d327a44f58a21084a28b24f5c423084228924f4c9eb13d2107c4f84f0d845a0a0c092851f048d26fe4d6894f07e225324d6c959135a0fcc4df4f0b926a07b20e1c17f0132070a784c58d0dee06c46e24f0785ca1b6c6c48e0a9e0b13ec0de4f03899a0c6272dc0ed0165377601f82e51bba396a780c02d0152022277fc3310d221a5432c86970d4a358c7058421068d14f629e85789dfb0ad408d4d8781020d0c6c34d8388aa360c6d14efb881a097c2ea4ef98a6214ac1f34ef7886a04da53fcef714fe129c5424ef7896a12bc5894335897e0cd272ec3310dde3972770c4c5067e237246cc8d90d4537766c48ddc9bc70dd4548404980f601dc0248a8e8df316242d28de30df116b60bf8ee08b5316a428b85ac9deb075c11582129de70a1c09d4ef18c2e17ca35fc6bf118d3aae0598d949c6f24346d28e369593181c5644e7d857239f25fbc2eb17ed36b611a8dac9c63152c6a54dc7864a3aaa2cec0cb1b8d020e041859c847f075411f42bf857e38c22cbc59706311ffe1f0812d0ffd1c7e01f85eb067e142428181ad091e1c7a777c2eb19613bb607680a91b291bbe35186ef0d410cd624a81b1066922762c081ba867b0a8465d41b3867a06ca19cc4f711390b8e17183389dd707ec0dd4ee98a0606fa773c4fb052617d2772c00d002a01da771c017001e01da0e1c29103853b861488e809dbf18045634ac98bfe18145644edd8462270a048c0a901213b6e1c783ba8ddf19ac32c86ee9dab0f741ef8313067e17ac2878dfb09c2140c2dd8d6a9d57170c6fd4e87805a39d2720c10311fd370e0228e8688d7061c23584a09b7b04646b14dad8c6e1dba6a5c21b03c52e364ea8508932f17fc4cb47519b9e270201dc03b06560bb43a844319a9636941a6442d886210b418c4b6b88fe00dc0b742c5805e05bc1158ebd008e0b125b2c3210b8237ea5b0c0b31b211ffe19f87fe82ab115c0aa40d186b6034405f4b3988be3902596c1db174522366d68e688ff713141908dbc8faf17ec31e4533868614cc44647d389421432299c7fb0149076e59c8ed5165a1f5c2998b6f040a080c0dd8b61035e2dac016807f03b6075c6ca816b00ba01bc75588110fa514ce76a8b2d0fae14cc5b24b8b8cb21a847044b6597162e345b282df007e370a299c02d0a651f5e01687d69daf00b46f3c0a91ce91f5e02280a90fae02226e1c1af1b852cb676c8ed5165a379c02a8b8c8a6714cc29281db03ae) (q (ReplayFast.packedGroup 6 0x21462a4069845a01a4072411d862e0472251c315061e009a22fc045014d07b600484a304b6019c127822d03da003401083b30762117c29387cd01f202fc291853103e205bc28a86e28f9b0a1c157452787b60f5c05f41ed89460e6c0048b1504ba096c25183a7117e07b43e682ff0a4d1f36004825d09460e9c12d8b1503da22fc20c830f0a4f15ac293851d042208b41d881f101561f320f6c4a303da0a241168627055d1e5673d81f083db00242518067045a07b42a981e90f2923ee0168e0291c3019470182428f2b0ec422f82af0a2a08240ce8dda83db002412e825b09460e9c58a8a11049e08b40eb879503da07c245fc305117d07b629582bd0a6200bc15f81ed015622fe18a84188f2b21c458d44a3845a0394004825b04ba10546f9802f09461c360cc8e7a8947002412d825d082a37cc017836d075a0eac3868315061e0f6c05f80ab09451c36004825b04ba105411683ab075a0db41b9839514e637cc033824f03ae105c17e830505fe10e438680fb01f2008446a828702760b1470e8d8d01da2eac5d28ba1089e2faa386c305005e02fc0f684a388d233e43e641ed85fe0c14055c02f00be23ea033c00904b60974747806709a20c841d3841680cf002412d8b15059e07b403380aa859f00b472c406783ae08b4004825d049e096c0338a731d1e3a1426f80fb01f200541438e81172a10e428e813b03e2235415784a30a1e06f20b1cdef0bc102ae0eb822d001209747428e8f00ce29cc58a81ed02c6137c50d80ab00d601b43868a37048502ae004825d00ce29cc0f681d7045a3a1474780ab02c70a1c7408439026d02ae004825d049e096c0338a7303da137c50d80ab0f2a2e541518163073e0b3c4ae8c288f2b15c44ae8b50848702c402d80a683db002412e84df0c76019c5398e8f1d0a1e54004825d09be08b412141638012097426f8a1b162a093c12d8e8f01f238bc0f6818502c600bc3d2805f02ba009c41ec0d1017e0d5c1db47a5805e11a403b41639be6058a3cac2870f4a11820b1c6f9059e309a033c009045a058c12d80e500ca39640338e7b181d1be64d489be859f0b3c37c8c2082c72c5403381631be60564017816e82c7002412e84df045a08240b1850f055d1be637c879501d2253c30589588f2b262c30589848df3257c3058962859f255c4c480e912c1058e004825b041208b410881d7008e097426f8a1b0486019c0c28e85049e0abc3d785fd059e362c51b87951cf6058c0f885230a7202fc07386f913521e742d489c913a212bc4b9479d8de61bb437086890f3a2bac4e9897513de26ba3cec98912ce27bc4c146f992b225244ad827b0df11e56034870c859f08b4004825d09be096c03382090486286c2688e2f059e00bc4a889a918590b3e004825d09be08b4104825b00ce090c50d87af09a208440eb80471c5e093c73d807703e20e7c290849d059e00840df818c859f2804055895d0e8e26a462941ed860a0c5c2724163841208440b1418585fe0c442724163810206146c5404d809a0282055ce8512ca3a3421f40678156019c0b1819e815708b40558df3033203920c0c35706f502ae004825d09be3a140bf81810946096c72c80ab030613440f68b15033201c450d82cf1a1a31043c5c9a3133e267234ec0f901a1128e6c5806b162907b6004825b045a097426f820904862c5403581ed137d090e31d82ae83db002412e8b1500d6137c104822d055e18ec4d44009845a002410482a683d709e4121410b9c9e1bca027c4230502391a004c22d1af21a740f5810b15020024116878b009e0c1417f879503da3c2c45f41ed9e26002434e8a8103d6042c3c58795050e3c440f68747094626b20f6c22d1ca2002434e8a8103d6042c3b9878b009e1e5478881ed0f3a0ec420a82c910791e764fb81c714051e5616e88e10e360c9a3c5c22d033a1b2c033805f00e205940ae87890e5e12cc3cf879d004d1cbe3ca872f004d1e263c4878b004d013e34e81eb0216002402788e1117f26b470b89508947018405a84a28e8f1d1c53f8a308e8f1d1c4fd84a713f91d1e25784b5145d013e34e81eb02161dcc72889e715020024789820d14e63c3411681ed117e1c6c027874713da018417a833b0a2127b6116855d03da05a472881d71e1633e41878311073e2c6a3a3c79d0e8e1de2027c22d03da07ac34e8a811e260a1c7888a73009e19b454489348cdb0c1c336404f80c2013c1a180b5014922fe116855d03da05a43b9869d03d6042c0048e5105960c9c14d88bf1bf60ab24f3c69d03d6042c004822d13ce20f40f649e79bb61dcc53983b10c7a0ab241ec1650e3635923aac94d0a7e255a04fc045013d09b64ac895b0bfe255a0f7c53f0a8a28fa0f5cf13050e09b45398e5113da0fa419189e714ce07bc58a82ad0a72154c2ae81eb005e22142fe845f152224b441e863d06261394044806d196a14442748a1313f228543aa8b06942b12cc25b8a769427289c2118a13142a12cc25a8a6e9427284c57684b91505289e5138a13149212e45224a27942a12cc25a8a42942b289c2118afb142a2c12513ca4b149e28561608cc49427294c2118b1893f32b946f88ae293cf27b419189e693df08947034327942a0c9a470c9ef096e23824f7ca31097227ea4f6c22d0d3a043c0f5812501ca00cc29085530aba27b40428e1d0f99) (ReplayFast.packedGroup 6 0x2c429b83e501f2026403087af0b3e133c265851080c3018407484b9038e2a7a074ca6b14b6069452f406195ea296c0d28aba80b702f429b83e50bce04ec07c4015845a00240f5805f02d2059404f8085054601a4033825b049e09740eb801500c2016c0228047144a15bc166832681a30ae415e8488813f017c1168daf0012096c016808d05fe1b8c02d8e03088201fc02f855d126a0604004825b005a1b8c0368e031cb202a4220806900ce09741db837d198a34f445f8d5319163c1c6a2408580d2019c02f855d0012096c127822d03ae07ac0b4808500da016c04f807f011a0bfc18082af126a0a1c07480f901a20eda07ac55d03ae35ac0b1409f810a016c11680ab048600240f5806900be157412d824f04ba075c157820d050e0a2404f831701d30d5c18180be813f05a40b080f5023a128c3288305082d0216121800903d603a4034805f04b6093c12e81d7010a027c1068209050e0a241428313002a03d4328841508260e5421e895d18b50c4e042816900ee0eac1cf871b082a10f432880f906120c4c28686f90a26316204fc22d013e002412d81eb010a090c02f816901d201a4127825d03ae0b345128ee50756105437c8c18859b194420a83ab16760122121c22d001203a412d8243055e0a141664243845a00240f5824300be05a40b080e900d2157412d825d0156016c1e884a30b1a24d43bc81c70ef9163615d82b905fe105c1bd44798f261e4449a43d1849e157412d81d706ae02fc1578303841a0a1c75180f906f60f9423c4243845a00240f5805f02d201a4033825b049e090c03f86e3011a01b402d82ff06020abc1db8935050e1a72121c22d001207ac034806700be096c1278303015601b41db82af050e19ec121411d82d205842ae81d702390c5e034806700da0edc02f8d9d0485047649a811d09460392121c05b0162090c6e18307071e0d6c49a4303845a02ac00480e904b60b3204fc09f055d0b364a381c7128907ae02f822d1b5d058e0eb8b95008e0632072c59f100501a602f8e1300d208b4157820900be1c6c1d88067143207ac166816300d20e9c02f800904b6093c12e822d03ae36bc1cd80e502c205a418183170ca211841f08dc901f60a1c00a818d17290c5e50889b50f9a238402482890a1a144a181ce03011a0abc4a88460859b01a411682cb841a0aba0f5c22d00d202aa0b1c22d00d202ac004825b02c627cc0f583b1140507ae004825b00ce12e450341638012096c12781c7034a27d2085ca3913fe12e450b40ab850a0aba034c0ab00d218ec1d38067001209740858b2107ee2c02085c0ab00d218ec00483a7049e09740858a3702c60fdc57f83b1095a2b520b1c63b163a0ec42568af68217042c1fb8aad034a2af2085caa3034a2ada055c63b0012096c1278a090156069450240ab8012096c31d80671472017c51b8a351c2627fa034c63b0012096c1278069141201a4074863b00ce002412d81a5140a28dc6b240698bfa01a408582cb0a8a0b342c48e570de61bb437086890dee07ac313863b0bfa019c0b18a5501562c8a0b1c5fd02c50b36034863b0012019c12782cd146e071c54a42cd95722aea165c63b0012093c12e8abd0c7617f416586890dee0b34004825d0c4e18ec59242cd801209742c681eb15d638fc073841d1d8a295a165c10b00d218ec00485fd00ce097436e89ef1641058e1128578821718ec00483a704ba2c0c31d83a70012093c55b80690c760e9c0338b010bfa089429d810b1cad01a6074863b074e01a453840e99c26017a034c009049e097403440ab95d638fc073841d1d8901a6313863b0bfa117452f806901ce03a47628a4680d32a34575858d0d161bd45738a8a80cf017c1da800904b608b46d78e1302d20394033805b03da01a44818441011a207c17e8303032615746d6856b05462e5414d8ee914b901a6116800900be36bc1da83ad07660e84072806700b607b42ae8dad1b3a096c12e8415049e02ac0c985fd00d2287c5148a3d1476282451185851ae2107c0b140698ca201a460941ed8512188415740ab8012017c1168daf1c260ed41d683b307420394033805b04b6097420a855d1b5a15ac12780b10a4e11dc4ea8e9b03260a8c3108b95087202ac04c80f90ca227a460d40ab94ba12742628b8c80d305a42b581d705720b2c43c893503260c0c05e86210b3e11e2033c1691c2615ac0eb8317009101962cc8d8480bf01a41d6822d01ca1b64004825b00d237cc03280850abe07b4033824f04ba08b40eb870d14e60e541d383ab0f4a121402f8357017e0dec16682fd060210e407c828702762d4c1e8405f80be057401780ab0e561c2c1fa873e8e1b00bc38646d98012096c0348df300ca02140f6806718a90216019808480cb01a470e8df3045a03940328e7b08d21b6446a8cf9128522fe45f8a0e92b72fdc5f9495186020bf414382890885253e17687be917f22fc1fb83f315c522fe56b83f515a501a603480670012096c11680e5183a1b8e016808480d308b407280651c3a002403483170dc501a611680e500ca38740348067001222fc1db85711bb614541518b951cf632a245fce1d00ce376c3cac63b0a291b8e2b585530f2a2e52298ce431cad058e13d81628a4f03b4058409f850e0a1404f43178546064a034c22d1626002412e825b07621be40f6806700d2))) (q (ReplayFast.packedGroup 6 0x15ac71d835f07322b7c0938c471d6a3182093c12718863ad462e4127824e1134627410b82160a46017847f05e9042e04e84db0522163c2b6816708ee134c2aa84d5021638ea148c58f08ee134c26d8555052217c42f5809d0b250a4626984db02ce11dc2aa84d50522286430b876503f6229a148c56d0022002c294850b00ca0c62085c58f02163bc42f985fb05222862085c0330022002c2e885c30b82185c50c84ff06320f8c089886d021517462c78593041207ec25087651431164e6df8011001615b42fa80651b750d162b8859306890a4610485ed093d08de11b829083eb107c37b8d9b1c8e07d46f545ab84621eba29ec5ff0b0a2b9a205c25d0c6208a44e143858a9e120a116c8230c1a208203dc19b005e01ec771822d02d50296143828501490dae1a781810d5e0daa199c53b0c1615e20c4c62d055505de00a8dad15f1058614680f103b100562a88ad90a9a15ec0c48161002a2b0a0b0c553156606244ee821b0aa22b640e9854f15da153457e814314d219e433e864f1b361ac40bb839915ca0fc430781608313154456c8189149a153457e83b315ca0fc41d08adb0a721b8c6ff41898af615f40c487cd158506262a88ad90312153457e85531566092610b8e4a8313032c1d08adb0a9a2bf41d98ae507e215f42a78aed0aa62acc292856b0cfa193c35886f51ca628741998249154206241488af3095629ba199c57b0aa62acc2a68afd050e0a345618ab50a7a3b3a124c57b0a9a2bf41248ac30a7a16a2124ce1504a21a7200ac6d91542154c55981d30a9e2bb457e854513ba086c0f186790cfa193c6cd86b10dea00540bb839915ca0fc412485aa82ef27742a28361116e2b6c1dc8569069e0314364838510fa11142058333078a1b0c21540158aa62acc10d81d30a4217440a28af315ca0e6456d8569002a05dc25046e38186031c4ee83a115b51b661428235055d14f611d83b30eca2b943078afc867314f457d86d915660ce436f86c515862b9430886e315fa190429d8cbb029a287412a8ab50b121692371ca670dc514f6572853d15850ce65618ae5067214f60a789dc86732b0c1118ae50c22381c56c8e510a7a29bc25a8aed044615e429d84af15f22bf4579825706722ad40d28aa08a7b2b0c11186111c2614f457646d995f62b9456186111c421b6456146e3829a287236ccafb04461504707416381e20a340b146a7821a3754099469d834a2ad2345c54f1b591a062a882aa8cf715a40fb86b7070d176e49280a68ba3159c0be80148b771b8471045a7923e1ff425a890a831315bc0c482128a63140c0c485088a570c7423f84e08a3311ac25082bd004d0d2e19886ef0695145e1dc87b3077d0a460bf829089a307ec0ec44cf961e2c443068aca8947182c1f88ece88f3359c770446786220bfc21484e288c700041ca443d8852061221bc5af0b76200a214c5b70b92200a084c10909a10b9e19582e71b451056191808c882703341c7440b8a86161c233851a88030f8407b43d1888e0f14353439585ca1d721bccd631b4a1b6a1b4c0990fed0d161ac8e3a864f0c9c520860914550c9e303861114590c5e41a8344862b16dc29b431383a609cc6ba8e4a86070fd40b042cd88161002164c2930b1e36fc45385d30ff617420e8c53f138207442bc42ab846a1dba14dc28910b50a461488eb884b30d3c1b542498a2e14641b4424384c21d2a117c25b0555081e21282811382391c35b86fe83d7154c11740d781ae37e20c0c0c501bd05a6062834f070a1d8406f416384b209220b0c54503c619f432786b10dea0da428c85a68277240c191847f06760de420784e4824f13a42fe85db0be62be458f84ad09622c8c3d08a8c81f3081410181f9040e2cf40808b4e81eb19444aa40e987520e8c32340bf889610a204fc5ff0c022a9201cc2ed007102760ed8b72810b076c5d840698e86019e303873a80c31cc402fc4a70e75016e2568910809b10dc14a80d50bee14b41c7401584fa030c0e04009962a01a4033805f0012096c127825d010a027c0f5801500b60134182831516721a04384405b82ca17f42ae802305fe0c3c59c858d01f6194423c878d0f3e1e8c3c1877b03de27bc1f88530809b027c59d800904ba093c12d805f00ce01a404282a3013e07ac00a816102d2009c0b285fd0aba075c03083ab00da0bcc1cf804d0df2027416680e701d2158c05f897312d625b44b3853b069e07542c48e5700b63982074c0e70bfa027437c89d1131226ac4d981d50b1215142b4834f1cc22b9c02dc46300b61e7205fc6f90bfa157425780bf139a272417b850f053502fe112853b0af21b7c3628e57038e261c51b8976813b1be407a404d8012096c12e8069045a07ac02f816102d200540138061073e01b404282a3172a019c04f81650aba075c05182f702c6013404e80e91b0202fc166835d087218946b240e987561054179806d1d8a02f407980e881eb25344a289590eaa255c4a48e571c8627ba074cc1301da23cc18c82c9024e25c2026c00904ba093c12d805f00ce01a404282a3013e07ac030806d172a028c17b816902ca075c026830901f20b344a2895312ad01860048085054608b412e824f04b6017c0338069013e07ac00a816902c205942ae81d700ee20f405e80610a5611dc07a80b1013224f46e485110fad018641e80bd00ee) (q (ReplayFast.packedGroup 6 0xc1c6ef877c8eab155421488031dba165440e81a510cd1c163ae892a8afb1d3411a888a84730184382856b032614943a682390afa1d523efc4ab10011c16030814109a7129c4954141828224aa11cc2390e99050614b82df05720aec2b986070d22243c499856d0b1e39f45968e3a80c30b7c0128011013a05042698061030a05cc2d185590e0a1e743ef84a70c0e246440fc56d0b1e200a3efc14109a606142d187de8f3b223c25388828e0b0504269818500c200940088173091e0974382879c8fbf016c0dc873a8e0b3b74382866c80c3134c0cf81410fbe016c03780608fef0c4418387818b5608c4055850c80b71e0402d88a48f0312a43c047df89a6050418882ff113213923edc89b09522312269c141013a0ae40128011030a05bc26987f9094e20142b584291a05134e25584af12221d9411a81cd110505060a087970bea0ae428984d3193d1bfe25784b1115d134e23e848f02821e5c26a82df057a0aec269866d1b421bfc37c822d095e1c260d2886a8dff3a2411487ae8a530fc43c944d382823a243cb84d505be0ae400f8019004613ec29482291386093c08e84d3174114a637c84af126e1bfc49d44d38572007c00c8023023a2e9429482e5168e134c3eb414189aa123c16f8311060e36dc289814108fa05943ed87f70e121f7c286470983720af415d8da10b56098c384869c8fef050423e85131b6e135424782bd05761fdc3368da10e2e069438e47f785be13ec3fb47db8282144c6db84d5091e0b7c18883070fb614343ef87f78e861cfc2ff873a8fbf0b7c15c81b90fae256c256819b126e24ec30180ab111d1f6e0b2847d09aa0af415c82bb1b42345c2d5826283730ae403782f482830ae4684819f1b6e135416f82ff057200440a081b91862022403787d70e130b9465841b9833e1c140dc82e50d3a01bc39f873b0c1a1c820a0c2b9057a12242ae8e83033e144c6db84d5091e0b7c0a081b905ca1c2403788af116618342d588728e130b7c39f873b0c1a16ac39041b98572342a0a0c19f06220064183850d028205fc6e581b90462098c0ec8e7f125201bc38487d7915e22cc2ff88b88f9b0ae45d08495175d1ece0cf81a1040238ea116c22d101d1be637c88088beb17d4389479d8572345c24a8d1a8f2f0af415c80250022139c3c8c54f09111e0e1da80728f03129c457477d857a127415c8ba1175e125448e4779834a20823b0c92b123a1d7625788008eab0bfc15e82b905763a2424488ee8e9b0c4417f87650ede153c26e452583f214943b746ef8dde248a384c2b91a160b9468446ff8c06223a37cc7e50c1a2012377c91f0c1a221a371c9230db324dc25788088d8722bc357c4af11511a7643988af0c1a22ca34ac9331256181c4454691925e24ac306888a8bf723f4497860b12550b7e16f8c208beb12bc39d45f3861e0c1c754443388661f0c0a787b48bdb192c3f245d185d6349a2c9c55902e10b7e16f8cde8a5f12ac454437982320de2219c145028621fa16fc2df0572332216fc43305be1452294c311060e119e2b7820d042215b43ed42df9976076c0088e031cea39640818b85087a11bc66a832b05be3a5c739802b19ce2f9c64d80a90dde31d2219c1db086632ec5c2846689a702a417a4433886622b439b84d301da02cc0378801039a071c44587811039142e17f80110119134e15c8d3888670ae42198d38869711541a5443385be353a194c2b912b63a72184c55509050a461a0808107be3c0a0eec0c5044e1e5c2bc416783fe1d32093c1b51bd1044e01582ed1cf102f60ee80bd1c7501f60fe81251c7900a63ef8cd719be112466c400b8522059c01984d505e2002c0fc82050eca1c6c50c400b801616dc26a816700fa00a4184800d1c76142c50c83a5120d002e26a803302ce049c03e802905e20c2401780110016003423b847f09b615542e9852f0b2216542198d6112b621b40898a1685e3170c60840298052164a085c5310e36140a014c4d508de11fc0148033005e042c19482f1065b02d44d0432997b20bac269410b80fa1114093802f005211fc237810b17fe2fd419682eb1bf9042e093847f198201f4222802908de253a03ec593005e11fc0ed85d117e2042c194802908de01f45ec84d3858e1a543528db517c101f62c981db0ba2042c194847f09aa01f41788cc3088e2b7a184c56f061101f617881db021600a423782c70d2a1a946da807d199d042e08584d309aa142c29445d18b2600a423f846f0ba20bc42f68cc7058e1a5435286db19a517b66d88db9197917462c9802f005211fc2378be51b722f62194c593024e00bc014847f09aa0ca42378bf105ee17446a38db91a411746577849519c90ca62c981db024e042c017802908ee11fc26984d508de0ca4247850b17e21284298834319820b1c34886970ba239a466643298a060ca45f88e73198117465e88bf91dfe2ffa2c9c033182d14a619f85028a1715bc008800b08ee134c26d850b06321644202c3dd1c750b361ef8e3a824f049c148802f006611fc26a82cc868b06bc64042cd92b602b605689a0824f0a44008800b09a6136c0938319059a027420284770aaa0d1443884ff8ad60eda093c4d5052216d40b3847706860bdc04e81270f520c262b58a18824f0d0c17b847f09aa0a44017895b06820c242da85c102ce00cc00685551432) (ReplayFast.packedGroup 6 0x7aa189c0150582150c1d9819307321d4c418889f05530d3c0e984711bda38c2132c5d9009a005416f8957074a21dc0a0c419075e220c1608872809b005416f8297009a17643018957068a0ebc1d284191166234c1608914809b01340a0893705be0a5c132869d055212e437c42b38d2205ec0bc86ef094a08b2154c93705be1a7415e864b04e712b43774265809a050449b82df052e1a4449f857d0dde12bc37c81b90e7d050620c804d122a00540a08905075e22cc16083a511a50506026809311660ed40a787708127245400a82dd0582234c2a887a11045013616f860f01260504026826509ee23bc773851f0f421492132c04d0126050400a83a5083209941d784a504e20e6414984fb1dce38142fc851f0b06166c20e83b30f420acc1548273079e1fb44648757117a0c4c42c43cf85821fe4485876311be218c189c21f02f6031416981d50cf50ace3f4889b114a1d4c44f88571152087c0bd8545018a15a41a781d504de1192132c419002a10f4159404d8126050400a8313009a0e9413283cf075e106413843cf802a38141d78419079e22b43f488a509ea14ba1e7c43d09ea0f3c16087f90962242a1e7c7db1191099600a8db7075e09c4132851f0f4109c645c89190582235a026c2df0c1e005415e84f7102e013413888db0ad20f3c6db81930f42192c47a883b0aa223e40e98217118205f416088a3076a1d7c0628e2a879f0b7c477852509ed0c4e049814105be183c18984f711de205c3e183cf0a4b149420c88f48a4b1fd42be84ab11f10f3e13882df0c1e005415e8db703261e8432588f51076154447c81d3042e23042b3817d0582228c1da85250ebd0c4e0498141002a0af41d78419030a0f3c0c9864b076634f440887b9115220c43a9856702fa085c06183128a4b29a40618d74879f024c1e7814108320ebc00a801100320ecc03c852517ee22e43f4857d0a5d14963e281430ec510666db8796879f05043e583b302861daa159c3af11590aa63e282c10f790a3e15e866c82830b7c306829700320c1c3cf8691068a0504154886b0b363b9c0538345051e166c306870303b2040c058873a85530b7c15482df052e144c34842a9868a0a5c34884fb0565050616f834502820a5c348860d05521d6427d886b056706941164265852a245a049c0ff05be183c3068297002a0c3c17f82b304ca1a440a08345129e149420c88cf07ee15142be8b77199a2de437782e109261a7466b839706560f3c47480930b0e204a292c2df0c1a25640a0443d921e0b044664265802a09941d78b3f12bd0996292819301fe254c43c829713d632cc132856b05be0af415d84f71b42153c21e8ce292bf0b7c30788a3076605243a94959874e05243b64879874a21e24abc4f7112e224c300887e91c3238444549558a4a207a4a9c30f05fe105c1d2841891df24bc30788fc90bf23bc42f494f861e008c07d875901ed0d161a2860d0c0e24fa4a6c56d0b1e252604e8802928b0ae45b74943857a0ae47364385857a0ae41c2492991fa18444954925896a1fd2477c8ef1212181c48048ef8c22182449d48e19266182447e48bf857a2a1245bc92b126617fc49748a78c0a24aa43cc30f0aa216322c9c025002215542c9486986220c1c433c2851d751d6621a87588afb0af42be48358bea1cca00ac0150fc9208e40488b3096e24523f2c2b919891f863f081a50fb11da6510890e8ebb0af415c802500220ac424181e902d508e611c881c8eab0af40fe823109421d823a6c74d0eaa24242ff89048eab1814305893e8e9b24dc49d86011201129615e84a489ef13dc49f8609120913de3078603121105060a089370c2224121a2c93b0c0624da11cc0a704710aa616f81410c1a180c702893a847306c41a2419f900208c444541418c1a183c48040618b3e38ec21e4015857a01840a08015047213dc154819f096a12cc336c8a90c961fa227bc2bd123e127432584f7081720140e38820833f050411c84d5013a018418882ff057a0094008801f060e0aa425a840b0ada163c43484290e9605cc0cf857d89ea12720cfc2ff057200443fe819f186201bc044440b89aa027416f857d0c0e15dc3a687fd081619b4289440b84620094008840b02e6372a3a6c2bd0ade128421485ed83fa364a2bec2bd124e192c4064577857a17b444342a989aa027416f82bd121615bc24e84a109ea10a40fe820912320aa4303888286d712dc25c891084730af40308141002a08e41b5849d09ee128416f8575038e08b22bac2090ed10dae16f82b9123e248c2bb85750972182c45488f907620bd41d183970ece0144464836b11c508e600a814100c20b7c11c891f0dde248c3fe85ff04621ebc4934239857a08e424e44d3857a242c32587f884730af432584f5100a20242ff880c802b050416f82bd0472127432584a1094a13d40ef81fd04121d943b78015055e224c3f28883112e12dc3008873075e21fa00ac2df09a600540e58822802b0b7c3078603121224641d784b70029134e4048603101908e62b58141013a0ae40128011047213542d1842902de340a11cc06102820c4417f8239110e1a2c272423985420b7a0a0c061057a247432584a103fa08243a68a2102820abc445406180c208e42be84d300c21d7411c857d0e0a0ae4487888b0efa2cb43aa477d86220bfc271475d8622))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c01185310a32140a116c0750459102e423892b119a08741e7ce350fd6381a1c3c2bd0576075c24343458e9e223c0ee887a866b15ac2b6863e862724ac47381dd0ed50c2e495891d094e243a177c0ed1a5501d639b80750e7d0b160ff8e1e855308747078e2081ab0aec06a838e84fb089c2bc427b844e088444742658a8e14ec424407580ea0aa413e827300ea0aa438382b905ea014402985fd0c6a0e5c39d8729046f14ec0ee407584ca0af4325809d0bb20c4415c801100320c1c3998725065201d413d82c5046e143438b84eb19d20b4e69282e51a590b1639985d905720aec38785f308261ca416984251a460bac69d427b8ad609ea13ec053057a192c31b82c504f90ba602d84d3115212cc48f42c580a618ec31b823104ca16142fe82bd0c96027401280110032008c15487330e761cac383822706661b7437b804f05661c3c38b82870b5a1ca420f8e3f02961c7415382510e150ace2758dc484cb014c1328053057a192c3a1861d0c4609cc13e82a985720aa2139c025002200640118272855301c417a427d8e661c9413dc4ad0e7509ce390872b029e1c1a132c6250e8501360268053112501860298061127d08b6194801100321e0c03b421b884223c210cc2bd05721e42063c3d7018d039614480e483eb18040fa413b9da604ea032c56d00c9085619284e483db0ba419a404f8c02013a0dec6331df506262a68188833f0a245c040538b42014a0bcc1d7058905de19b871e820f0c0476a40c78a5a0c2a055c2bd0c95024e39f8053818e0b7c02980930bf61d342d587af03fa0a24782810709ea02ac205410785be014c049874d0bf6031c14487af03fa3c142d582bd1846127c09980ab8c161fd425788f8812705dc1d880c700c2024c0838775055a02ac1288178815701840638107002a21bc0cf8285015608540fe80ed0375067e0d2882682f304fc3d34107818e067c0298179055a07b408381338ef221aa083c0c7033e0ab40bc81ed0b5615f43f081c7095e206a049c19f018e024c099894f055a05e41288107037a07da099c19f018e01843ea8287042a1e52049c0c700c2005404987d5050e059c09980ed042b018406382af046220340fe805312760c4417f84e50e3612bc4934093833e031c144809302ce05e477b81f78f5a06943d8419f818e0184029893305121d54157417780a605dc0cf892a83db0a242cd81d904a2253a0cfc177115a031c03089330512013415784b9033d05de02980c700c20b7c15e81770b56192c49d87d7095a249a0bbc05302ee15f40f688050fd212b43fe41ed8afa1b0c2be84b90962247a0dec43508c105e63d781fd05123c120bbc05300c20b7c49d87d709722032029c179075e05e41d280c700c200540de813d02ee09c446b884f1b6e077c1cc83b3101a249c47887750432014a0dec0c702fb08d40f6417b8e621c94160872682f305e4063823500c207b44994179818e018416f830f05fe0c1c0bc817b121205dc1d4839d0822235c21c83f108a233820bdc2350f5d05e6063806105560b7420c8235002a15443d78270828305e40bd881a818f01840268897018e222c20c857d1106221c254804d018e0b7c0a0887f061e0bfc43983a910ee10441f8845919ad0506063804d074a21dc0a08014818f013444782df00c2225c10a882d0a8e1a4410e860b10fe031c0be81bd0d3905f61cb846110f60fa41d1887703c621f4358867c818f013416f888f0c1621fc10a882d0a8e018444b841d085e10d443d87b5018e05f434e821b0d9207da10dc04d111e087412586b483ef0e8c43b417d809a223c0e9821d02fa214c063856305be07dc35c8aab056612b42bb41f7818e0054170838682fb031c026888f0ac60b7c3488061112e0af415d859b1b42308c77384f5045a1bbc13e817d03ee1adc25386c91106156c43b42158326013416f869100c2225c10a855d0afa1e7437742158ada075c4018691111e15f4377879d05723a0c0b284af0df106f62be827281270a2442a4061809a0b7c2ec8093116e01842ff888f043606f414182ff004a004415682af04a208c4046816b181d06f616f85ff10d6059c424827b0a8e074c2c2856505760aa44108285094a02ac48f81fd042a08c41198265037a20143b6867909d205ec37b85e303821074062838f11d10aa616f85ff0e11099610a81e28437024c02682df00c217fc447821b04b60ab210dc22905be17fc3cf82af02ce0a1c00487cf027e1db20cec24f02390396188830f041a0a0c0724061809a224c0ce857500c1067610d892301261b62030c04d11260b7c04985d9116e0274188830f057608c40ce8515055e0ab4106828300c1086e0268893057a15d42504169896a245209ec1d70689014e02982d302d1024e2ec82df061e0bfc183813d01260ebc1d4839d120a10444768439083e115c6704093883204f404988b2827b106404e82650bb20b7c30082a911ea0d141d98419107e0ebc1d288c50ec6086c45280150732237c09e84d305a60bbc0b4413d8572004400c818f02790aa62c282df0c02159400a854306260ed41d783a90ebe0e740c988c111b60aa441d431385be18041328313079e10f434088c0887b0e9415e84b70fda192c25488c8879f228c1d2889a8627161416f86010aca0054160831311450d162b58311061e154c401859f049e) (ReplayFast.packedGroup 6 0x72e2588932838b097432282de80b70af41b5805b05d2134c32584b3100906f60de890904361f520dec1bd0f86107c3e041bd8846109446d419f84a202320bdc88b02921daa08ac2bd057604520a6c2bd097212b40a6880082c705ac158414d8c9624720a3c30f0ab616320a1c14f0ed9032e0c68a8e810f155440f4069813a1874254804c80cf019c03488ad009e21cc45180cd00be051c3dc80cb1c3a1fa40e58086819b228c0668872810f0da4408404f90e6228c45c860905be013c4578641010e03360a78752810f228c45c8025002200640118087113610f40a68788810f088c304805f004a004400c80231c0e053436e87890dee051c3dc816310ae3c2471f8811083a1672027c60905be18a4459804f0df61b142c28d711136053c1d68752809f3924027841d083e1ee406a889e80d3019c03480870512186c6be809d103e155c2a683c0810f01a403388a3117222b431882df0c0a06244574075811a149a034c8b300a601a431288ac80d322cc029806700d21fa404380751151021e04388b300a6033445c88a3113e107c459858500a617f4457863d044a129419988110dba09fc7314087916622e42c280530bfa228c04388a9019a22bc31e8225094a0ccc40886dd04fe1bdc2f0804f083a03543dc40cd8c6e0c0a043c8b300a601d637f8637115901a645988b90b0a014c2fe80671146063c11888ad013a18dc14788af0a7601a403a86dd0dee0acc02788110b5a1ee203ace2104fa20c43a980cd001101a645780530bfa227c20f80690dfa1b84710805b1c2620c2034c58500a617f402f82b300d2177440887b909d2070a033c067115901a614084251c8d019e03387e900ea22bc4ec8069114901d63f48011003218d41d9805300f222cc03a81cd10e501d602f82ff00220ab405a825f0119019e03388af0c6a226402988b280cf063c147857300ea014c459806700b501d60c7828f00be17f431d862f0c4621cc45988b9044614ec2c282750af21b7437b8e490bbe0acc274881103861ee4212889f0736050c3a9406980ce22cc029863b10e6072c40884a50d5d019e02f809d05fe18bc2aa84d504e60b7c40f88b90c0e21cc0de88ff0a4d017e0cf808700ce017c393809d00ea155c40f8487033e01a416f4067874a10ba02fc361033e005402f8087038a0ecc033817a838b017c04383bd073207140338361090e067c00a82df0e6209c41608607115d07160cf808700ea0aec2c781c480cf121c0cf82df00ce01d42aa822c877b017c1b0819f010e10bc1de405f810e0ebc1d8807500be11942aa873088cb121c39b819f05be01d415e82b908ca181c56e891088cb027403a881f08ca246202fc2bd0572004400c82f500e6192c02f873289d7223c3ce8883096a15da232c73700ea094e15e8b16833f021c03a862f0e6d04560eb85590a6d021e0438721004a004400c80230e56045403a82530c22119208ac2df00ea04542d885bd0b8a02740cf44a384023a2a245c56b1d910f3e2c7854d1175045600882ff011204521cfce210af214fc4194273857a0ae426a848a84bb24a44454115822a0974129872c84bb0b7c12e80750e6e18a439d425d822a09cc12e82de84e715cc1cf425d80ea09740438273087a299c39085fd04461c9c1e78718822b01d42a681150e761cb416f80870c221c8208ac25d00ea16fc08a4487810e1c821cfc08700ea253442f43298ad615b442f425d810e0094008801900461c84385814d0e55094e043872100ea1824116c94d0e85067e0128023002200643958075061e0af415d8307103e14dc3a187e7065232d207cc87b083e225a049c22d1019021e03a819f0e4e155c243870b05fe0044043809304a61c7407c839f04ba0abc14281a50e2d097612e8201046210a47448c2e81f3121c011830f00ea094c07d82ff0022021c0fc8203055e171407c4093857a0aec15684a3096e14dc0fc8092896f080410682a689470c3c01185950b62128a258c8a711f912a62a6881e894703ec4364487833e01d4393843d8aae10f2238c557103d10f615c82bb081e0dea210c2bd05761d843b4856f060615546d94303857a104c24e419f860601d4210819f087a1cda232c54d0e7510f603a858f0ada063c15e82bb013a13d429b87330a9a17d2210c7430e6e01d415e82b90842155456e442186c20e7c210872d085e1cec18184b50e6110be00a8419075e05ea210c2df00ea18140c4873a873f01d43188736865310bc210430386061cdc03a86310a250c0e3898075057a0c0c32586310fed0c0e389841310d208c403a861b055d099649984eb123908b621e84230f55081e1088205086d024e10182a680eb01d4389873700ea0ca4008801900e601dc1d883b50126081c320857d1069081e03a801100320ca40398077073e03841da83b10e7e024c2fe87370c4a00241328465045a0c3c1838439044a15e436e86df0d121b141038303106e07d44274207861e0c1c21c88db1212081c3e18d5b01ce2bac29e886101e21e4a181c303094611c442e878f0506094436644719b3639540fa87d510de1e9c0788d5a88cb01d40088019065201cc03b83ab0e4d116648884af121511463fa84ab11e910f620e841f01aa1fc221ac805094e1fe2217c41d083e035439442a98a820aa2116c22d0e751086211870e88270c44008801f0032)) (q (ReplayFast.packedGroup 6 0x18940b18093837a024c0a0830f033e014c0a48625060e0834030839108720af4250849d041e143c0768ef282c70504187807505fe105c0b181890572067c0298149041a017c17a80a902820c3c312830700c20e4421c8d431aa220e464441898282067c02981490c6e0834126802500220064011818907ea1e7c39784b50ef5058e02f807505fe0c440b14149841a06fc0a4806100ea0c4417f82bd0572138c6cc41bf875201820cfc06100ea067c49b83a90419067e03a8061041a0934404819f02d20ae415d884c833f0184187814100ea0bfc20b81e1041a093440482bd05720dd425a89151d1212220a0c06107460832046c3bb1d320352030c08d00c201d40a0862700a61454497417d82fe141a0bdc17d11a61e8c1f989048283018404681410c4218942fe817b029105f64f585290f1905ee4a1840a828301d416f851502fa17ea046c20d049a01840be8075011a18942be80530dc5023603a877c80c301d402f8061011a18e431d820d037204ce1818760811b083402f82b9011a030603682f4811b0ae417a8075061e122c126809d0622030404688030b3e093c03a805f06220bfc012801102f605ac29380d109c9023603a830f05fe10440cf80c104ea027418884b7054e200c0ff859f02660bfc008808d182104ce18782bb060e043c07881328183017c03a82ff033e0c4400880c10aba08a40a0825b011a058e272852682830c3c15d8307054e082c1438133887e3b6a060c05f00ea01840cf863d049a0ae42b080c1182202a40b180750ac2147c12685fd0a1e0bdc0df824702660aa442184af0fb9030603a830f033e018431e85610776147402f824d013a0aec18382a50182149c058850f05ee050404c818d887e14d41c74141804a006418380a7031a24e406a40c1854a0a8c03a85610776147402f824d013a17f40128019015205ec3ae8dc705ee06fc0c6813304263a042b180c103ee1f841128141073e1b9c55582a91051067e03a80610af601d4030863700be08d42b58311061e09d4153877d0a4e05ec2cf894882f70bfc008819e82930af4185864b0ed105163bb80fb028a1d1208ac2bd05720c22075c14f0ecd021e03781a080eb0094008808701d6052403a82df10be23841948899083202740c981710a2a10a464e4075829203ac03a8d7b022a32dc0a480eb00ea35ec15e82bb013a16ca03ac20d057a009400882bb013a093412e807502de170c5cb85b280eb0834075807501fe05ec65b40938312024c0e2c459096a12ac48f418991ea2494480417b849a027416e805f061e0ae40128011060e170421b84d505ea1f9c0b7806d09160d845c88b9307a22e3a0a4c07504be05ec0a48631055905ee03a825f00be083403782311cb60ab410182a6829301d412f805f01d6021c10680250022027415684b70c5a10dc72d8149054e08a40b5828f0ed1052602f806f038a0af41048869093e1d8207dc7930ebe052443f407581f601d2092c52700bd03ee17f8011013a023407d85c3168210da07dc125041a03ec1268011004a13540b7809d01d6021c16f885f055a2db42144125841a03ec12684d5013a15ac314842903260b0207dc0eb010e03ec09282df03122382092c56b022b027421b40fb81d6021c0e281cb05be170c04e84b7086d03ae10683af041a021c0bd822f01d6008c008877305fe02342ac830f0d2a0b7c0f88125040204542ca85b101f621b43cd41f182f608bc10680110ee6021c075869505be0bfc04681d7057a0aec59d85b281d7008c008877305fe02342ac81d7061e0af401282bb0c5e0ebc12982df045a09340b781f303e2095c10080fb01d61942126c1b900bd08be0bd822f0c5e18ac10682b905ea075c106805f00de1082117c17b0ab2103402f8261041a021c187802500220c1c16f84610baa0ebc1cb8443045e1a5426a81b902de07ca125c1cd038e203a10bc88f039a20120bdc20d05720bd4106805f00de01440bd83b1010e0ebc1d18397013a085c319821b84be0ab210bc217105a213c1258848842f085c36f86e50f6e199c10d424b8c0e0b7c31784208437086c13d80df1c62031445e421b9c6a1db210bc24d0a96085c13d821b0496199210bc7750eda085c3a7424d919e0b2c710421b8436223c3a7887b043a060210dc24d043606043ba82170ed9086e47888e9042f181c710417b841a0ec410d817b07461e343bf87870e8a152c10b8d4b0cfa199c199805103020e5c3c7433385720bd20bdc21b02f6083410d862f075e0b7c150878509d50b2e46b88cf0c0e21da160c025002205c464e42b38ad61534401421b8c66027403a82b3043610a2159c633055901d602f82ff002201d2147c2bd05722f02043c56d0b1e083402f830f05fe0ae4008802305ea06e4036828f013a200c2388593010e186428a85c708521c0c607808d021e03f414a8e991b7d021e106805f03720a3c04e80870ed10a3e2a6861712a90a2618783070bce10e2140c56b06220bfc0128011003e006401184e311d605ac30e8255023909262a382491bca1692122c31105fe0c1c32882451821040e0818e58841b2cfc0334203841a080c21b427584060392139c9430572058e012801102c507463f688050fe220343d5848d03a109c60a6892a833b007c00c8023033a3a2212ec55504a508b63d3879f0c0e1e1a10dc2010595) (q (ReplayFast.packedGroup 6 0x17c00f80150c4a188c43980cd00d61b2c0bf81c9102101862ae816501a1016e15c801f00ea0b9465e401980ea006402d82e50572007c65e405b8046007c00a85fd0fd222bc37f84b511522294252857d05ee204445c84e90a1e09fc08a8943116620c453685bb0df90066011801f002a18dc0348635009e007c00a80230c6a18dc03486290ad601d404e8311061e0bfc15c801100320c1c4ad82e500f215ec07083ad0742200c49684390b3e3484691817b037a03c414686a6804722b413880f700b622b400f801500be0c4418782b900220064011856b0af615fc1d983990c3e18ac401895b0606104c2cf80790126025c0bf81c3051636a202dc061003e005406d80f700b603ec2bd8803011a17a40728642811b0af403080db060e03dc00f801501f615ec4018067093a22b404982b912b6006404680970bce032c1dc80d50471032e02f8025003201ac065408d80c2036c07b801f002a03ec2bd880300ce0ae4456895b002200640468a8f105601e2046c0f700c2036c00f801501f615ec40182bd00b6019c24e82b9115a256c008801902fe01e43be8483011903f6131810e81f709c445640f7915a007c15c8b9f05ca2e8a06dc57109fd016e45680db10060acc2aa805a81b70aec00f8015057a10dc18388ad00c2017c18782b90022006428f858f12b6120c2098303011a0ee403c8093012e070c0c6409784ca2072049c01f05720b4a046c2b912b6017c035808c80c322b406d801f0572025c5cf8061057a0e9402d855b1b32024c40140db803e0ae404b814d173e018400a8d1f125615441c988030512348c22788fc812f0b9403a4093803e005418882ff0b5e138a033c01f00ce005203ac01f057232fa033c5e50825018600f82b9174222b41728ba480a7251400fc05f003e014c037820c80a70ccc106404d9b120b6a00fc01f00c22cfc033804d075e1da2026c07500a601340308335003e0af432386430af60234250849d040a1794401408d921e1f7c48e406180a6023404980610296053c3c3406180ea014c02680610c6a024c04680db01f5024e03a8311061e014c0308069013a15ac026820d0af6200c2cf8635060e0e7421c82ff011a007c21980f1026a1394076408d80ea014c02680610c6a01a42fe820d076a0e741d487710ebe1dd43ad87570a8a0fc40fa85851cbd018600f805f0572083412682f500da0234029801f09d60834126806100a601d402686410afa007c0a7845111f10186106805f05720bd4036824d003e0184046c76d0ec612d43a44061841a01d4126801f00c220240b4893680c308341d1824d003e018446288cf096a1fb2030c05304f6083415c82f500a201d40268623072e007c2fe8061122224ec47481810b0a19943628e7680c308341268397003e01843f884b511bd018610682b905ea151403a8053009a01442fe81dc803f01d4029804d0bfa0af415c801f04321224106853900c2191c1d8839705ea01441894061803e086410682bd057212242ae855b0a723a0c158807500a601342fe805f049a143c17a805100da018464e826304d6230c3208397068a058403a8053009a17f40e681d080c3007c10682dd00ea014c02682b905620bd422e850f181e017c18783070152018471483490d4231946e98ca080c331b466588d119b9007e03a8053009a017c15c82bb00c208340a0808d013a007c17a845d00da122c32085eb0bce38ec288408d841a01d402f81b906220bfc2718272803f083402f807500a6013412680f7024a09cc287847d05720bd4054806d02820b74030868f004a00440b5807500a6013418782ff125a11bc15e82bb0046007c32083bb011a36841be838f01fa14d408e8093028635546438d3f007e025a0a1ce7306920004350869705b2334a08ec0530362092c3ec401f80ea014c026846f003e006401184450c46050c12a811d17062dd43df8001072a2dc20a1c68f196232d470487bf0d42000432c8143121a31fa0a1c395086231f2092c20d05ba017c07b82b905ea01b4126807500a601340a08061061e0bfc4968311004a0044092850f028605ac0a386230b3e095461a8cb1196a30dc6da8efd0d41051e03a8053009a017c15d8019060e19041dd808d071e14d405380b0828b233c1f88936828701d4029804d013a11bc15d850f1c76122c5a68b591692111423187be81ef083402f82b905ea01b4028824d00ea014c026814100c20c3c17f892d004a004407b8397028605ac0a2824516760e1a0a2c07500a601342fe878d03de1e3c3cf81dd0e89050e17f88fe81ef01d4029804d061e0bfc4968641011a142c187802301ee19440a24141841a01d4029804d00c20c3c17f892d0af622fc1d7814102f6240c60c414180ea014c026857b041a22fc02f81b90afe0a02049cd591aba323472e8d0080c30ae42ad807500a6013402f82bb041a0eac0dc83a307521904323857d06f60fa4030807500a601342fe85a90de61b8404989010286223a049c07500a601342fe853b04fa15e4111874e80c301d4371405380ea0af415c8025002201840a0820d049a014c2ad848902d607840a34053812600940a4819f00a60834126801100c2058c0f0817102820c3c3128307072210e465340938292067c0298637041a093403083910c4a05040494163833e014c0a48637041a01841c88141049a) (ReplayFast.packedGroup 6 0x368c351869308aa0adc05b839500020b1c237817b1dda318c0a58c70816f060c1958da3030e1aac33986a10d2e1964351866b0d7a115415b817b1dda318c5b18b5f02e231c41e581011afe0fe4481814b07f6043c23785871b8e39cc63a80010006055400f82d9126202dc249892082f7060c1958da305c61a8434b86a30cd61af422a82b717a605ec5948b2b079604046bf83f902960fec1b2836308de161c73984c10d3e000400186b705b237644988e22830f0cac6d186a1030b19643754183994a0cac6d182e3191e2f5472e802d18ca379c076418185ea25a20bdc32b02f2368c1718be282f300ec6004069867e01a20bbc03b17dd05a619f816882eb0f7c065417198e636f464c416b838e2a620b4c3df099a032a08ac4c5120611fc432833b022a08520b1c0ed198905860768d32829f0c946318e4118cd05360768c3c82971af448180ff1afe0f2c25e83fb0b4208520a4c5c71bc5051e18f8f00828b06ec282414398f603b468741418ace15a416b413d89860bea08ac0ff06c20b7408a4133867e0354092c33f1bbe04766c280ca822b16846c1401180220a42067c011019d035e00880d6820f004416440fb8022361a07cc011102903de008842c81e300440bc40eb80221fea072c0111269036e0088e9e81ab00442c840838022020a068c01109e503360088d688197004418c40278022009a060c2f310c9016e00884e50b22016a004c20f001238f2055c3e11d86100204bc6a90d9e3a82049c46b0a190236262850f02ed021e18f8d8f05a101d644a83a305a101a62f5810a80cf24e42ed406185a20d84192844109ca03fc1ff405f8022240c19d847f02760c7c03f8037098a3b841488215020e2244121815b02e5016e0b7816d02b6157c29b405383061c6a027c6030c0e2742026c0b108be02d2012c011030e062c01340238022216c2cb85f6803f0cac02686da803300542a381cd153500560e68a928023004401282b905fe0c3c188801f002a0064011856b009e14e4029809d049a18a430e88030b3e0ea402d821900be05aa02dc04f00b624542a488d280b7013c2a285431189014e0278539004615ac00c801f002a0ae4596880300a6243c45f85af075224bc2a288cc80a7013c01180190a920ea4466404f8046007c00a804f00a618b4314888a80a7013c011801f002a0c4417f82b9004a0044029805b0c4204f4271838502e6343a02dc04f1126014c011856b0032007c00a830f05fe0af415c82bb07520ebc2bd839d082221dc43f864310f60d3c1f88da10ad20d9c6908ba9174e214c35688030b121b440338493093a221a029c0230032007c00a830f05fe0ae418383af0c6e187443f889307520e74208887701f210e41f88d30809f0064027821f044209340118019076a1d22027c05b004615ac00f801506220c3c17f82b9009e075c2a9880300a618742cf8cc5030a086402fc05f04aa23fc609405f83d6008a029c04f03ae008c2b585531006160c14b8019003e005415e82bb075e0e74321828900ce368400c802307520ebc1ce80530ad20af424e830f05fe104400f82b900be34d46928bad1a6e0dfc1c0844b11f2218424c849302e9017e00c802307520ebc1ce80530ad20af424e830f05fe10441da801f0572247424a8491092e2e746918d21089621843af88c104de03143f94053857a127418782ff0822007c15c88ed117a236c47183f11a42125469a404f8032008c00f82b906220bfc1268e890432139466240238032017c02d804f003e0054034863f072e0ae401182ff0622018426e80530ade0bdc2f288030a720ec417a80510bfa0c4a034c02300c2007c00a82bd0a1e127202fc02300b6013c00f80150c8e15f43204023809e008c00c805f0572221c03488f905ea01b407540698046247c02788870446007c00a85fd00b6248c29d8019072e238c2bc86df04ee09641d188c880b7016c030404f80c2007c00a804f0c62081c03480ab0e361da2034c01f002a013c31880231239013e030801f002a0c4417f804f0c4a138a027c01900be0ae4060804f00c2008c00c801f002a17f415e82b905ea01441d183910c7a143c24e891f12461d9c11b88e2809f01840118019003e005418882ff057a013c26e824d0a1e12742d3404f809e007c00c801500be01bc034863b026501a60308023003e005418782ff057218f4208850f198232fc17b845511f1018600f87e4809f0ae417a80188047008c2478019038a093421a4023803e0054188830f05fe0af415c804f031e008c030806909c6085c0e3863b1042240475780750912156c6cb81451a1901d618882ff09c6007c00a86251bf63a2411487cd033a0a9a034c04f031e09743824061895e013a02dc01f002a170c15c8b99173610da027c019003e00542fe805f057a0ae4011804f013a093412e850f05ea202440287cd00da14ec3a4827d044e1b7c3db86c500b612242ae8e4b0fb9016e00f80150bfa0aec71d85830b49013e00f801506220bfc15c83070e0a138c2e1804f1bbe2e6421b404f803e0054103801900be1f3421b81f9010d008e00c805f037209ca00cc023003e005402d8069003218dc31a804e8033008c15e80190c96063c174825d00b622bc00c818f057a192c174806110620874459853b00d222e42c2801f002a17f42bc847b0dbd01a602d80230032)))) (q (q (ReplayFast.packedGroup 6 0x231c02b801f1831028602b8c18803f015c00f8c1c8087015c60e401f856e1a8c6eb832b00ae039c06286a10d761a5c35486c10cee1a4c35e86ab0236113c17280a501ce030426084bd0ce6058c02181630982113c17280570656028400f82d90ace12641c0837f182605dc0a98b5b0542069c25584af022a0b0a050c1630982113c1728057065600046098e910f7e028415081a7095612d408a82d68143015c5ae8b5b02e9010e07380c10ce6113c1728057065617f42878043166a2ccc0588c05137626840bb8175075e0ec416c89cb03ba2502021c50f0ce60b940ed805706560d0c36b8ddf0086007c16c848f09320e042818507036e2a3c59b804506860f1422785d90856045c05085670a1e17f40c1817b0c3e037425789e28087143c1a18ddf0dae17f422782e503b6015c19580010082010c0bb87bf014e02fc2b48b3702e9029e0228343022e029c05081b7151e048c4ef89db01ba0ebc25a89e2824704fc06f8d0708f61992021c50f0686377c36b85fd01ce03041e2844f05ca015c1958b451686010c21585d91862042c03040438082010c0228343078a13a422781db022e048c0bd80a70d0e06dc3808a8f0bbe2794213850105aa27820c1c3430a1e17f41e2844f13762b7c03689df02f610ac52885d9013235da0bdc3c5024604fc3438e6b1a0e1bd42a285a4814b2c9c5e180b50686028c0bc850f08c22f2c4cd82a105ea069c4c7847f031e059c0528b9502d905e64dd89a102c20bd208dc44f05ca0d3435486cf00ae0cac08d8ea118ad046e02b86ab0ce61a8434b86a90cee1a8c349844f05ca039c19582b7018a046c6eb8b5516ae2f2462f84c1018230fc0b18175003e0b6424c838106fe054c0bbc47306ca0b0a0bac44f0002010c0208e9106ca0d8c0a9c51b0cd21a1c06f81230532054a0b1c195053a069a0b0c86507460cea0a7c7e3006e38343e88370807700ec609414b827a22420a1c4c902e904f626387d0822b184c30a842507ee3a92012c0250a31039e02b8c0e81bb275c03789da818b0f2409e40b780ae307a048c0571789023618e881880c3143c713405785ca015c05b810500c200cc20a40619072015c05b806101223192030c0610656060c36d406180ae02dc082844080af023402b8061107203141928f0118dd03160b08c8a80c3023402b80610182338a046c2e5011a015c0308033018a0374081817719810376062805702f234ca062c06100ae0b9404681db19c63654059833b06de0ddc23f831f1c8201fc5ef8b7b03da22c40438ce502f6085428783e50ba5015e17280e700c200cc1958057018a3bb46d186a10cb21bac638810318cd031607380dd00c220e406240e781ba0184019832b08aa0b941a380571072050c07380ed05c6040c5eb40e78066058c0818cac81bb0454172806100ae039c18f814b01ba3c040a7414b85ca061a08ac31f00c20b9402b8e410229050e0598d9518e104561958bd71b6232dc08a8cb880c30b940304059878a111c02c8e3880c332940308839030a050c192814a830b0cac6d1818397aa0b8c64f40619072018418f814b9e023192030c32b1b461aa4367806102963a845f6414b9b6232aa030c32b016e368c35186bd08aa076c18f8c6519522db407d84c507c60f9423a8060816f023405b814b027620920a5c08d016e00d47018c9c816f02dc0c1803b198a014417a81970076023436381db0646240c6ca80b3029607b4663414b96ca03bc07d814b08fa11dc1eb83d910e208443d94183816e00ec64f414b867a0ab453040b7829602dc046888517a5052e05b832b0296060c67f8e0901da1a840c28c78830736545e980a91072318a0a5c0b717d233c4046832300fe052c7808c76829700fc46886bf19de03ac67940b7811a02dc0a5813b110a2f8a09dc6c7006a0c8c481833b08fe04ec204840f01a615ac2b684b709be13143208512829702dc046888517a903be2628ec701f502de1bc808d016e1b1c63381631b2a02a45eb40b797aa0904632408d829602dc02b8c9519c6060c637803f1b7a1afc468865919c23394350808d01dd060e01a8de682f72dec67283430996032a0a5c0b700ae052c0ed831f02f619bc0598441006a0c7c03f8b7b17be338c0f6833b08fe33941b78171116203ec1f385b7042905ee087890319c5052e02b8ca481df386c67340b780ae02dc660405780ae052c05b883901de3244631831f015219ba077c6db0d461af419582b7079635fc25e80c5063e060c06ecf0118e1031663480a91bc1015e0a580b70656015c6488bd31b62326408a8c9680af1b6c35186bd029602dc19582b7079635fc25e817b030611541fc810107f6151436d86a50caa1a8434b86a30cd60cac2608be316fe01540cb888d1ba2000c02b8499069e03bc06280dd047d060e481833b08fe03fc1b083fd042905ee15b832b0db61a8c6bf83cb0cd62f6402a8003198a240c07f81a901dd052e05b818703b6052c05b817b1922051c631417b8656368c35186bd08aa02dc1fc8361101631a476b8cc48297327c6478ca9029636c45ea414b8656368c35186bd08aa0fe41b082d1020219ac03f8b6d17aa32ac02a8479000624c465340b7816e052c0c14171898a05a419f84e5019609842e483dd136205ca0a5c32b192a00ec7048bdf0d423bb432c8dbd18dd02de0c181870656) (q (ReplayFast.packedGroup 6 0x160028041011e025c6ca80c10165001604b8043000a01040488003064a370426284e108fa01fc23b8bbb0266354448180ff007e2434090865d0ce23a9404e8d5681233654020808f0166000c048809d9b8e32c2048c09d064a13142708dc112060104047800304be098471e871b017e0cfc23080a719bd00166ca8041011e000c0488d2905c2001405940919b2a010404780b30a1e00cc0208003000a0b8469782a108ae06bc6588e45020633f202dc46b02dd015e18e8343010211fc26284e501aa0cec1b780371122015c02d4089826204bc38689391d7a079a00ac34309f602446c54005802a0014044809d800632c2044c50f005a0c94262803f066e000c73a8e5909ca118413086e90cb61a64705837d003205b4651401980de01ac28b4005802a143c016832500fe13140b48005035e22ac32f865b0cee1a6420d832509ca0ab42e9833d0a9a073c25784ab1599001619284c500fe0cfc06580f90a1e02740018e5901fe00140b88ca2802b0224287832500fe131404780030b9e031c00a81ad09fa22ac065865f0cb619dc3248699083632c40d6802d08c20b3c237810319be037c25780c308fa005c00c81930ede38f477540c39d06030a00cc1cd159e3b7c568401784b60a1471e81ba802b031c0448003196200b4167850f0b9e040c00a8e83002e1a2c2a781930ede134407e401788c211bc01f833700061ba40d7865f0cee192466f80db01bd005601681030a1e118416785cf08de00fc19b800308fa1ba40d7865f0cb619dc324869919be0504705841b0926037c0c7819501ba139c34581930ede005c00c80fd002a07ec071807903c607640e983a90c9e160c0e6851b069e2a5a06fc1cf09760a5c306861115922c4206ec003035e337c06dc8ab0cb61a6420d84af154a2ac43008aae818f0c9416780ff0a1e027403f84c500060cfc07c816901960f740028e3b008500165c48bbd177e37dc22b82a1035a0012044c07f064a0344262850f09ea16640018089008615b404e832500fe240c6ca82150fa2090c0b680c700de168c035851707820d4c403408980fe0c9401680890a1e027406880c51945031e07b8460818b16642b68e3b08fa0f741aa83590bee11840fd876f1d6e0eda061cef907ce148c24440bf913a141a05bc05510b5029e1508457158902961aa8359076d028606a85d2812f000c60b40918686020427d8023052a0132028c0fb00221012020c0410087000c651404180060104028804301222d84604409180a2000c0488cdb00bf0c7c2208343010200dc769847f06761314440852b11ba08541aa850f01aa174c1218e4102da05cc1f3815900be08040d040918686020401b8b4d189a2d2c23f833b063a131444088dd09ca0d5465880d5057e14dc02bc2c50272056c236849b1dea05ca021c0410006010c636405584121c6c2c040438006305c1778051068602040018ed9098a0c9406583c300aa010c66b4055864a1314481850f1bf616bc6e38ddf09c238ec1f1810e8087240c07f805112b6000c65f802b1082010c329846f0d7a211410a4043805612044204041800601040218c09179e321465884411b22219423f84c500de3b3410a4043806e010c6588055178e2ff4598805f063e11fc19d84c51102040c07d821506de3be418a40558182051c62640418006010463640439696036c76c404180062f740018c171dda32fa01dc4c50a55007e1938a0a8007010c6ee803b0082000c18d801f01ce015c4428373016a0cec7008511092a0bdc4e340418006039c00f80571112317a01dc03b00ae010461d8057003e30fc227832b05ca025c1a640419d2a1aa4367801f00ae0cac0204043803e02da020cea1183d00ee02b82e5083a007c00183e903b60cac01d8c05181639bc1ca86a100821a5c47b80011ce6357c239891a8077116c1ea8081029a0d0419081490fce032c47980c706da389200fc0431072015c0738003098a0c840ed801f01f60f641eb8b3b182238ec75f401f80ae300a001c83900ae300c050801f00ae36c460f832b00ae039c00f82e700060b9402884550d421a5c7168c1d016a00ec230850f02f100ee4cd82f5067611fc1d489b7094e26f2001c05700a202d4051803b05ca0cac17386a10d2e37441be86a30cd611540cb80550006024428a87ff19d6045c6ec8c0c812326844dd8971075e0684118822b1396264c4c082a1055100ee1a1832b05ca0b9c35086971c5a123c04081db01ce015c262803b1676237419d847f07be052a00fc09100ae300c050832b05ca368c35486cf00ae3a8460f82b70656015c073801f08aa0b946d186a30d5219dc3558673014a1a8434b8141018a1af405382fb0982030c59b80be8187076c07f8b3b1822194409684010a66008405c8ac1127902fe05f84551cd60fec2a280c306c6304a061c51b0da219a437680dd0b49029e02b8b3700ae039c05f83cb078e0be415b832b05ca368c35180c50d421a5c0a086ab0ce61aa436086770d2619d422a841d00ae304c6068177025a1ffc2998c21035a0a840e7819101be05540a880dd0186198c05381c102ae09e40d540df87de0fb475884b505850376150815502a2030c06f40bf81823072053c6a10d2e050435186750a361b4c55586b503560e0c73240a5832a0a740e781ad0a66045c096865102a1007e02b8c1b05ca) (ReplayFast.packedGroup 6 0x2f6262807f064a0242024c009067e131402a8ddf01be005c01780b10091005e06f84c5017a037c0898005098a005c10a8c47016a0a844c640a582260cb200bc0df10ca002400b808101d6044c002846f014a135c068c051165e2e845d98bb5177200ac22987be814b037c23e84770012005c0408113098a0294048401781be131400b80bd85ea0c7423f84e4802f131405e8017009a0854057800901be044c4c6833f098a0384068819081c30654068c4fb039225e2026c0df1d56135c06f847d08ee044c0048005015e013205ec0df10ca044c26280bd042a02bc050c0a1018b26740b68193096a268a05ec0df02260024002847708fa005c26b80b31b2a01360d480650e46034200bcdc1064a037c08980ac8013002400b8dfb064a3042010ce3d0361002606f80170a1e137c6fd8305098a27546ef80550186179471d80c5012e00bc192804d0c42189c1528047001201cc058809f004206141ab83ba813f377c02a8097005e011c03980e5004a38f4283821301320e2c06c400980122a3a04bc02f0336057c04b8ebc809b037c00b850f098a27546ef84df1bf6030c2f28e3b00aa0c9474d8b65009a03a403d8397073a191a03dc35f017a027a026c0df018a00bc00b850f098a27546ef84df1bf6030c2f28e3b00aa0c9474d807b0162011403c80e10c8e0e9c1cd80e30099038605880df1c7608ec1d683a1009b0d7c07080bd127a04dc026407b805e01dc03d8046818b131406f80170a1e14ac17a81131bf60296192832c813f0764086402385ea02b200bc0df002e008c3638cbb002e037c01186c71d26001400b80df0046029401785cb0d8e0c8448180ff1e0233dc34d8c7c8047005c19080df000a1314272847708fa069400b8321098a13946e08005188e008c34580b1013e11140b18197000a005c01180b1098a0c8406f84e5013e111423b8c330b72031409a81670822105c1b68251071e167c4ae8bb70f51027e00b8321000a13142728c47004602c46e0868b052e0ab4062809f09f606e204fc321098a027c3a080ca818b037c23e8477000a062204fc0df06421314272847f000a30e4620811b1cce198407f8c070d0a3092011c4c5000a005c19080df09ca311c23e84771b82029405881b7009e15b443887c701a1005e05280df000a13140e0807f064a365448182151e0211846e0846f08fe00a406280230d160ab40b38e41002e065c04f8117038e048a08bc06f01b7017441e80cc818b00a46a08d271a9a320c0ce87bf000238da011c1c1014a037c6ca8029098a085423e83251b821184780807f0046045c06280d08047064c6db876f1c7a07ec0dd80db09f2008a06dc1bd01b507060028c14837f05b40c9804f188d06f652c816a812713140b981e5012506e606885ab028106de0178db70ede139c07188e483631c6c26282fd09ae02fa0d7c10b0a0a0d0c0dd405380a61e020d6ceef1a2d06161ad8184834f3ab45d0419d8ba23502061c4c505fa135c08540a581be0294444811305ea030c19084c5034e1392061c32101be00146ca86c712060ab405980fb0186100c2b5856d033a2ee20d3c0df08fa11dc052888905ea0c840898005034e02bc39181a90ada21c406889a0835302bc0c68193055606420d3c47d08ee0c840d2c0fb03132d2443840a5898a02940c482f5063a13920cfc0df0226137c27a878a831b046c623418981be044c0c68188832b08ac0a54191934a25fc4d3898d0b0a180c124418d898a029410a80b482270b74432895a814b037c002846f08fe0bd44ad818d022606541928d9508c20294059802901f60a6c0c840a581be065423083251b8201fc002846f08fe044c0c6895b05ea06742b680d10b32029471d419d867206445648656832f0a6c068411b823626920cac0b501be11fc4ad82f5031106465728ae30bfe2b82089cd411a922fec69381131a99063606f847f12b60bd423e82ab1b6e11840148a65039a2afa0c5c46100522b7a0c4c4610052266a0c3c2631865061606b838e8307059c09c82311ada1e020c0cd6f064a05c4481412d8a6e07a42e48560815704b4055417f958a073453a417d898a377c26f85c9062905ee1ee82cc82f31cd404841778462079a086c10d04cd05d64c889c5136d058e3dd873c827f032443a813e82af02bc0aac84b1b9e1d4430889d282a728a451c86111419023e0478453089a314a0a8c97b034a26120a6c9bd094e26e20a5c139058a06846b6817f0a1905264b881c712f9051e08682511ac104be035812e824b13ec09241418e22071c38a413f9b6e1ce2006c00d1d6503f609c823101f904ce4c989cb0c0e273a098c9cd139618344c9404389b2010c0b6412f80de0f02092cabf03922a72027c999009e265c4ca409f954e027c554412390a22a1c53b411b934617fc4d34117899e2b245868603158d035623080b501aa07344c741158a6206ec28440fd858a06846b6817c811f31240478c4a81cf2c2c58486071589037e0028ca081bb131428786d7105d036e5318a790c0629ea06ac0b508c225ba063cbb506962e1a053c02d0205025e02380bb004d010e06a874a800b000c02180970066029c00240c381f638cc07740a79c0632c2050c95b030102765ba8b730a6d02460b48124811f11246284041863a131444084e109ca143c0504005800a010a01fc0b31ce9))) (q (ReplayFast.packedGroup 6 0x63c08982f5027202bc6df89a3131a269c3038d411a4e2fec641802b0071008623080290091007e45a84c502e611ac05f401580160014042800901be13140b68015006e2dac00e846b0042007c4818261008203041a18b60804316d42e684a3029d007e06f80150052030406a4015800a037c0428009001600840b6801500fe240c13084d9098a014c203840d019613f4749801e80a7037c0058005010a0024010816d002a240c03f826108c200a402184fd003f29640b58a62802b037c0058005010a0024010846911aa13642628053010203ec00a8055005e33e4619816d032615640428ebf04c2311c2308029003e19445a488ca80ab044c17a80b50141014e06f800b000a00840b68193098a30cc75f8c4708c200a40588155131e13ec52c402382260bd405780c512d100860058005010a002406f84c5002600840118c3280a336fc14a82930a65008e0098ebf0b6e36ac0b68c4708c2090c6cf865102a5008606f819302d9004e19284e0801b00bc26288b509c2235423483050e1a009405f400b898a0014042800909aa136c06f847708fa002c0488081017a02c40bc400b800a021400484d501be002c010800d0b46057c0098023186601fc6ca890300ba01bc03580cd0316061420683be804711fc0d64013801a001404280090042135426d80130b9a11840148023031601bc74380488047001404280090b9a00a423085b7001a168c01084d509b6004c06f847f05ba06740d381110092008c6ca8e410416036a026cc411871008e26a84c51b7e008c186810a8047025c71d400d800a021400484d509b6004c06f84c5001a0144026802300aa0c340298903081a3a4c0bf405380a2135423e80b100a6041c0a44023800a021400480df08fa135426d801300a2008c0104053816204cc65d405189aa1734026c461005205fa024c0b11375008e6df807d0e360512010c0df08fe0bd40898005010a002426a84db002602cc4d04013898a0d0c07d80b7021500363b281df03fa07ec6df81ae80131314004833f0026003428785eb10ce042c030811508ba0372006c4c500420034272402181be003401180130012008402280511d4e08041574021801a004c004833f098a370406380e30f3202c40298140801b008c009800901be003401080451d4e0ab40bb82ae8043037c00683010026002401082ad02ee0abc1438951072e1b52010c0df00120cfc0098023005e003426f8021000a0c9419082ad0162311c0bb87a5055e1ebc14182870126096c1368dc90ca10086017833f098a15ac0c982ab009a148c28f852102fa0afc2d58092801b0c84192830501be008c017801300120cfc262847708fa030c26b856d0be217bc71d80971ce200840068045004a0ab41578507015608cc0ec807304d202640a3402381be044c00484c500460124272808101d6037c002846f08fe0342024c023098a0124272404d8bda0aac35982350a42270c3e9404981be044c004847708fe11f417a804d017a02b2011c01300120cfc26280490046004c00480df00c6135c0b6846904523a9c1574063863a0bd4192804f814a037a011c01300120cfc26280230093060c26280fc80470c7417a832501be044c0028023009a02bc0b68193033e0632011c31d064a037c00bc1130045004e00480130a1e3b42009c009009e005c06f8049098a004c10a800500c613941808b490332066c0228ea7067e3af40338939071a13ec2214063898a004c2728005002e002402780df098a004c10a80451d4e0cfc18080630ada37d43f78099037d018e619870d151e2354022808903ce369c109404f898a004c272801700f201b4031807100de037c0cc819b000a13140098215009200bc004833f060a0c041908c4700f6013c2b685f109ea17bc10987d1071a30cc04f843b01b20e8c05d812c813f033c094815d03b2061a03dc193073a0ebc0c3843908763b2c381406d81be005c03c8199033600142628013042a00240588c4700da013c2b680478be22a3c023891280db037c00b8079033213140098215005e002419f80050ad6064c0c381731c9a11ac6e6806d0a1901e62628009067e037c0098017005e119c00282150e1a11a40588073037e01b62f88a8e8093137c009c0170012037c0028013019201e40228ea7010200bc19f84c51bbe042c2f78e3b012e012403680a30d0501b604080451d4e0cfc2628ddf021617bc71d8097071211dc23e817b017a03ac036809f01ca0d5c03d8c10813f0204006823d013d032600980170012001407084d7018e038c62380c900de04fa070c01700120cfc06f84c51bbe042c02a85ef1c76038406f8009067e13146ef810b0bde38ec23b847d017a004c0028049188e02c4098404983260ea400689068027005c00480df000a004c024807989ae01447808b48809300240098017008a3a9c04080eb01be11f423b802f067e13146ef810b017a05ec2f78e3b012e01e454781fd02b223ac013838906ae01ea009c0df0012001402484d7018e311c07180131b6e05943e4867f030d031e07c80df08fa11dc19f8005098a01fc07580cb02d20f740bd8b6700ef031c5d940138092135c06f8017005e038c00980b100ed038e06f8009067e001426280cb169205ea024c0df08fa11dc00b8009067e13146ef810b00aa17bc71d80bd0092038604b83051b81) (q (ReplayFast.packedGroup 6 0x146c37e83d30d0e178422a83eb053e1852001c011002e00540018009001a00bc009800f0036040c68b40178006002400788fb1a2d003600680030026001468a400d80320024016800d0006004c688834b19da040c682400d8026002400b8019005a380c001801f001a33b200fc33102322e2c0d94017801e005a00dc00f0696000c67d40158006003c6904011802a003e00488850006003c00480310036379c008800880370024622831f015219bc689400f801e0092008c0c11855003e0098003195e008c0108003069600240538c928013004c00880090006003c01a813b1c063412007c00f000634243638d168023002400d8889003100260058021000a003c00181db007200cc00881a30012009c48180ff001e0cbc001801708fe007c6674011804200e40198005001e000c0ed81a300120044013cbb51a4211fc19d8891010e22c428985af042900466ca80b3001e00cc00281a30012240c07f832f064a01fc00181db068211540a18cbd08fe0cec008807507861f9c448401b802a003e1e6800317b6002c010801b065e003c23782ed0056357c1b08109006d006e0108005003600dc1928003065e003c23780391c82009c666403980063282013c00308aa324c0808026806f000c6574029856a23647374027856a384435186bd079635cc6bf402580063332011c00318d500860018c14803b13942e1801c803f111c1e28010803b145400285128037000c6694019800630aa00bc003197900560018c388027000c6684011912a0b441b082dd062d003e01582ed1ce5003608283db06420b3c045801b0166175c095809b0105002e001800519a5002623b813c800b001404280090016143c262800d00260bc2006c0df0382240c07f84c50016143c0348005010a00242e185c10b4232d465880591a39002e00280850012037c00581c10436240a005c0df001a00cc005801500fe03ac002808500120c9419f81431206090c0b680f900223c04011800e802300540068325098a0cfc03f80eb01be00cc005890301f2119c007c181021d0036005800d001e023406f8005010a2d2402b400f801a037c44484c501be003400a831d067e119c002833b10ca0ea401b800b010a002401d801f001e01bc00b8011188d005e06f800d10ca001404280090016005401b831d067e00ec00f800f00de13142338c33090a00e2008c0370022007432681730bde090a008c037063a0cfc0b88040801f037c006833b10ca0ea400280850012155c00a800b098a311c0b0811102ae3b8403284f50fa1003600280850012009c00a833f00160014042800901be131400b802f001a020402280211d4e006400784d9002203ec1ee8199033602145a4802900ce14dc45087d0801f06640cd80451d4e0084040802f067e13146ef8ebd1272019c025806f001e11ac28080d71b56110a00cc33f00321364021816d11aa03e413080250ca21d1a00cc05b13e100360028c47002e037c00280850012002c00a802f001a136400f801900de03e40888c33007201dc5b4403989b2131419f80cb07ba050c07c85c902e214dc3e888a10ca2252c0e48946803300e400280850012037c0058015002e00bc00684d9003e168c26280b1131a268c00c8c4680730014026401f867e13140b6816f0ab2119c00e815b02860472006c0df002e00340cc8005010a00240058015067e00e42628ddf005e138400f830502ba00fc0378c47026617c42f780f1048603d201fc03f0162268201fc0df002e00340cc819b000a0214004800b002a0cfc01c84c51bbe0b740ce80b1008e04ca006c0df0016003400b4039898a1d942d181fb03ce0f3c08a4017802a0cfc0058005010a002406f84c505ea005c040804f09b2050c06583dd00aa0b1409c8023005214dc05a87d10936228477a8af11b1500a62e48c328047080410881a08043064c2d1816c802f0bd408980af131a311c00b84d9004600642d189a280331c8c3088607133603dc4d340158016037c262801500420c946ca89030066006443280d300de017c01f401981be00846ca800b064a240c0028085001200542d18019081e03bc206812f0165006606f8021120603fc0028085001200542d185a108c200e400c811305ea04e46df80290091006600280850012168406f80211b2a240c07f84c50016004c01c8461002a168c0378029003206b409280488033037c01080291b2a00540378005010a00242d0890301fe131400580130072118401985a30b9216dc130817302b60064092805c807335046a680591a91008606f8021002a002c0028085001200e4060834301be00140428009098a04e402b8dbf0402052a01cc08d0b4604e40b08dbf02ae311a010c0050042021400480278b9a30ca010c005186611840108039008a005406f819b005e001404280090b6e172462380810b46014c26c80fb00520144030802706ba0f9c05c80f30a662d2449e4061800a021400480df0b46056c0aa805d80de00640244053805201440734039800a021400480df188e00542d181391b7e118417a8113011e0122010c005186600840028085001200542d1803904ae02c42308029188e055427d81508073118406f8005010a002400a8039005e002c0b9846b0b4602c40148c47029a05d200cc06b00de069c29b801906a60f02024cae1157e181c19c40398b46) (ReplayFast.packedGroup 3 0xb00260c940018015000e0b44002836f06ee13242638000800f11fc0034005803a1382001c0110012000c007800501d900260088009001a000c0768ed7001500260f680088007000c00b8009001e125419b81b5097e2f343784017800a004a000c001013900560008cb08027000466d4011800232fa007c00119b900360008bdc8017000460b40098002332a003c0011945000e6368001804200240098ed70046000400580128003000c1988e6f0d42196401e86a90d821b3c351867505d612fc0da8029024e13b427884ef012a0464090811f0b16125c2488007000206ac6dc8d5f03aa11cc25383510d1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23501 : (runProg 6 (evenMask 217) (s23501,get4 s23501 0) p23501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h24 h38 h52 h56 h74 h80 h85 h86 h88 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4300 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1382 91),Z5085,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,(R Z6871 u54 54),Z2358,Z2358⟩,Z3267⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4530,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1572 27),Z5405,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2587,Z7135,Z2587,Z2587⟩,Z3572⟩,⟨⟨(R u16 Z675 16),Z4664,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u101 Z1891 101),(R Z5811 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,Z7390,Z2850,Z2850⟩,Z3886⟩,⟨⟨(R u91 Z970 91),(R (R Z4834 u8 8) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2188,(R (R (R Z6224 u10 10) u54 54) u74 74),Z2188,Z2188⟩,(R Z3100 u116 116),Z4142⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1400 27),Z5165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R (R (R Z6916 u6 6) u10 10) u74 74),Z2389,Z2389⟩,Z3297⟩,⟨⟨Z348,Z4562,Z348,Z348⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5550,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R (R (R Z7206 u10 10) u18 18) u74 74) u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3689⟩,⟨⟨(R u16 Z733 16),Z4702,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 Z1939 101),(R Z5869 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2932 121),(R Z7735 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4008 u8 8)⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z4864 u8 8) u56 56),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z2259 108),(R Z6536 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3158,Z4182⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4450,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1467 21),Z5191,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2433,(R (R (R Z7001 u6 6) u99 99) u104 104),Z2433,Z2433⟩,Z3313⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨Z1726,Z5714,Z1726,Z1726⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7251 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3750⟩,⟨⟨(R u16 Z780 16),(R (R Z4747 u8 8) u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1999 101),(R (R Z6060 u6 6) u30 30),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2950 57),(R (R Z7775 u99 99) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4046 u8 8)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z4888 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2275 108),(R Z6678 u54 54),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3198,Z4224⟩⟩,⟨⟨⟨Z176,Z4488,Z176,Z176⟩,⟨Z1545,Z5363,Z1545,Z1545⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7036 u6 6),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3390⟩,⟨⟨(R u108 Z600 108),Z4630,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u52 Z1821 52),Z5771,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2802 u86 86),(R (R Z7278 u10 10) u74 74),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3860⟩,⟨⟨Z918,(R Z4781 u8 8),Z918,Z918⟩,⟨Z2117,(R (R Z6102 u10 10) u74 74),Z2117,Z2117⟩,Z2998,Z4098⟩,⟨⟨(R (R Z1329 u18 18) u30 30),(R Z5047 u56 56),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u101 Z2317 101),(R (R Z6759 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3234,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1387 91),(R Z5134 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,(R (R Z6893 u6 6) u104 104),Z2368,Z2368⟩,Z3274⟩,⟨⟨(R Z296 u86 86),(R Z4538 u56 56),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u91 Z1586 91),(R Z5412 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u116 116),Z7158,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3589⟩,⟨⟨Z717,Z4672,Z717,Z717⟩,⟨(R u101 Z1895 101),(R Z5847 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,(R (R Z7522 u18 18) u99 99),Z2856,Z2856⟩,(R Z3978 u8 8)⟩,⟨⟨(R u91 Z980 91),(R Z4846 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z2197 108),(R Z6264 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3112 57),Z4150⟩⟩,⟨⟨⟨Z35,Z4424,Z35,Z35⟩,⟨(R u91 Z1421 91),(R Z5174 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R Z6927 u6 6),Z2404,Z2404⟩,Z3301⟩,⟨⟨Z380,Z4572,Z380,Z380⟩,⟨(R Z1654 u88 88),Z5571,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2650 52),(R (R (R (R Z7212 u10 10) u18 18) u54 54) u74 74),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3694⟩,⟨⟨Z763,(R Z4710 u56 56),Z763,Z763⟩,⟨Z1958,(R (R Z5961 u10 10) u74 74),Z1958,Z1958⟩,⟨(R u121 Z2938 121),(R Z7742 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4020 u8 8)⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),(R Z4869 u8 8),(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u108 Z2263 108),Z6546,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3182 u30 30) u54 54),Z4190⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1496,Z5271,Z1496,Z1496⟩,⟨Z2438,(R (R Z7010 u6 6) u104 104),Z2438,Z2438⟩,Z3326⟩,⟨⟨(R u91 Z541 91),Z4604,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1750,Z5736,Z1750,Z1750⟩,⟨(R u101 Z2734 101),(R (R Z7256 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3763⟩,⟨⟨(R u16 Z789 16),(R Z4756 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6068 u6 6) u99 99),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2954 57),(R Z7786 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4060⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),(R Z4896 u8 8),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R u37 Z2284 37),(R Z6729 u6 6),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3202,(R Z4238 u56 56)⟩⟩,⟨⟨⟨Z182,Z4502,Z182,Z182⟩,⟨(R Z1551 u86 86),Z5377,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u121 Z2516 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3439⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨(R u52 Z1828 52),(R Z5775 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2806,(R (R (R Z7284 u10 10) u54 54) u74 74),Z2806,Z2806⟩,Z3866⟩,⟨⟨Z929,(R Z4789 u8 8),Z929,Z929⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6136 u99 99),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4106 u56 56)⟩,⟨⟨Z1351,Z5065,Z1351,Z1351⟩,⟨Z2329,(R Z6765 u18 18),Z2329,Z2329⟩,Z3241,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1391 91),Z5150,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,(R (R (R (R Z6906 u6 6) u10 10) u30 30) u74 74),Z2376,Z2376⟩,Z3283⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4546,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1596 91),Z5417,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2595 52),(R (R Z7178 u10 10) u74 74),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3632⟩,⟨⟨(R Z721 u80 80),Z4684,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u101 Z1899 101),Z5852,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7533 u18 18) u99 99),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,(R Z3986 u8 8)⟩,⟨⟨(R u52 (R u24 Z996 24) 52),(R Z4853 u8 8),(R u52 (R u24 Z996 24) 52),(R u52 (R u24 Z996 24) 52)⟩,⟨(R u108 Z2251 108),(R Z6380 u18 18),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3136 121),Z4162⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1425 91),Z5180,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,(R (R Z6982 u6 6) u30 30),Z2416,Z2416⟩,Z3305⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4582,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5585,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2657 52),(R (R (R (R Z7240 u10 10) u30 30) u74 74) u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3713⟩,⟨⟨Z770,(R Z4718 u56 56),Z770,Z770⟩,⟨(R u37 Z1962 37),(R Z6000 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2942 121),Z7754,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4028 u8 8)⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z4876 u8 8),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2267 108),(R (R Z6570 u99 99) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187,Z4208⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨Z1529,(R Z5294 u56 56),Z1529,Z1529⟩,⟨(R u16 Z2445 16),(R (R Z7015 u6 6) u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3341⟩,⟨⟨(R u91 Z554 91),Z4614,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1763,Z5751,Z1763,Z1763⟩,⟨Z2781,(R (R (R (R Z7262 u10 10) u54 54) u74 74) u99 99),Z2781,Z2781⟩,Z3833⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4762 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u57 Z2070 57),(R Z6084 u6 6),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2975 121),(R Z7803 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4082⟩,⟨⟨Z1254,(R Z4901 u8 8),Z1254,Z1254⟩,⟨(R u37 Z2296 37),Z6742,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3206,Z4246⟩⟩,⟨⟨⟨Z187,Z4514,Z187,Z187⟩,⟨(R u27 Z1558 27),(R Z5386 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2544 52),(R (R (R Z7050 u10 10) u54 54) u74 74),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3472⟩,⟨⟨Z647,Z4648,Z647,Z647⟩,⟨(R u52 Z1837 52),Z5780,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2830 u56 56),(R (R Z7317 u18 18) u54 54),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3875⟩,⟨⟨Z933,(R (R Z4795 u8 8) u56 56),Z933,Z933⟩,⟨Z2148,(R (R (R Z6200 u10 10) u74 74) u99 99),Z2148,Z2148⟩,(R u121 (R u91 Z3041 91) 121),Z4116⟩,⟨⟨(R Z1357 u74 74),Z5072,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2341,(R Z6839 u99 99),Z2341,Z2341⟩,Z3257,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4402,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1396 27),Z5154,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,(R (R (R Z6911 u6 6) u10 10) u74 74),Z2380,Z2380⟩,Z3292⟩,⟨⟨Z334,Z4554,Z334,Z334⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5535,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u52 Z2604 52),(R (R Z7186 u10 10) u74 74),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3645⟩,⟨⟨(R u16 Z726 16),Z4692,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u101 Z1904 101),Z5861,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2924 57),(R Z7691 u30 30),(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R Z4000 u8 8)⟩,⟨⟨Z1018,(R Z4858 u8 8),Z1018,Z1018⟩,⟨(R u108 Z2255 108),(R Z6494 u30 30),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3143 121),(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4442,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1429 91),(R Z5187 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,(R (R Z6992 u6 6) u99 99),Z2429,Z2429⟩,Z3309⟩,⟨⟨(R u65 Z443 65),Z4588,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5698 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2667 52),(R (R (R Z7246 u10 10) u30 30) u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3724⟩,⟨⟨(R Z774 u80 80),Z4726,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1972 37),(R (R (R Z6034 u6 6) u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2946,(R Z7767 u54 54),Z2946,Z2946⟩,(R Z4038 u8 8)⟩,⟨⟨Z1194,(R Z4884 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2271 108),(R Z6600 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3194,Z4216⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4480,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1536,Z5333,Z1536,Z1536⟩,⟨(R u16 Z2455 16),(R Z7026 u6 6),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3382⟩,⟨⟨Z560,Z4622,Z560,Z560⟩,⟨Z1787,Z5760,Z1787,Z1787⟩,⟨Z2793,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2793,Z2793⟩,Z3841⟩,⟨⟨(R u65 Z859 65),(R Z4766 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u121 Z2102 121),(R Z6096 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2979 121),(R Z7810 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4090⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z4988,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6754 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211,Z4260⟩⟩,⟨⟨⟨Z191,Z4522,Z191,Z191⟩,⟨(R u27 Z1565 27),Z5401,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2577,(R Z7065 u54 54),Z2577,Z2577⟩,Z3563⟩,⟨⟨Z668,Z4656,Z668,Z668⟩,⟨(R u37 Z1885 37),(R Z5785 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2840,(R Z7348 u30 30),Z2840,Z2840⟩,Z3881⟩,⟨⟨(R u27 Z941 27),(R Z4816 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2160,(R (R Z6211 u10 10) u74 74),Z2160,Z2160⟩,(R Z3075 u44 44),Z4126⟩,⟨⟨(R u91 Z1378 91),Z5081,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),(R Z6850 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3262,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4302,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1383 91),Z5105,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,(R (R (R Z6884 u6 6) u10 10) u74 74),Z2359,Z2359⟩,Z3268⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4532,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1580 91),Z5407,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u116 116),(R Z7144 u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3574⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u101 Z1892 101),(R Z5812 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,(R (R Z7512 u18 18) u30 30),Z2853,Z2853⟩,Z3891⟩,⟨⟨(R u91 Z971 91),(R Z4840 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2193 u44 44),(R (R Z6228 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3105,Z4144⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4416,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1401 27),(R Z5168 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,(R (R Z6921 u6 6) u30 30),Z2392,Z2392⟩,Z3298⟩,⟨⟨Z349,Z4564,Z349,Z349⟩,⟨Z1636,(R Z5555 u56 56),Z1636,Z1636⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R (R Z7207 u10 10) u18 18) u74 74) u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3690⟩,⟨⟨(R u16 Z734 16),Z4704,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u101 Z1940 101),(R Z5870 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2933 121),(R Z7736 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4010 u8 8)⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z4865 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u108 Z2260 108),(R Z6538 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3161,Z4184⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1470 u30 30),Z5198,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2434,(R (R Z7004 u6 6) u99 99),Z2434,Z2434⟩,Z3314⟩,⟨⟨(R u27 Z518 27),Z4598,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1733 u38 38),Z5716,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7252 u10 10) u74 74),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3752⟩,⟨⟨(R u16 Z783 16),(R Z4751 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z2000 101),(R Z6061 u6 6),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2951 57),(R Z7782 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4048 u8 8)⟩,⟨⟨(R Z1199 u88 88),(R (R Z4890 u8 8) u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2276,(R Z6713 u6 6),Z2276,Z2276⟩,Z3199,Z4228⟩⟩,⟨⟨⟨Z177,Z4492,Z177,Z177⟩,⟨(R Z1548 u86 86),Z5366,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2488,(R (R Z7037 u10 10) u74 74),Z2488,Z2488⟩,Z3432⟩,⟨⟨(R u108 Z611 108),Z4632,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R Z2803 u86 86),(R (R (R Z7280 u10 10) u54 54) u74 74),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3861⟩,⟨⟨Z923,(R Z4782 u8 8),Z923,Z923⟩,⟨Z2122,(R (R Z6103 u10 10) u74 74),Z2122,Z2122⟩,(R u57 (R u27 Z3003 27) 57),Z4100⟩,⟨⟨(R (R Z1330 u10 10) u30 30),(R Z5051 u56 56),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u101 Z2320 101),(R (R (R Z6761 u10 10) u54 54) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3237,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1388 91),Z5141,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,(R Z6899 u6 6),Z2369,Z2369⟩,Z3276⟩,⟨⟨(R Z297 u86 86),(R Z4540 u56 56),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u91 Z1590 91),(R Z5413 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,(R Z7160 u54 54),Z2592,Z2592⟩,Z3596⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4676,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u101 Z1896 101),(R Z5849 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,(R (R Z7523 u18 18) u104 104),Z2857,Z2857⟩,(R Z3980 u8 8)⟩,⟨⟨(R u91 Z982 91),(R Z4847 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2200 108),(R Z6362 u18 18),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u57 Z3117 57),Z4152⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4426,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1422 91),Z5175,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R (R (R Z6950 u6 6) u18 18) u99 99),Z2406,Z2406⟩,Z3302⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4574 u56 56),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1655 u80 80),(R Z5581 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2651 52),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3696⟩,⟨⟨Z764,(R Z4712 u56 56),Z764,Z764⟩,⟨(R u37 Z1959 37),(R (R Z5963 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2939 121),(R (R Z7745 u54 54) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4022 u8 8)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4873 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2264 108),Z6552,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R (R Z3183 u30 30) u54 54),Z4192⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4462,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1498 u85 85),Z5274,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2439 16),(R (R Z7011 u6 6) u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3331⟩,⟨⟨(R u91 Z544 91),(R Z4606 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1760,Z5737,Z1760,Z1760⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3799⟩,⟨⟨(R u16 Z790 16),(R Z4757 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6070 u6 6) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2956 57),(R Z7789 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4070⟩,⟨⟨(R u24 Z1206 24),(R (R Z4898 u8 8) u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2285 37),(R Z6730 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3203,(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z184,Z4504,Z184,Z184⟩,⟨(R Z1552 u86 86),(R Z5378 u56 56),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u121 Z2529 121),(R (R (R Z7044 u10 10) u74 74) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨(R Z640 u5 5),Z4642,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u52 Z1830 52),Z5776,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2824,(R (R (R Z7290 u10 10) u54 54) u74 74),Z2824,Z2824⟩,Z3868⟩,⟨⟨(R Z930 u86 86),(R Z4790 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R (R Z6178 u10 10) u18 18) u74 74),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4108 u56 56)⟩,⟨⟨(R Z1354 u74 74),Z5066,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2335,(R Z6796 u18 18),Z2335,Z2335⟩,Z3245,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4390,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1393 91),Z5151,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,(R (R (R Z6907 u6 6) u10 10) u74 74),Z2377,Z2377⟩,(R Z3289 u56 56)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4548,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1597 91),Z5510,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2597 52),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3633⟩,⟨⟨(R Z722 u74 74),Z4686,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u101 Z1901 101),(R Z5853 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z7536 u18 18) u54 54) u99 99),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,(R Z3988 u8 8)⟩,⟨⟨(R u52 Z999 52),(R (R Z4855 u8 8) u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2252 108),(R Z6384 u18 18),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3137 121),Z4164⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1426 91),Z5182,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2417,(R (R (R Z6983 u6 6) u30 30) u99 99),Z2417,Z2417⟩,Z3306⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4584,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1659,Z5616,Z1659,Z1659⟩,⟨(R u52 Z2661 52),(R (R (R Z7242 u10 10) u30 30) u74 74),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3716⟩,⟨⟨(R Z771 u80 80),(R Z4720 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1969 37),(R Z6029 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2943 121),(R Z7756 u54 54),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4032 u8 8)⟩,⟨⟨(R u24 Z1158 24),(R Z4880 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2268 108),(R (R Z6572 u99 99) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188,Z4210⟩⟩,⟨⟨⟨Z161,Z4472,Z161,Z161⟩,⟨Z1530,Z5300,Z1530,Z1530⟩,⟨Z2449,(R Z7022 u6 6),Z2449,Z2449⟩,Z3352⟩,⟨⟨(R u91 Z555 91),Z4616,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1773,Z5754,Z1773,Z1773⟩,⟨Z2784,(R (R (R Z7263 u10 10) u74 74) u99 99),Z2784,Z2784⟩,Z3835⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4763 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u121 Z2093 121),(R (R Z6092 u6 6) u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),(R (R Z7805 u54 54) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4084⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z4902 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,(R (R Z6748 u10 10) u74 74),Z2299,Z2299⟩,Z3207,Z4250⟩⟩,⟨⟨⟨Z188,Z4516,Z188,Z188⟩,⟨(R u27 Z1559 27),Z5397,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2555 52),(R (R Z7051 u10 10) u74 74),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3475⟩,⟨⟨Z657,Z4650,Z657,Z657⟩,⟨(R u108 Z1859 108),Z5782,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2834,(R Z7318 u18 18),Z2834,Z2834⟩,Z3876⟩,⟨⟨(R Z934 u86 86),(R Z4797 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u108 Z2154 108),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3052,Z4118⟩,⟨⟨(R Z1358 u74 74),Z5074,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2342,(R Z6840 u104 104),Z2342,Z2342⟩,Z3258,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1397 27),Z5155,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2381,(R (R (R Z6912 u6 6) u10 10) u74 74),Z2381,Z2381⟩,Z3294⟩,⟨⟨Z335,Z4556,Z335,Z335⟩,⟨(R u16 Z1616 16),Z5540,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2633,(R (R Z7187 u10 10) u74 74),Z2633,Z2633⟩,Z3649⟩,⟨⟨(R u16 Z728 16),(R Z4694 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 Z1936 101),(R Z5863 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2929 57),(R Z7695 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4002 u8 8)⟩,⟨⟨Z1029,(R Z4861 u8 8),Z1029,Z1029⟩,⟨(R u108 Z2256 108),(R Z6496 u30 30),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3144 121),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4444,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1430 91),(R Z5188 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,(R Z6996 u6 6),Z2430,Z2430⟩,Z3310⟩,⟨⟨(R u65 Z447 65),Z4590,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5702 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R (R Z7247 u10 10) u30 30) u74 74),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3737⟩,⟨⟨(R Z775 u80 80),Z4728,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1973 37),(R (R (R Z6036 u6 6) u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),(R (R Z7771 u99 99) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4040 u8 8)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R (R Z4885 u8 8) u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2272 108),(R Z6606 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3195,Z4218⟩⟩,⟨⟨⟨Z172,Z4482,Z172,Z172⟩,⟨Z1538,(R Z5336 u56 56),Z1538,Z1538⟩,⟨(R u108 Z2462 108),(R (R Z7028 u6 6) u54 54),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3385⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨Z1788,Z5767,Z1788,Z1788⟩,⟨Z2796,(R (R (R (R Z7269 u10 10) u54 54) u74 74) u104 104),Z2796,Z2796⟩,Z3854⟩,⟨⟨(R u65 Z866 65),(R Z4767 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u121 Z2106 121),(R Z6097 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),(R Z7834 u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4092⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5017 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3219,Z4262⟩⟩,⟨⟨⟨Z192,Z4524,Z192,Z192⟩,⟨(R u27 Z1566 27),Z5402,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2584,(R (R Z7092 u18 18) u54 54),Z2584,Z2584⟩,Z3564⟩,⟨⟨Z669,(R Z4658 u56 56),Z669,Z669⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5787,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2841,(R Z7353 u99 99),Z2841,Z2841⟩,Z3882⟩,⟨⟨(R u27 Z945 27),(R Z4819 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2168 u74 74),(R (R Z6212 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u108 Z3090 108),Z4128⟩,⟨⟨(R u91 Z1379 91),Z5082,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z6855 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3263,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1384 91),(R Z5111 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,(R Z6891 u6 6),Z2361,Z2361⟩,Z3270⟩,⟨⟨(R Z294 u86 86),Z4534,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u91 Z1584 91),(R Z5408 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2589 u116 116),(R (R Z7149 u54 54) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3578⟩,⟨⟨Z706,Z4668,Z706,Z706⟩,⟨(R u101 Z1893 101),Z5815,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2854,(R (R (R Z7513 u18 18) u30 30) u99 99),Z2854,Z2854⟩,(R Z3974 u8 8)⟩,⟨⟨(R u91 Z973 91),(R Z4842 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2194 u44 44),(R (R Z6232 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3106 57),Z4146⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4418,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1403 27),Z5171,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R (R Z6923 u6 6) u99 99),Z2401,Z2401⟩,Z3299⟩,⟨⟨Z350,Z4568,Z350,Z350⟩,⟨Z1645,Z5569,Z1645,Z1645⟩,⟨(R Z2646 u99 99),(R (R (R Z7209 u10 10) u18 18) u74 74),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3691⟩,⟨⟨Z739,Z4706,Z739,Z739⟩,⟨(R u101 Z1941 101),(R Z5871 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),(R Z7739 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4012 u8 8)⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),(R Z4866 u8 8),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z2261 108),(R Z6540 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R (R Z3180 u30 30) u54 54),Z4186⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4454 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1483,Z5202,Z1483,Z1483⟩,⟨Z2435,(R (R (R Z7006 u6 6) u54 54) u99 99),Z2435,Z2435⟩,Z3315⟩,⟨⟨(R u27 Z522 27),Z4600,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1734 u38 38),(R Z5734 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2729 101),(R (R (R Z7254 u10 10) u54 54) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3756⟩,⟨⟨(R u16 Z784 16),(R Z4752 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6063 u6 6),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2952 57),(R (R Z7784 u54 54) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4052⟩,⟨⟨(R Z1200 u85 85),(R Z4891 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z6714 u6 6) u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3200,Z4232⟩⟩,⟨⟨⟨Z178,Z4494,Z178,Z178⟩,⟨Z1549,Z5375,Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R (R (R Z7039 u10 10) u18 18) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3433⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4634 u56 56),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u52 Z1824 52),Z5773,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2804 u86 86),(R (R Z7281 u10 10) u74 74),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3863⟩,⟨⟨Z924,(R Z4783 u8 8),Z924,Z924⟩,⟨Z2134,(R Z6114 u18 18),Z2134,Z2134⟩,(R u57 (R u27 Z3012 27) 57),Z4102⟩,⟨⟨(R (R Z1331 u10 10) u18 18),(R Z5053 u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2322 101),(R (R Z6762 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3239,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1389 91),(R Z5144 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,(R (R (R Z6901 u6 6) u10 10) u74 74),Z2371,Z2371⟩,Z3277⟩,⟨⟨(R Z298 u86 86),Z4542,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1591 91),(R Z5414 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u116 116),Z7165,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3613⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4678 u56 56),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u101 Z1897 101),Z5850,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,(R Z7525 u18 18),Z2858,Z2858⟩,(R Z3982 u8 8)⟩,⟨⟨Z985,(R Z4849 u8 8),Z985,Z985⟩,⟨(R u108 Z2203 108),(R (R Z6366 u18 18) u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3118 57),Z4156⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1423 91),Z5177,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,(R (R Z6953 u6 6) u18 18),Z2411,Z2411⟩,Z3303⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4576 u56 56),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5582 u56 56),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u52 Z2655 52),(R (R (R Z7238 u10 10) u30 30) u74 74),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3707⟩,⟨⟨Z765,(R Z4714 u56 56),Z765,Z765⟩,⟨(R u37 Z1960 37),(R Z5974 u18 18),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2940 121),(R Z7746 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4024 u8 8)⟩,⟨⟨Z1148,(R Z4874 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2265 108),Z6561,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3184 u30 30) u54 54),Z4200⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4466,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1499 u85 85),Z5276,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,(R (R (R Z7013 u6 6) u54 54) u104 104),Z2443,Z2443⟩,Z3337⟩,⟨⟨(R u91 Z548 91),(R Z4608 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1761,Z5740,Z1761,Z1761⟩,⟨(R u101 Z2740 101),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3823⟩,⟨⟨(R u16 Z793 16),(R Z4759 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6072 u6 6) u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),(R Z7790 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4078⟩,⟨⟨(R u24 (R u22 Z1212 22) 24),(R (R Z4899 u8 8) u56 56),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R u37 Z2291 37),(R (R Z6731 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204,Z4242⟩⟩,⟨⟨⟨Z185,Z4510,Z185,Z185⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨Z2537,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2537,Z2537⟩,Z3469⟩,⟨⟨(R Z642 u5 5),Z4644,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1831,Z5778,Z1831,Z1831⟩,⟨(R Z2827 u56 56),(R (R Z7311 u18 18) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3873⟩,⟨⟨(R Z931 u86 86),(R Z4791 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u108 Z2144 108),(R (R (R Z6180 u10 10) u18 18) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4112⟩,⟨⟨Z1355,Z5067,Z1355,Z1355⟩,⟨Z2336,(R Z6804 u18 18),Z2336,Z2336⟩,Z3246,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4394,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨Z2378,(R (R (R (R Z6908 u6 6) u10 10) u74 74) u99 99),Z2378,Z2378⟩,(R Z3290 u56 56)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4550,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1598 91),(R Z5528 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2600 52),(R (R Z7182 u10 10) u74 74),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3635⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4688,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u101 Z1902 101),Z5854,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7537 u18 18) u99 99),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,(R Z3994 u8 8)⟩,⟨⟨(R u52 (R u24 Z1007 24) 52),(R Z4856 u8 8),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u108 Z2253 108),(R (R Z6390 u18 18) u54 54),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3138 121),Z4168⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4438,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1427 91),(R Z5183 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z6986 u6 6) u30 30),Z2418,Z2418⟩,Z3307⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4586,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5671,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2662 52),(R (R (R Z7243 u10 10) u30 30) u74 74),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3718⟩,⟨⟨(R Z772 u80 80),Z4722,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1970 37),(R Z6031 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2944 121),Z7757,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u21 Z1164 21),(R Z4882 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2269 108),(R Z6580 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192,Z4212⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4474,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1532,(R Z5307 u56 56),Z1532,Z1532⟩,⟨(R u16 Z2450 16),(R (R Z7024 u6 6) u54 54),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3353⟩,⟨⟨(R u91 Z557 91),Z4618,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1785,(R Z5757 u56 56),Z1785,Z1785⟩,⟨Z2790,(R (R (R Z7264 u10 10) u74 74) u99 99),Z2790,Z2790⟩,Z3837⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4764 u8 8) u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u121 Z2096 121),(R Z6093 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2977 121),(R Z7806 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4086⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z4903 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R (R (R Z6750 u10 10) u18 18) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3208,Z4252⟩⟩,⟨⟨⟨Z189,Z4518,Z189,Z189⟩,⟨(R u27 Z1560 27),(R Z5399 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,(R (R Z7052 u10 10) u74 74),Z2573,Z2573⟩,Z3519⟩,⟨⟨Z665,Z4652,Z665,Z665⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5783 u56 56),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2837,(R Z7343 u30 30),Z2837,Z2837⟩,Z3879⟩,⟨⟨(R Z935 u86 86),(R Z4798 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u108 Z2155 108),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u52 Z3063 52),Z4120⟩,⟨⟨(R u27 Z1372 27),Z5076,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z6842,Z2345,Z2345⟩,Z3259,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4408 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1398 27),Z5156,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R (R (R Z6914 u6 6) u10 10) u54 54) u74 74),Z2382,Z2382⟩,Z3295⟩,⟨⟨Z346,Z4558,Z346,Z346⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5544,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R (R (R Z7204 u10 10) u18 18) u30 30) u74 74),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3661⟩,⟨⟨(R u16 Z729 16),(R Z4696 u56 56),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 Z1937 101),(R Z5864 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2930 121),(R (R Z7699 u30 30) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4004 u8 8)⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z4862 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u108 Z2257 108),(R Z6533 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3149 121),Z4178⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1446,(R Z5189 u56 56),Z1446,Z1446⟩,⟨Z2431,(R (R Z6998 u6 6) u54 54),Z2431,Z2431⟩,Z3311⟩,⟨⟨(R u65 Z450 65),Z4592,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5703 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,(R (R (R Z7248 u10 10) u74 74) u99 99),Z2700,Z2700⟩,Z3743⟩,⟨⟨Z776,Z4730,Z776,Z776⟩,⟨(R u37 Z1974 37),(R Z6038 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z7773 u54 54) u99 99) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4042 u8 8)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z4886 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2273 108),(R Z6608 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3196,Z4220⟩⟩,⟨⟨⟨Z173,Z4484,Z173,Z173⟩,⟨Z1539,Z5341,Z1539,Z1539⟩,⟨(R u108 Z2467 108),(R Z7029 u6 6),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3386⟩,⟨⟨(R u16 Z582 16),Z4626,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1818,Z5768,Z1818,Z1818⟩,⟨Z2800,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2800,Z2800⟩,Z3858⟩,⟨⟨Z911,(R Z4776 u8 8),Z911,Z911⟩,⟨(R u121 Z2109 121),(R Z6099 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2981 121),Z7835,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4094⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z5020,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3232,Z4264⟩⟩,⟨⟨⟨Z193,Z4526,Z193,Z193⟩,⟨(R u27 Z1570 27),Z5403,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R (R Z7119 u30 30) u99 99),Z2585,Z2585⟩,Z3569⟩,⟨⟨Z670,(R Z4660 u56 56),Z670,Z670⟩,⟨(R u101 Z1889 101),Z5788,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2842,(R Z7354 u104 104),Z2842,Z2842⟩,Z3883⟩,⟨⟨(R u27 Z954 27),(R (R Z4822 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2170,(R (R (R Z6221 u10 10) u54 54) u74 74),Z2170,Z2170⟩,(R u108 Z3094 108),Z4134⟩,⟨⟨(R u91 Z1380 91),Z5083,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R (R Z6860 u54 54) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3264,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4306,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1385 91),Z5112,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,(R (R Z6892 u6 6) u99 99),Z2365,Z2365⟩,Z3271⟩,⟨⟨Z295,Z4536,Z295,Z295⟩,⟨(R u91 Z1585 91),Z5409,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u116 116),(R Z7150 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3579⟩,⟨⟨Z707,Z4670,Z707,Z707⟩,⟨(R u101 Z1894 101),Z5840,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,(R (R (R Z7519 u18 18) u30 30) u54 54),Z2855,Z2855⟩,(R Z3976 u8 8)⟩,⟨⟨(R u91 Z977 91),(R Z4844 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2195 u44 44),(R Z6260 u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z3110 57),Z4148⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1404 27),Z5172,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,(R Z6926 u6 6),Z2403,Z2403⟩,Z3300⟩,⟨⟨Z352,Z4570,Z352,Z352⟩,⟨(R (R Z1653 u80 80) u88 88),Z5570,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2649 52),(R (R (R Z7210 u10 10) u18 18) u74 74),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3692⟩,⟨⟨Z761,Z4708,Z761,Z761⟩,⟨(R Z1957 u104 104),(R Z5956 u6 6),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2936 121),(R Z7740 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4016 u8 8)⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),(R Z4867 u8 8),(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u108 Z2262 108),Z6545,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3181 u30 30),Z4188⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4456 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1495 u85 85),(R Z5204 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,(R (R Z7008 u6 6) u99 99),Z2437,Z2437⟩,Z3316⟩,⟨⟨(R u27 Z531 27),Z4602,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1735 u38 38),Z5735,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z7255 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3757⟩,⟨⟨(R u16 Z787 16),(R Z4754 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6064 u6 6),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),(R Z7785 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4058⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),(R (R Z4894 u8 8) u56 56),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u37 Z2281 37),(R (R Z6723 u6 6) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3201,Z4234⟩⟩,⟨⟨⟨Z181,(R Z4500 u56 56),Z181,Z181⟩,⟨(R Z1550 u86 86),Z5376,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u57 Z2493 57),(R (R (R Z7042 u10 10) u30 30) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3437⟩,⟨⟨Z618,(R Z4636 u56 56),Z618,Z618⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨(R Z2805 u86 86),(R (R Z7282 u10 10) u74 74),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3864⟩,⟨⟨Z925,(R Z4787 u8 8),Z925,Z925⟩,⟨(R Z2138 u44 44),(R Z6134 u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4104⟩,⟨⟨Z1344,Z5063,Z1344,Z1344⟩,⟨Z2325,(R (R Z6763 u10 10) u74 74),Z2325,Z2325⟩,Z3240,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1390 91),Z5148,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R (R (R (R Z6903 u6 6) u10 10) u18 18) u74 74),Z2374,Z2374⟩,Z3280⟩,⟨⟨Z300,Z4544,Z300,Z300⟩,⟨(R u91 Z1592 91),Z5415,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R (R (R Z7174 u10 10) u18 18) u74 74),Z2594,Z2594⟩,Z3620⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4680 u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u101 Z1898 101),Z5851,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2887,(R (R Z7528 u18 18) u54 54),Z2887,Z2887⟩,(R Z3984 u8 8)⟩,⟨⟨Z989,(R Z4852 u8 8),Z989,Z989⟩,⟨(R Z2222 u99 99),(R (R Z6372 u18 18) u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u121 Z3132 121),Z4160⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1424 91),Z5178,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,(R (R (R Z6956 u6 6) u18 18) u54 54),Z2414,Z2414⟩,Z3304⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4580,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5584,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u52 Z2656 52),(R (R (R (R Z7239 u10 10) u30 30) u74 74) u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3708⟩,⟨⟨Z768,(R Z4716 u56 56),Z768,Z768⟩,⟨(R u37 Z1961 37),(R Z5996 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2941 121),(R Z7747 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4026 u8 8)⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),(R Z4875 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2266 108),Z6564,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186,Z4206⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4468,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1527,Z5282,Z1527,Z1527⟩,⟨(R u16 Z2444 16),(R (R Z7014 u6 6) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3339⟩,⟨⟨(R u91 Z550 91),Z4612,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1762,Z5750,Z1762,Z1762⟩,⟨Z2780,(R (R (R Z7260 u10 10) u74 74) u99 99),Z2780,Z2780⟩,Z3824⟩,⟨⟨(R u16 Z796 16),(R Z4761 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u57 Z2067 57),(R Z6078 u6 6),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),(R (R Z7795 u54 54) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4080⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z4900 u8 8) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u37 Z2294 37),(R Z6740 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3205,Z4244⟩⟩,⟨⟨⟨Z186,Z4512,Z186,Z186⟩,⟨(R u27 Z1554 27),Z5381,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z7047 u10 10) u74 74),Z2541,Z2541⟩,Z3470⟩,⟨⟨(R Z643 u5 5),Z4646,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u52 Z1834 52),(R Z5779 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2829 u56 56),(R Z7315 u18 18),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3874⟩,⟨⟨(R Z932 u86 86),(R Z4792 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u108 Z2145 108),(R (R Z6194 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4114⟩,⟨⟨(R Z1356 u74 74),Z5070,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2339,(R Z6833 u30 30),Z2339,Z2339⟩,Z3251,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4396,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1395 27),(R Z5153 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,(R (R (R (R Z6909 u6 6) u10 10) u74 74) u104 104),Z2379,Z2379⟩,Z3291⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4552,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨(R u52 Z2601 52),(R (R (R Z7185 u10 10) u54 54) u74 74),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3642⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨(R u101 Z1903 101),(R Z5857 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2915 57),(R (R Z7688 u30 30) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z3996 u8 8)⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),(R Z4857 u8 8),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u108 Z2254 108),(R (R Z6392 u18 18) u54 54),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3142 121),Z4170⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4440,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1428 91),Z5184,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,(R (R Z6990 u6 6) u30 30),Z2427,Z2427⟩,Z3308⟩,⟨⟨(R u1 Z417 1),Z4587,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5676 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2663 52),(R (R (R (R Z7245 u10 10) u30 30) u54 54) u74 74),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3722⟩,⟨⟨(R Z773 u80 80),Z4724,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1971 37),(R (R (R Z6033 u6 6) u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),Z7761,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z1193,(R Z4883 u8 8),Z1193,Z1193⟩,⟨(R u108 Z2270 108),(R Z6584 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193,Z4214⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4476,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1533,(R Z5308 u56 56),Z1533,Z1533⟩,⟨(R u16 Z2451 16),(R Z7025 u6 6),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3359⟩,⟨⟨(R u91 Z558 91),Z4620,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1786,Z5759,Z1786,Z1786⟩,⟨Z2791,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2791,Z2791⟩,Z3840⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4765 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 Z2100 121),(R Z6095 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2978 121),(R Z7807 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4088⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z4948 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R (R (R Z6753 u10 10) u30 30) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3210,Z4258⟩⟩,⟨⟨⟨Z190,Z4520,Z190,Z190⟩,⟨(R u27 Z1564 27),Z5400,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2574,(R Z7054 u18 18),Z2574,Z2574⟩,Z3550⟩,⟨⟨Z666,Z4654,Z666,Z666⟩,⟨(R u37 Z1879 37),(R Z5784 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,(R (R Z7344 u30 30) u99 99),Z2839,Z2839⟩,Z3880⟩,⟨⟨Z936,(R Z4814 u8 8),Z936,Z936⟩,⟨(R u108 Z2157 108),(R (R Z6209 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u52 Z3070 52),Z4124⟩,⟨⟨(R u27 Z1377 27),Z5078,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,(R (R Z6848 u99 99) u104 104),Z2348,Z2348⟩,Z3260,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4410,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1399 27),(R Z5161 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,(R (R (R Z6915 u6 6) u10 10) u74 74),Z2388,Z2388⟩,Z3296⟩,⟨⟨Z347,Z4560,Z347,Z347⟩,⟨(R u16 Z1625 16),(R Z5547 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2642 u116 116),(R (R (R Z7205 u10 10) u18 18) u74 74),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3663⟩,⟨⟨(R u16 Z732 16),Z4700,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u101 Z1938 101),(R Z5865 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2931 121),(R (R Z7733 u99 99) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4006 u8 8)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z4863 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u108 Z2258 108),(R Z6534 u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3155,Z4180⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4448,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1461 21),Z5190,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2432,(R Z6999 u6 6),Z2432,Z2432⟩,Z3312⟩,⟨⟨(R Z455 u74 74),Z4594,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3746⟩,⟨⟨(R u16 Z778 16),Z4732,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1998 101),(R Z6040 u6 6),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2949 57),(R (R Z7774 u99 99) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4044 u8 8)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z4887 u8 8),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2274 108),(R Z6628 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3197,Z4222⟩⟩,⟨⟨⟨Z175,Z4486,Z175,Z175⟩,⟨Z1542,(R Z5359 u56 56),Z1542,Z1542⟩,⟨(R u108 Z2473 108),(R (R Z7034 u6 6) u54 54),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3388⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4628,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1819,(R Z5770 u56 56),Z1819,Z1819⟩,⟨(R Z2801 u86 86),(R (R (R Z7271 u10 10) u74 74) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3859⟩,⟨⟨Z913,(R Z4777 u8 8),Z913,Z913⟩,⟨Z2112,(R (R Z6101 u10 10) u74 74),Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z7836,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4096⟩,⟨⟨Z1307,(R Z5038 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233,Z4266⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4528,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1571 27),(R Z5404 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2586,(R Z7126 u30 30),Z2586,Z2586⟩,Z3570⟩,⟨⟨Z671,Z4662,Z671,Z671⟩,⟨(R u101 Z1890 101),(R Z5807 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2849,(R Z7359 u54 54),Z2849,Z2849⟩,Z3885⟩,⟨⟨(R u91 Z967 91),(R Z4828 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2181,(R (R (R Z6223 u10 10) u54 54) u74 74),Z2181,Z2181⟩,(R u108 Z3097 108),Z4140⟩,⟨⟨(R u91 Z1381 91),(R Z5084 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),Z6869,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3265,(R Z4298 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23501 ok23501)
