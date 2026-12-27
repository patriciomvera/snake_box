import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 131954482544752) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 882803942785318926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 8707754993589701623822) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11342520453) (lf 3473785) (lf 11342520453) (lf 11342520453)) (node (lf 7449468943) (lf 8855247889082935050268) (lf 7449468943) (lf 7449468943)) (node (lf 5302181903) (lf 1071960072789655603) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 8117459189826991996954) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309074) (lf 1026907585788018718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543145) (lf 9372080988917983051816) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 8117206978352254140424) (lf 15101239497) (lf 15101239497)) (node (lf 139105067180253) (lf 8781587036667273412678) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 900827140340645946) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 9298239987019668127816) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 936833390257324044) (lf 15504007331) (lf 15504007331)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 6778429481) (lf 864785696656195608) (lf 6778429481) (lf 6778429481)) (node (lf 110514274869385) (lf 882803943187972116) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929839) (lf 8707556838504631844884) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1216014783430770703) (lf 878287699444989976) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 167133284139048) (lf 9371972895929856196636) (lf 167133284139048) (lf 167133284139048)) (node (lf 15101206733) (lf 1112519962998456388) (lf 15101206733) (lf 15101206733)) (node (lf 7852433461) (lf 8117450185926272122912) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 1035935127954047016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124059) (lf 864793394579767354) (lf 4094124059) (lf 4094124059)) (node (lf 14832853203) (lf 7305631303900850290696) (lf 14832853203) (lf 14832853203)) (node (lf 14093884496544902529086) (lf 130857722298476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121508719730843) (lf 1026927930309902400) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 891811141637423112) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 12616957964) (lf 134706081079493) (lf 134706081079493)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 9371657643955939688476) (lf 15503515811) (lf 15503515811)) (node (lf 1646729) (lf 891797393312735258) (lf 1646729) (lf 1646729)) (node (lf 9372026984762365821102) (lf 107762072190996) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1204243) (lf 107212585238552) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 783720904437121064) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 13959299123) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583224) (lf 129753110380576) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10268876937) (lf 125357413204068) (lf 10268876937) (lf 10268876937)) (node (lf 35738221977629) (lf 125355869274212) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441811996) (lf 8707754990291166740488) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16175079617)) (node (node (lf 10551816850933027127310) (lf 1035944475614822484) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1597507) (lf 1112519958971924488) (lf 1597507) (lf 1597507)) (node (lf 15504023721) (lf 1071971067906097164) (lf 15504023721) (lf 15504023721)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3309935) (lf 10134610055) (lf 10134610055)) (node (lf 1540269) (lf 900814493943660572) (lf 1540269) (lf 1540269)) (node (lf 1925315) (lf 936847139521822752) (lf 1925315) (lf 1925315)) (node (lf 16175177937) (lf 8117288053041151606810) (lf 16175177937) (lf 16175177937))) (node (node (lf 83418980840616371656237074) (lf 1026906486276390940) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515687) (lf 7084387486198430908456) (lf 1515687) (lf 1515687)) (node (lf 134705007206597) (lf 15973376110) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816699) (lf 108864805060676) (lf 17114816699) (lf 17114816699))) (node (node (lf 6862900449933387776138) (lf 1035935128356700206) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021021) (lf 7379562419573154644020) (lf 139100906021021) (lf 139100906021021)) (node (lf 193520556802080) (lf 990869989521211404) (lf 193520556802080) (lf 193520556802080)) (lf 3383707)) (node (node (lf 1318945) (lf 123158389522528) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 120952453488652) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742819) (lf 8707556835206096961550) (lf 7315742819) (lf 7315742819)) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3539273) (lf 548883) (lf 548883)) (node (lf 15100813471) (lf 139651063988344) (lf 15100813471) (lf 15100813471)) (node (lf 8486466154191170060422) (lf 936826793187762190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900350637) (lf 120955809267726) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 13490266249) (lf 3219847) (lf 13490266249) (lf 13490266249)) (node (lf 130854635823270) (lf 7379562406379015110684) (lf 130854635823270) (lf 130854635823270)) (node (lf 14027448463) (lf 936856480001851443) (lf 14027448463) (lf 14027448463)) (node (lf 1728691) (lf 114359544709146) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 107212987891742) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 900815594529030190) (lf 8120639529) (lf 8120639529)) (node (lf 123159665344712) (lf 6936642379230459625480) (lf 123159665344712) (lf 123159665344712)) (node (lf 16980549853) (lf 129755660517446) (lf 16980549853) (lf 16980549853))) (node (node (lf 51129505521677) (lf 1026922978950807610) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 98415417589768) (lf 4228341807) (lf 4228341807)) (node (lf 7315693667) (lf 1071941381091704844) (lf 7315693667) (lf 7315693667)) (lf 3408153))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 160535408967684) (lf 783709906099617816) (lf 160535408967684) (lf 160535408967684)) (node (lf 1646791) (lf 936847138716516372) (lf 1646791) (lf 1646791)) (node (lf 62129856700463) (lf 7305631310497920057364) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13892968591) (lf 878297595049787416) (lf 13892968591) (lf 13892968591)) (node (lf 417811) (lf 1134992876326813724) (lf 417811) (lf 417811)) (node (lf 16175079633) (lf 990900781685899334) (lf 16175079633) (lf 16175079633)) (node (lf 16443547861) (lf 7674737335355692335136) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143619751945) (lf 1135014319756378152) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844221082) (lf 1135009372222488634) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 8781370829800298774536) (lf 16846119067) (lf 16846119067)) (lf 17114816703)) (node (node (lf 846764701413228692) (lf 1135014321366990912) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 936847137911209992) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 990899676335603724) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 6862945485923151052828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 1112503467505221658) (lf 876635) (lf 876635)) (node (lf 62129856946257) (lf 8707754996888236507156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 878288799225069596) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 900814494748966952) (lf 516153) (lf 516153)) (node (lf 12544308438262509764628) (lf 1062963873282097232) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615723) (lf 107764756545596) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 13087637624) (lf 12416393353) (lf 12416393353)) (node (lf 11658630518499585720348) (lf 138550008840312) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139103322218653) (lf 8707800026287440527368) (lf 139103322218653) (lf 139103322218653)) (lf 1144052859925168320)) (node (node (lf 88521357615247) (lf 1144030866671910996) (lf 88521357615247) (lf 88521357615247)) (node (lf 811075) (lf 98416625664012) (lf 811075) (lf 811075)) (node (lf 16175112393) (lf 15838576652) (lf 16175112393) (lf 16175112393)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 15839232173) (lf 1080958479038808092) (lf 15839232173) (lf 15839232173)) (node (lf 8634058124478226382986) (lf 1112510064977739808) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 958547) (lf 7231970438291049119770) (lf 958547) (lf 958547))) (node (node (lf 86321931657363) (lf 1080971123422527516) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466535) (lf 9297996775047603634216) (lf 1466535) (lf 1466535)) (node (lf 1540295949585891350) (lf 639585914816921608) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 68727732019261) (lf 114362363281476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618172539877081226) (lf 878304193998700596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557073053) (lf 7379562422871689527354) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101304993) (lf 693635708220506124) (lf 15101304993) (lf 15101304993)) (lf 3227913)) (node (node (lf 35736342749209) (lf 1035953271707844708) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412634141899923931268) (lf 417804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876643) (lf 87970459942926) (lf 876643) (lf 876643)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 6641539518842936737816) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 12013649934) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 130851414065166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147336437276676) (lf 3441021) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362461225) (lf 8855337961075482624028) (lf 4362461225) (lf 4362461225)) (node (lf 1712209) (lf 990899676335603763) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 130852219371546) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563207) (lf 878300894658461736) (lf 2080563207) (lf 2080563207)) (node (lf 12416622745) (lf 95669055324206) (lf 12416622745) (lf 12416622745)) (node (lf 123159665246360) (lf 81372987424776) (lf 123159665246360) (lf 123159665246360)) (node (lf 16980353213) (lf 8707854109065387671632) (lf 16980353213) (lf 16980353213))) (node (node (lf 51131384569877) (lf 107214866939962) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341871) (lf 806225706286743560) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 936836688792256524) (lf 7852564549) (lf 7852564549)) (lf 3277083))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 6912548903) (lf 7379562404179991855128) (lf 6912548903) (lf 6912548903)) (node (lf 14027399365) (lf 12013699092) (lf 14027399365) (lf 14027399365)) (node (lf 110620845065368920025317422) (lf 8707583860102396117012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071631) (lf 900827138058944536) (lf 14027071631) (lf 14027071631)) (node (lf 1466515) (lf 8264898036627138740254) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 16577511494) (lf 14430150867) (lf 14430150867)) (node (lf 991351) (lf 8781541979780278698016) (lf 991351) (lf 991351))) (node (node (lf 10330428900450345598984) (lf 107214464712756) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998078618) (lf 1135012670757371968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057755) (lf 103363220307976) (lf 68725987057755) (lf 68725987057755)) (lf 17114833121)) (node (node (lf 990895282651873428) (lf 1026930679290298440) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543137) (lf 990890333439754248) (lf 4362543137) (lf 4362543137)) (node (lf 15504007367) (lf 936857579513495564) (lf 15504007367) (lf 15504007367)) (lf 3326251))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 335881) (lf 8855193845887406506012) (lf 335881) (lf 335881)) (node (lf 1794253) (lf 16577151002) (lf 1794253) (lf 1794253)) (node (lf 1657386792662171728) (lf 8781587009179482718228) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 417831) (lf 1144008874627416104) (lf 417831) (lf 417831)) (node (lf 121510330785989) (lf 14765416540) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523833403) (lf 114361826410556) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738724379) (lf 878304193596047406) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187765) (lf 7822230230848925761582) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344028) (lf 8781641045777941495816) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195139)) (node (node (lf 87421577519247) (lf 1080981571400237142) (lf 87421577519247) (lf 87421577519247)) (node (lf 1859779) (lf 103366105989132) (lf 1859779) (lf 1859779)) (node (lf 131956832239816) (lf 81373390077966) (lf 131956832239816) (lf 131956832239816)) (lf 3522871))) (node (node (node (lf 9740205143286557491204) (lf 3473779) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 385039) (lf 6641611578635998052380) (lf 385039) (lf 385039)) (node (lf 14832738501) (lf 882808893070671932) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395718072385586) (lf 8707709964190497603610) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516339658901) (lf 107213927727134) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023615) (lf 9371810772940340330536) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 990866690986311688) (lf 14430036119) (lf 14430036119)) (node (lf 14020088513050675347548) (lf 8707854102468317904964) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 33537319477275) (lf 1008913530995081268) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905971869) (lf 8486403099391829803072) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843409) (lf 936830091722391564) (lf 1843409) (lf 1843409)) (lf 3244301)) (node (node (lf 53328528777241) (lf 1135032459752079460) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 129749620252684) (lf 56630151028807) (lf 56630151028807)) (node (lf 16846266603) (lf 7674728318260832927758) (lf 16846266603) (lf 16846266603)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 15101075617) (lf 774711505085333528) (lf 15101075617) (lf 15101075617)) (node (lf 1477224663142154248) (lf 1112519959374577678) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9298240007368015970476) (lf 7231817312605183361044) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 167130062766120) (lf 8855446047466539712540) (lf 167130062766120) (lf 167130062766120)) (node (lf 1513271052884099144) (lf 13154312260) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8389566549) (lf 8707709967489032486944) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 864792845361676440) (lf 900818893063913524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8255152219) (lf 7674539163777948139528) (lf 8255152219) (lf 8255152219)) (node (lf 139104127525053) (lf 8781713142954398154832) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914654638235) (lf 954870336271843392) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575583) (lf 846775145363636232) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 1071944679626637324) (lf 130307497681093) (lf 130307497681093)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 1008889887468552216) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 720660606197432346) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 8707709960891962720276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13959807112) (lf 1026904287253135384) (lf 13959807112) (lf 13959807112)) (node (lf 93091568025198314593337364) (lf 8265042151815214858270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 990906273405468723) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 8781587015776552484896) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 116561320181844) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 1026937274816561236) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 107761266884616) (lf 68725718556701) (lf 68725718556701)) (lf 17114603713)) (node (node (lf 34636696870927) (lf 1135017070347386952) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953559225) (lf 12013600776) (lf 12953559225) (lf 12953559225)) (node (lf 131407143297191) (lf 1071965570347876364) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 19998916654) (lf 783720903631814684) (lf 19998916654) (lf 19998916654)) (node (lf 1794255) (lf 882803943993278496) (lf 1794255) (lf 1794255)) (node (lf 1974511) (lf 129752305074196) (lf 1974511) (lf 1974511))) (node (node (lf 46731190542357) (lf 900827138327379996) (lf 46731190542357) (lf 46731190542357)) (node (lf 319511) (lf 6862999535715749363752) (lf 319511) (lf 319511)) (node (lf 14832803989) (lf 1071977665580089436) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 129754989428796) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426501148690) (lf 954870335063883822) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916399665325) (lf 8412670156396781273134) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 666610811518697484) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 855771900802187414) (lf 1026943869671735392) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11953940565910847266882) (lf 108856349188108) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131956832010408) (lf 7231817309306648477710) (lf 131956832010408) (lf 131956832010408)) (lf 3522875))) (node (node (node (lf 10268778631) (lf 3375481) (lf 10268778631) (lf 10268778631)) (node (lf 4228243471) (lf 8855220867485170778140) (lf 4228243471) (lf 4228243471)) (node (lf 5436465223) (lf 990895284127760444) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8117450182627737239578) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 900827138461597726) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 8855446054063609479208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 5682236760618164142088) (lf 14430150809) (lf 14430150809)) (node (lf 14020088509751603462204) (lf 8781713136357328388164) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 51129237069845) (lf 107214464286772) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401697948) (lf 9298113886230101524552) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1859683) (lf 720660604922314764) (lf 1859683) (lf 1859683)) (lf 3162383)) (node (node (lf 10625756950164884652056) (lf 1080990367493259366) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 98531217821735768226848834) (lf 806229005224329230) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 8781532962685419290638) (lf 68727060930661) (lf 68727060930661)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 1135039060579942512) (lf 10805829785) (lf 10805829785)) (node (lf 8486466157489772093634) (lf 891790796242968590) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868452) (lf 8117504219226196017166) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13490004101) (lf 3506553) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 8855274910680699322396) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 1071960077420576828) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 108861986488346) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 1026927928028200990) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 810743601981456430) (lf 4362543129) (lf 4362543129)) (node (lf 15101239449) (lf 78074452492296) (lf 15101239449) (lf 15101239449)) (node (lf 139105067180221) (lf 120959567364166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537319477269) (lf 954870335869190202) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592303) (lf 1035945570093285462) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 990876586591076364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 6778331141) (lf 900814493675225112) (lf 6778331141) (lf 6778331141)) (node (lf 14027399367) (lf 1112496870032703508) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574823) (lf 8781343814799604269076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11745222791) (lf 878288798956634136) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 1080949680529866780) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 936857586157355078) (lf 16174948557) (lf 16174948557)) (node (lf 16980549861) (lf 107762877497376) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1080971124227833896) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 954865387127341114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 7674566185375712411656) (lf 16846135515) (lf 16846135515)) (lf 1720444884832141374)) (node (node (lf 103914654638229) (lf 1035935129564659776) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819226783) (lf 891787500996575240) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 1071960072789655564) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 774711505353768988) (lf 11745419399) (lf 11745419399)) (node (lf 647235) (lf 891811142845382682) (lf 647235) (lf 647235)) (node (lf 9372026984762097385646) (lf 8707745989688981749780) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1543675923) (lf 1135014318682636312) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 810742502201393192) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544308438262509879364) (lf 13960110160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161144) (lf 130852622024736) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 12416393365) (lf 126456924831846) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311925) (lf 1135032461966671972) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733455517) (lf 8781541966586139164680) (lf 121510733455517) (lf 121510733455517)) (lf 139654890127584)) (node (node (lf 10551816850933027094542) (lf 1080980471888609364) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 565315) (lf 98415820259340) (lf 565315) (lf 565315)) (node (lf 16175128777) (lf 14764703756) (lf 16175128777) (lf 16175128777)) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 15839232173) (lf 954857689472204828) (lf 15839232173) (lf 15839232173)) (node (lf 1925339) (lf 1112503467907874848) (lf 1925339) (lf 1925339)) (node (lf 16175177937) (lf 87971265249306) (lf 16175177937) (lf 16175177937))) (node (node (lf 83418980840614172431630340) (lf 1026927927893983260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515671) (lf 7379535391378320605224) (lf 1515671) (lf 1515671)) (node (lf 121510330671253) (lf 15972884590) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372081034554964132026) (lf 8707755023276515573828) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 1080971124630487086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138605) (lf 8412580087702768582708) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401323032608) (lf 9529573388) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424519)) (node (node (lf 18144022470681) (lf 1135030264486920288) (lf 18144022470681) (lf 18144022470681)) (node (lf 125908377182341) (lf 120958292295692) (lf 125908377182341) (lf 125908377182341)) (node (lf 8255283307) (lf 8781343811501069385742) (lf 8255283307) (lf 8255283307)) (lf 3408193)))) (node (node (node (node (lf 1161964988953313284) (lf 3162443) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 10805813401) (lf 1144052856904466556) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 936847138313863182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 8707854072781503954958) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130853629116558) (lf 8855301932278463594524) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040714439) (lf 936856486645727300) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 120956614574106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 1135014319085289502) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 954858790057574446) (lf 8120639513) (lf 8120639513)) (node (lf 1008923978503880856) (lf 7231790284410349322248) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549821) (lf 130855172161606) (lf 16980549821) (lf 16980549821))) (node (node (lf 51131384602653) (lf 1026927929907249210) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341791) (lf 135798812934152) (lf 4228341791) (lf 4228341791)) (node (lf 6778806341) (lf 846764694902669324) (lf 6778806341) (lf 6778806341)) (lf 3424537))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1315106070263562244) (lf 8264952076524132401176) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13490512009) (lf 1112503467102568468) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 7674566191972782178324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574514024582) (lf 878300893584719896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 1144000075715772444) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 1112510067527876678) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16443547829) (lf 8117459193125526880288) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330320810210796666888) (lf 1144021519011135528) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004373065261234) (lf 1144016571477246010) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126020867820241050) (lf 7231970428395444469768) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17114718399)) (node (node (lf 990879889489084564) (lf 954873085252239432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592317) (lf 936823497270362120) (lf 4362592317) (lf 4362592317)) (node (lf 13208400238163494748198) (lf 13153894412) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195179))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 990876586591281178) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7584211053) (lf 8781541973183208931348) (lf 7584211053) (lf 7584211053))) (node (node (lf 10403094675) (lf 878294296783290396) (lf 10403094675) (lf 10403094675)) (node (lf 466983) (lf 1026915284315570216) (lf 466983) (lf 466983)) (node (lf 14832804051) (lf 1071971067906097203) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 8117459208518689669180) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 138551552737404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11658900736126696767516) (lf 139649520484472) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139103053717661) (lf 8781587002582412951560) (lf 139103053717661) (lf 139103053717661)) (lf 139654084690112)) (node (node (lf 105014166282395) (lf 1008923977362178134) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 135800021008396) (lf 1614019) (lf 1614019)) (node (lf 16175112361) (lf 15972810764) (lf 16175112361) (lf 16175112361)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 15839232173) (lf 94568469954588) (lf 15839232173) (lf 15839232173)) (node (lf 14027432133) (lf 10737836064) (lf 14027432133) (lf 14027432133)) (node (lf 1007715) (lf 7305757414586021543962) (lf 1007715) (lf 1007715))) (node (node (lf 99516071190675) (lf 107212853674012) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466519) (lf 9371783751342576058408) (lf 1466519) (lf 1466519)) (node (lf 12618104419007622332438) (lf 720650709317550088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329366109) (lf 8707800059272789360708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8855337977568157040698) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101305041) (lf 720657306387382284) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 53328528793625) (lf 1080989267981631588) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412670170696942895236) (lf 1466380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007723) (lf 8707583856803861233678) (lf 1007723) (lf 1007723)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 12953329817) (lf 7379409281792660979736) (lf 12953329817) (lf 12953329817)) (node (lf 44535120453641) (lf 9530433550) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 8781713106670514438158) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17985282052) (lf 3539325) (lf 17985282052) (lf 17985282052)) (node (lf 7583686697) (lf 9298059818845317169180) (lf 7583686697) (lf 7583686697)) (node (lf 53331750412361) (lf 990899682174271556) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131093) (lf 7231970441589584003104) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 878304193193394216) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 1135002775152721966) (lf 12953526441) (lf 12953526441)) (node (lf 123159531028632) (lf 5903651732698609958920) (lf 123159531028632) (lf 123159531028632)) (node (lf 139104664527069) (lf 8781641085360360095824) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 1135014320964337722) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341855) (lf 693629112828510216) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382426180) (lf 990879885126008844) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3326235))) (node (node (node (lf 106501) (lf 3277149) (lf 106501) (lf 106501)) (node (lf 6912598055) (lf 8265006119719660945432) (lf 6912598055) (lf 6912598055)) (node (lf 114912455598217) (lf 1062947928283119636) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332567638062) (lf 8781370836397368541204) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027071625) (lf 954870333587488792) (lf 14027071625) (lf 14027071625)) (node (lf 1482805) (lf 900814494077878302) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1112518863621029958) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 8117504229121800667168) (lf 1040503) (lf 1040503))) (node (node (lf 10330428900450345582600) (lf 107214867365946) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 1080973873275338824) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 8781496930589865377800) (lf 68725987057749) (lf 68725987057749)) (lf 17114833089)) (node (node (lf 990895282853224596) (lf 1035937878545055816) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11806208975238779568160) (lf 990866692798906376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 990900775847247884) (lf 16040911047) (lf 16040911047)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 11342766217) (lf 756690507358601244) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 1071941381091909658) (lf 1925325) (lf 1925325)) (node (lf 16175194349) (lf 120956211920916) (lf 16175194349) (lf 16175194349))) (node (node (lf 29138736029715) (lf 878304192388087836) (lf 29138736029715) (lf 29138736029715)) (node (lf 417815) (lf 6641611585233067819048) (lf 417815) (lf 417815)) (node (lf 117112149942421) (lf 16577691740) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255266875) (lf 120958896275516) (lf 8255266875) (lf 8255266875))) (node (node (lf 10404368998033204142098) (lf 878307492130979886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187757) (lf 8264952088618760306734) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811278492) (lf 129751499767816) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3227907)) (node (node (lf 105014032031887) (lf 117660831383638) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 107756703342604) (lf 1613893) (lf 1613893)) (node (lf 131956832239784) (lf 8707529813608332689422) (lf 131956832239784) (lf 131956832239784)) (lf 3359035))) (node (node (node (lf 9740205152082650513412) (lf 3506547) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 909359) (lf 7084333436405832597532) (lf 909359) (lf 909359)) (node (lf 15906480325) (lf 1112496872717058108) (lf 15906480325) (lf 15906480325)) (node (lf 2023669) (lf 8781496940485470027802) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 878300893987373086) (lf 117108525703317) (lf 117108525703317)) (node (lf 1368215) (lf 8265042157312772997160) (lf 1368215) (lf 1368215)) (node (lf 1108003719927611542) (lf 9126903816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347516) (lf 8781641078763290329156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51129505521691) (lf 1026927929504596020) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905906333) (lf 8855337980866691924032) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101206689) (lf 990873288056143884) (lf 15101206689) (lf 15101206689)) (lf 3260685)) (node (node (lf 53330676293661) (lf 1135032463510175844) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 130849266098188) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943843) (lf 8117450176030667472910) (lf 16040943843) (lf 16040943843)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773784) (lf 8264898033328603856920) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1477224663142137864) (lf 806229005626982420) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9298226494919463764140) (lf 7674539170375017906196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750407) (lf 3441023) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369155863667130408) (lf 8855464061865049227292) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1513271053890756686) (lf 16577495108) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389566517) (lf 8781496943784004911136) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1080962878159061044) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 8117261021547782684680) (lf 6241869851) (lf 6241869851)) (node (lf 9335178535360133824700) (lf 129757136912476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682651) (lf 963877535526600768) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114341567) (lf 882803942382665736) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 882808885621522444) (lf 16443613413) (lf 16443613413)) (lf 3490079))) (node (node (node (lf 565253) (lf 3440993) (lf 565253) (lf 565253)) (node (lf 11342766215) (lf 1080947481506611224) (lf 11342766215) (lf 11342766215)) (node (lf 1712329) (lf 846761396367941658) (lf 1712329) (lf 1712329)) (node (lf 9372026984762366017742) (lf 7305793440084505690132) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13959954574) (lf 1026927927625547800) (lf 13959954574) (lf 13959954574)) (node (lf 134702859460757) (lf 8855337962174994251806) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995625029) (lf 990906279244038224) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 120957017227296) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 117660831809622) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064504349) (lf 1135023665873649748) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 8707745983091911983112) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980517089)) (node (node (lf 86440483642843358226989070) (lf 1144024269602144328) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953559201) (lf 9127780360) (lf 12953559201) (lf 12953559201)) (node (lf 9076870067985174806694) (lf 990906273405468684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326257))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 19999309870) (lf 810742501396086812) (lf 19999309870) (lf 19999309870)) (node (lf 1925327) (lf 882793495881351200) (lf 1925327) (lf 1925327)) (node (lf 16175194321) (lf 130851816718356) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 7084360464600666636328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 15839158380) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 130854501072956) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008792731) (lf 963877534318641198) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 8855446057362144362542) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555735073) (lf 882783596853706764) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 855771900802187406) (lf 1026943873429831776) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11953868501719538221060) (lf 108863664209932) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131956697792680) (lf 7305604285601620901902) (lf 131956697792680) (lf 131956697792680)) (lf 3277117))) (node (node (node (lf 11342520455) (lf 3408249) (lf 11342520455) (lf 11342520455)) (node (lf 7449600047) (lf 783712105122873372) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1112510066856788028) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 107762474844186) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 954870333990141982) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 1008898683561574440) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 7231763262812585050120) (lf 15101255881) (lf 15101255881)) (node (lf 16980599021) (lf 8117504250012521594950) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537051025421) (lf 1135014320561684532) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401632412) (lf 8855446071655795523656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 846761396367736844) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 10625756967207516225564) (lf 126456924405862) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98530627489893313900199942) (lf 1112473779885522958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 7674737325460087685134) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 1144046259834699888) (lf 106113677910169) (lf 106113677910169)) (node (lf 7896134315035445444742) (lf 891811142040076302) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 114358739402766) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342651529) (lf 3539321) (lf 11342651529) (lf 11342651529)) (node (lf 131404458745999) (lf 9297996768450533867548) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448519) (lf 891820490371940420) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 8781541976481743814682) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 1035935127282958366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 837765199745728558) (lf 8120705081) (lf 8120705081)) (node (lf 14295834777) (lf 8707502788712033533960) (lf 14295834777) (lf 14295834777)) (node (lf 139105067049149) (lf 8707854103567829532742) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129505521685) (lf 963877535123947578) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592287) (lf 1080987063925211232) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 10334978060) (lf 1876069) (lf 1876069)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 160532187643908) (lf 1080958478770372632) (lf 160532187643908) (lf 160532187643908)) (node (lf 14027399367) (lf 891811142442729492) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897071) (lf 6936696429023057936404) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11745353871) (lf 107213927677976) (lf 11745353871) (lf 11745353871)) (node (lf 434227) (lf 9298239962830412316700) (lf 434227) (lf 434227)) (node (lf 15101206729) (lf 1112503470458011718) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 8707745996286051516448) (lf 16980549845) (lf 16980549845))) (node (node (lf 13745439023113) (lf 107213658980392) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 1026922981165400122) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 8117288043145546956808) (lf 14832853147) (lf 14832853147)) (lf 1720444884563640382)) (node (node (lf 121506840682645) (lf 1080971125838446656) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325167) (lf 1112497968739041288) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 891820483057057804) (lf 1892455) (lf 1892455)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3408231) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 6420223628153316507676) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 936833390257528858) (lf 745551) (lf 745551)) (node (lf 9372022478413690945710) (lf 8117459186528457113620) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1812111379) (lf 1144021517937393688) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319574676) (lf 837764099965665320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12544308438262509879316) (lf 13959618640) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 7305793462074738245692) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 131952938975299) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311901) (lf 126455380901990) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 8117504215927661133832) (lf 139103322218709) (lf 139103322218709)) (lf 139654890127552)) (node (node (lf 10551816850382935736334) (lf 116561319755860) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 98416222961676) (lf 581699) (lf 581699)) (node (lf 16175128745) (lf 1062970465587003404) (lf 16175128745) (lf 16175128745)) (lf 3522869))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 1933485) (lf 1008900885000749084) (lf 1933485) (lf 1933485)) (node (lf 1794187) (lf 990879885126164512) (lf 1794187) (lf 1794187)) (node (lf 1974481) (lf 8707583863400931000346) (lf 1974481) (lf 1974481))) (node (node (lf 83418980840616371454885892) (lf 1035935127148740636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023609) (lf 8264979106917989695528) (lf 2023609) (lf 2023609)) (node (lf 9003002017000365523092) (lf 16577839214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 8781541999571487998020) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 107214061633582) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138589) (lf 8855337974269622157364) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101305041) (lf 1062927584632881164) (lf 15101305041) (lf 15101305041)) (lf 3178761)) (node (node (lf 35736342749213) (lf 1144037463741677664) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172896167502018) (lf 120954265763852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 893035) (lf 7231844330904412749838) (lf 893035) (lf 893035)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 6198808653873847435288) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 936826795805245454) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 8781641049076476379150) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171595) (lf 3391869) (lf 1171595) (lf 1171595)) (node (lf 130854635823246) (lf 7822320292945868685340) (lf 130854635823246) (lf 130854635823246)) (node (lf 13893165199) (lf 936856482619195460) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 8707854079378573721626) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 107213927809064) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 1008901985586118702) (lf 12953526453) (lf 12953526453)) (node (lf 123159665344664) (lf 7674512142180183867400) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980484317) (lf 8781713137456840015942) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537050976269) (lf 1035935129162006586) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341883) (lf 639585917299965960) (lf 8523341883) (lf 8523341883)) (node (lf 7852630117) (lf 882793492458504204) (lf 7852630117) (lf 7852630117)) (lf 3490073))) (node (node (node (lf 73733) (lf 3178845) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 8855247886883911794712) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 990873288056397844) (lf 13490512009) (lf 13490512009)) (node (lf 61029808201775) (lf 8117288049742616723476) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10805698697) (lf 878304192119652376) (lf 10805698697) (lf 10805698697)) (node (lf 1532083) (lf 9372080982320913285148) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 13289021510) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 108862389141536) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345598996) (lf 95669055479854) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029082) (lf 900825490133680192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 7305757404690416893960) (lf 1810525) (lf 1810525)) (lf 1148555360443678910)) (node (node (lf 8117414157133615939732) (lf 963880284506996808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575929) (lf 1112503466297262088) (lf 4362575929) (lf 4362575929)) (node (lf 13208400242012120989734) (lf 1062957271447273484) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244331))) (node (node (node (lf 1543626759) (lf 3539303) (lf 1543626759) (lf 1543626759)) (node (lf 2751782921) (lf 7379454319987958022172) (lf 2751782921) (lf 2751782921)) (node (lf 1695949) (lf 990890334647713818) (lf 1695949) (lf 1695949)) (node (lf 7584211025) (lf 8117504222524730900500) (lf 7584211025) (lf 7584211025))) (node (node (lf 10403111059) (lf 107213927710748) (lf 10403111059) (lf 10403111059)) (node (lf 466967) (lf 1080958479844114472) (lf 466967) (lf 466967)) (node (lf 14295916741) (lf 1071971072536854608) (lf 14295916741) (lf 14295916741)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 139651064365182) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227950108) (lf 1144052855360962684) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811344076) (lf 120955406614536) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 138554573062336)) (node (node (lf 88521357582479) (lf 1026938375871692886) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 87968916439052) (lf 1630403) (lf 1630403)) (node (lf 15369576617) (lf 1071986461069115404) (lf 15369576617) (lf 15369576617)) (lf 3473719))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1135001674567352348) (lf 1433647) (lf 1433647)) (node (lf 14832771277) (lf 12013797408) (lf 14832771277) (lf 14832771277)) (node (lf 1007699) (lf 8117414153830718210074) (lf 1007699) (lf 1007699))) (node (node (lf 117108257235091) (lf 1135014318951071772) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564839) (lf 7379562412976084877352) (lf 1564839) (lf 1564839)) (node (lf 1540295949585793046) (lf 882780298318807048) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 68727329366077) (lf 8781587035567761784900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143888236565) (lf 900827139937992756) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915996946589) (lf 8265042170506912530496) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709890896033) (lf 846758097832804364) (lf 123709890896033) (lf 123709890896033)) (lf 3178765)) (node (node (lf 53330676293663) (lf 125353654681700) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172895966150788) (lf 974860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 103363622961166) (lf 16040960235) (lf 16040960235)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 15100813465) (lf 8855148807692109463576) (lf 15100813465) (lf 15100813465)) (node (lf 44535120437257) (lf 16577052686) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167084) (lf 5903651739295679725588) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 17985404941) (lf 3359103) (lf 17985404941) (lf 17985404941)) (node (lf 7583834159) (lf 8412670146501176623132) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192777) (lf 13153894451) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 8117414157129253093408) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 837768498280611892) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 6936669400828223897608) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 129756331606096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 1144021520219095098) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575611) (lf 806229004821676040) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 10737680396) (lf 15906676963) (lf 15906676963)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 6912532487) (lf 8265042148516679974936) (lf 6912532487) (lf 6912532487)) (node (lf 1646789) (lf 1071938082557026324) (lf 1646789) (lf 1646789)) (node (lf 132507192058031) (lf 8117414150532183326740) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10738581640) (lf 963877532842246168) (lf 10738581640) (lf 10738581640)) (node (lf 3825639445) (lf 8264952079822667284510) (lf 3825639445) (lf 3825639445)) (node (lf 14430134419) (lf 1071965574978715718) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 114359947362336) (lf 974951) (lf 974951))) (node (node (lf 10268893333) (lf 107215270019136) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 1135017068803883080) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 7674728314962298044424) (lf 53332555767837) (lf 53332555767837)) (lf 17114734817)) (node (node (lf 1302559) (lf 1080973874818842696) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 1112510063367127048) (lf 12953575613) (lf 12953575613)) (node (lf 16040911015) (lf 13288128524) (lf 16040911015) (lf 16040911015)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 12416524425) (lf 9297915703657241051164) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 846764694902824992) (lf 1679499) (lf 1679499)) (node (lf 16175194349) (lf 8707854076080038838292) (lf 16175194349) (lf 16175194349))) (node (node (lf 46732801122323) (lf 878307490923020316) (lf 46732801122323) (lf 46732801122323)) (node (lf 516135) (lf 7379481348182792060968) (lf 516135) (lf 516135)) (node (lf 14832804037) (lf 1071977664975962163) (lf 14832804037) (lf 14832804037)) (node (lf 17114833147) (lf 8707854098070271393852) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404369013426501156891) (lf 900815592314437678) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187741) (lf 7379562416274619760686) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298154428528259072156) (lf 130851011411976) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 1135024766928781398) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042054213) (lf 107764152565772) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080990369708572840) (lf 8781316789903305113614) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3391803))) (node (node (node (lf 9740205152083657170950) (lf 3539315) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3154436111) (lf 7822203199355556839452) (lf 3154436111) (lf 3154436111)) (node (lf 15906611405) (lf 891816092325429308) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 7305793443383040573466) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190661) (lf 878304192522305566) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023591) (lf 8855337967672552390696) (lf 2023591) (lf 2023591)) (node (lf 15101255893) (lf 1062924286097981448) (lf 15101255893) (lf 15101255893)) (node (lf 14020088513050675216444) (lf 129755526299716) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15944730714125) (lf 1035935128759353396) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084401006900703232156) (lf 900825486644019264) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843361) (lf 9932275724) (lf 1843361) (lf 1843361)) (lf 3293453)) (node (node (lf 53330676293657) (lf 1144039659006836836) (lf 53330676293657) (lf 53330676293657)) (node (lf 56629748359175) (lf 130853897093132) (lf 56629748359175) (lf 56629748359175)) (node (lf 16846282987) (lf 107761669537806) (lf 16846282987) (lf 16846282987)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 783720903363379224) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 846758097833058324) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007367613317292) (lf 8117261028144852451348) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1216014782356905990) (lf 3473791) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 167133283991592) (lf 1026906485001322524) (lf 167133283991592) (lf 167133283991592)) (node (lf 1513271053890756680) (lf 1062957276212330564) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852564565) (lf 7305793446681575456800) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429708439) (lf 1026913083346157608) (lf 14429708439) (lf 14429708439)) (node (lf 34638710399003) (lf 98967590207540) (lf 34638710399003) (lf 34638710399003)) (node (lf 8255135771) (lf 8707556831907562078216) (lf 8255135771) (lf 8255135771)) (node (lf 2089087) (lf 130856648556636) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 1008913531800387648) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325103) (lf 1112496869227397128) (lf 12819325103) (lf 12819325103)) (node (lf 15906676933) (lf 891816085010481164) (lf 15906676933) (lf 15906676933)) (lf 3211553))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 6198817663272125448220) (lf 15503532199) (lf 15503532199)) (node (lf 14027399305) (lf 846775146571595802) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017710) (lf 7674728321559367811092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114359947870344) (lf 1035935126880305176) (lf 114359947870344) (lf 114359947870344)) (node (lf 846777897163571348) (lf 8855446048566051340318) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995624981) (lf 990906275217506384) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023639) (lf 8707854082677108604960) (lf 2023639) (lf 2023639))) (node (node (lf 10805780629) (lf 123158389948512) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 1080987067414872160) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 8781532959386884407304) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980517057)) (node (node (lf 10551681742394114621454) (lf 1008922877850550356) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 12953526433) (lf 16577003528) (lf 12953526433) (lf 12953526433)) (node (lf 16175128805) (lf 13959299084) (lf 16175128805) (lf 16175128805)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 163834346553390) (lf 837764099160358940) (lf 163834346553390) (lf 163834346553390)) (node (lf 1695883) (lf 1112496870838009888) (lf 1695883) (lf 1695883)) (node (lf 16175194321) (lf 6936696432321592819738) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515699) (lf 810740299956912168) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 16577822828) (lf 14295802005) (lf 14295802005)) (node (lf 17114816747) (lf 7674737355146901635140) (lf 17114816747) (lf 17114816747))) (node (node (lf 120407194837147) (lf 1008913530592428078) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399599773) (lf 1008901982096457774) (lf 103916399599773) (lf 103916399599773)) (node (lf 193520556802128) (lf 891790796242665484) (lf 193520556802128) (lf 193520556802128)) (lf 3547567)) (node (node (lf 855771900802154638) (lf 1035951072684589152) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11953940559313576148996) (lf 114361222430732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 7674539167076483022862) (lf 1925227) (lf 1925227)) (lf 3309885))) (node (node (node (lf 13490004103) (lf 3424633) (lf 13490004103) (lf 13490004103)) (node (lf 7449468943) (lf 9297942725255005323292) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 12617932860) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 8781532969282489057306) (lf 2023651) (lf 2023651))) (node (node (lf 6641530511650192507012) (lf 963877533244899358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 1134999473396580392) (lf 3825639449) (lf 3825639449)) (node (lf 15101255833) (lf 7305550239107557474312) (lf 15101255833) (lf 15101255833)) (node (lf 16980599005) (lf 114362497499206) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237069837) (lf 1144021519816441908) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808193998979228) (lf 9298167929425630068808) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 882790193923571724) (lf 15504023779) (lf 15504023779)) (lf 3244303)) (node (node (lf 10805829789) (lf 1135033563021803622) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 806232303759261710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639371844329750628) (lf 8117459183229922230286) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227975))))) (node (node (node (node (node (lf 548871) (lf 3490121) (lf 548871) (lf 548871)) (node (lf 12953329823) (lf 138551552344184) (lf 12953329823) (lf 12953329823)) (node (lf 8486430125394151096454) (lf 1112497969141694478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639781) (lf 8707800029585975410702) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 104465350049934) (lf 9371783744745506291740) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040730831) (lf 1112497972765573188) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 8117504225823265783834) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309060) (lf 1080971123556745246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 864786797510000686) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 5682263782215928414216) (lf 15101141145) (lf 15101141145)) (node (lf 16980549869) (lf 8781641079862801956934) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537319477261) (lf 1008913531397734458) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523358271) (lf 108863664611398) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520133) (lf 1062934181702746124) (lf 59930162520133) (lf 59930162520133)) (lf 3375385))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 160535408869380) (lf 6641611576436974796824) (lf 160535408869380) (lf 160535408869380)) (node (lf 114912455614601) (lf 936830091722645524) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 7231844334202947633172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13892837519) (lf 783709907374686232) (lf 13892837519) (lf 13892837519)) (node (lf 483379) (lf 9372026939125384740892) (lf 483379) (lf 483379)) (node (lf 16174948553) (lf 990900775847247923) (lf 16174948553) (lf 16174948553)) (node (lf 16980549813) (lf 8781532972581023940640) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619768329) (lf 1134999473396146216) (lf 18143619768329) (lf 18143619768329)) (node (lf 138001394393243) (lf 102266125090874) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 87970057289736) (lf 14698569883) (lf 14698569883)) (lf 17114816751)) (node (node (lf 121508719763613) (lf 107215269593152) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325151) (lf 936823494652878856) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219142) (lf 936856480001851404) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3424615) (lf 1543577607) (lf 1543577607)) (node (lf 15503515783) (lf 6641584557038233780252) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 936847139119169562) (lf 876623) (lf 876623)) (node (lf 1974385) (lf 108861583835156) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 711654512359882780) (lf 5570207763) (lf 5570207763)) (node (lf 466995) (lf 864785697729937448) (lf 466995) (lf 466995)) (node (lf 12544308434414017740820) (lf 16577593424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523849851) (lf 8117450201319434911804) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416458905) (lf 131954482970736) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810909) (lf 131952939040880) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 114358336749576) (lf 123709890928797) (lf 123709890928797)) (lf 139654889996480)) (node (node (lf 88521357615255) (lf 1135023667417153620) (lf 88521357615255) (lf 88521357615255)) (node (lf 680003) (lf 135799618306060) (lf 680003) (lf 680003)) (node (lf 15503794345) (lf 1071977664975962124) (lf 15503794345) (lf 15503794345)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 15839232173) (lf 1026915283510263836) (lf 15839232173) (lf 15839232173)) (node (lf 1925259) (lf 990879886938439712) (lf 1925259) (lf 1925259)) (node (lf 1007733) (lf 8781370839695903424538) (lf 1007733) (lf 1007733))) (node (node (lf 83418980840616371656237060) (lf 1080949679992627228) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564851) (lf 837761897721184296) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 1071986465699643500) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 8117504248913009967172) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472885) (lf 8855446060660679245876) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843421) (lf 1071934784021839884) (lf 1843421) (lf 1843421)) (lf 3211529)) (node (node (lf 53328528793629) (lf 1035953267949748324) (lf 53328528793629) (lf 53328528793629)) (node (lf 7822338331541218279556) (lf 135804450734092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909419) (lf 8117288046444081840142) (lf 909419) (lf 909419)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 6198817661073102192664) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 9529876494) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091565) (lf 129751902421006) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 8265042150715703230492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 1112503470323793988) (lf 16040714383) (lf 16040714383)) (node (lf 8389599349) (lf 129752707727386) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080563219) (lf 878297596123529256) (lf 2080563219) (lf 2080563219)) (node (lf 12416622761) (lf 1080959579624177710) (lf 12416622761) (lf 12416622761)) (node (lf 117661972889752) (lf 8117233999950018412552) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980484285) (lf 120960238452816) (lf 16980484285) (lf 16980484285))) (node (node (lf 51129237020685) (lf 1080971125435793466) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 806222407751811080) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 891800691847462924) (lf 7315693637) (lf 7315693637)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 810731503863889944) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 990890334245060628) (lf 14027399365) (lf 14027399365)) (node (lf 110621361578709332567834702) (lf 87970862596116) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14026924169) (lf 878307490654584856) (lf 14026924169) (lf 14026924169)) (node (lf 1466531) (lf 7379454321087469649950) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 13288529990) (lf 5839167571) (lf 5839167571)) (node (lf 1135041811574325428) (lf 8707755003485306273824) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10330428896601853558792) (lf 107214062059566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126003273486450842) (lf 1080969475228827712) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555817045) (lf 8117414143935113560072) (lf 53332555817045) (lf 53332555817045)) (lf 17114833137)) (node (node (lf 990895282853224602) (lf 1008916280780783688) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575905) (lf 990866690986631176) (lf 4362575905) (lf 4362575905)) (node (lf 16040911075) (lf 1071964470836232204) (lf 16040911075) (lf 16040911075)) (lf 3309867))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 466985) (lf 8264898035527627112476) (lf 466985) (lf 466985)) (node (lf 1679555) (lf 10335182874) (lf 1679555) (lf 1679555)) (node (lf 7584194641) (lf 114359142055956) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161240211) (lf 878297595318222876) (lf 14161240211) (lf 14161240211)) (node (lf 516147) (lf 1135001675372658728) (lf 516147) (lf 516147)) (node (lf 14295916693) (lf 1112519963803762768) (lf 14295916693) (lf 14295916693)) (node (lf 8523833435) (lf 8707755018878469062716) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673631771) (lf 878300895061114926) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696718364) (lf 7084360467899201519662) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8265136760400524181660) (lf 8707854069482969071624) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162371)) (node (node (lf 105014166282383) (lf 1035945575126450262) (lf 105014166282383) (lf 105014166282383)) (node (lf 1728707) (lf 135800423710732) (lf 1728707) (lf 1728707)) (node (lf 16174882985) (lf 7674512145478718750734) (lf 16174882985) (lf 16174882985)) (lf 3506487))) (node (node (node (lf 9740061028098481635332) (lf 3424627) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 516143) (lf 1144008873822109724) (lf 516143) (lf 516143)) (node (lf 15906513101) (lf 16577200160) (lf 15906513101) (lf 15906513101)) (node (lf 811091) (lf 103364428267546) (lf 811091) (lf 811091))) (node (node (lf 86321931657349) (lf 1144021518205829148) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564823) (lf 864783495485456424) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 891787497707765768) (lf 14430134471) (lf 14430134471)) (node (lf 68726792364093) (lf 120959433146436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888236557) (lf 954870335466537012) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971885) (lf 8412616123096857378880) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101304993) (lf 882786895388639244) (lf 15101304993) (lf 15101304993)) (lf 3195149)) (node (node (lf 35736342732825) (lf 125357412778084) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 2023436) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 7305793436785970806798) (lf 15906726115) (lf 15906726115)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 711652312061558808) (lf 123708011454617) (lf 123708011454617)) (node (lf 1477220814650114056) (lf 1071955127135223822) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855504637150434525356) (lf 6936669407425293664276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 147336437276676) (lf 3383707) (lf 147336437276676) (lf 147336437276676)) (node (lf 7583834153) (lf 9371909845535072895004) (lf 7583834153) (lf 7583834153)) (node (lf 1513262256791076936) (lf 13154803780) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566565) (lf 103364830920736) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 864790096044884020) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 7231817306008113594376) (lf 6241869907) (lf 6241869907)) (node (lf 139104664395965) (lf 130855843250256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223397525) (lf 900827140743299136) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 1112473779482869768) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 1062937480237678604) (lf 15369789637) (lf 15369789637)) (lf 3359007))) (node (node (node (lf 172037) (lf 3342685) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 8855446045267516456984) (lf 11342766243) (lf 11342766243)) (node (lf 13490495625) (lf 1071955127537877012) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735727) (lf 103364025614356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114359947870344) (lf 1008913529116033048) (lf 114359947870344) (lf 114359947870344)) (node (lf 4094074901) (lf 7379562407478526738462) (lf 4094074901) (lf 4094074901)) (node (lf 8043744303020015894674) (lf 1112519963132674118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 8707800039481580060704) (lf 974935) (lf 974935))) (node (node (lf 10805780631) (lf 109964250415176) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026781) (lf 1008922876307046484) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 8117450172732132589576) (lf 68725987057693) (lf 68725987057693)) (lf 17114734785)) (node (node (lf 18144022454287) (lf 109964249989192) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575585) (lf 9127223304) (lf 12953575585) (lf 12953575585)) (node (lf 15503777959) (lf 1062958370958917644) (lf 15503777959) (lf 15503777959)) (lf 3244337))) (node (node (node (lf 79187223900077411688054791) (lf 3309933) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101166412513416) (lf 9371702679952213475356) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695939) (lf 882793492458659872) (lf 1695939) (lf 1695939)) (node (lf 132507192107217) (lf 8781641052375011262484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004497941) (lf 900805696709787676) (lf 29139004497941) (lf 29139004497941)) (node (lf 516119) (lf 8264925063722461151272) (lf 516119) (lf 516119)) (node (lf 16443482325) (lf 1071977669606621276) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 8781641074365243818044) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426366930962) (lf 900827139535339566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472891) (lf 8855337970971087274030) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976408625308) (lf 8781713103371979554824) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3318163)) (node (node (lf 720663361889681550) (lf 1144031966183538774) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734143692805) (lf 107760126033932) (lf 46734143692805) (lf 46734143692805)) (node (lf 126459139653800) (lf 6936669404126758780942) (lf 126459139653800) (lf 126459139653800)) (lf 3506491))) (node (node (node (lf 9740205152083657170948) (lf 3252619) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449468967) (lf 8412499009715336232988) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 990895278289027123) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7674728324857902694426) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235077) (lf 878307491057238046) (lf 117108257235077) (lf 117108257235077)) (node (lf 2023575) (lf 9298059825442386935848) (lf 2023575) (lf 2023575)) (node (lf 14430150857) (lf 1071931485486940168) (lf 14430150857) (lf 14430150857)) (node (lf 14020088513050138345532) (lf 130855037943876) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33537051025429) (lf 1080971125033140276) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697964) (lf 8265096218100487585864) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101206689) (lf 1071938082556772364) (lf 15101206689) (lf 15101206689)) (lf 3326221)) (node (node (lf 10625612834976808796184) (lf 1144039662764933220) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 56630151012359) (lf 130849870561292) (lf 56630151012359) (lf 56630151012359)) (node (lf 1941613) (lf 8707745986390446866446) (lf 1941613) (lf 1941613)) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 124256760676515) (lf 810742501127651352) (lf 124256760676515) (lf 124256760676515)) (node (lf 13490512069) (lf 846775146168942612) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 84672327663636) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430647814) (lf 3506559) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 167133284139054) (lf 9298185919634883772444) (lf 167133284139054) (lf 167133284139054)) (node (lf 14027432137) (lf 1071964475467087940) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 7674728328156437577760) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 1026927928699289640) (lf 14429642887) (lf 14429642887)) (node (lf 67624193466427) (lf 1135006073687605300) (lf 67624193466427) (lf 67624193466427)) (node (lf 12765696388745191374874) (lf 7231844327605877866504) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1720444884832141422) (lf 8781713149551467921500) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 121506572230805) (lf 1026926277485690944) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325087) (lf 891787497708085256) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 990895278289027084) (lf 16443547845) (lf 16443547845)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 8855148809891132719132) (lf 11745419427) (lf 11745419427)) (node (lf 14027399305) (lf 882803943590625306) (lf 14027399305) (lf 14027399305)) (node (lf 8855513644349823500462) (lf 8117450179329202356244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13959954568) (lf 1080971123154092056) (lf 13959954568) (lf 13959954568)) (node (lf 1098981675520925874) (lf 1008893186003435550) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995510293) (lf 1112510068198965328) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307161204) (lf 8781641058972081029152) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101715094446217) (lf 125355869429860) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1135030262943416416) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788973043740) (lf 108860778528776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980385985)) (node (node (lf 10551816850933027127318) (lf 1026937276360065108) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 869299194305118368) (lf 1071955126732570632) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023753) (lf 1062963868517138444) (lf 15504023753) (lf 15504023753)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 19999309882) (lf 864785696924631068) (lf 19999309882) (lf 19999309882)) (node (lf 1794243) (lf 936836688792412192) (lf 1794243) (lf 1794243)) (node (lf 1974509) (lf 7231844337501482516506) (lf 1974509) (lf 1974509))) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 9297969753449839362088) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 15972810803) (lf 16443416725) (lf 16443416725)) (node (lf 17114816731) (lf 8117459212916736180292) (lf 17114816731) (lf 17114816731))) (node (node (lf 102814874558611) (lf 1026916381881040942) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100906021037) (lf 8855274923874838855732) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401323032608) (lf 936826793187459084) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3358983)) (node (node (lf 855771350710796430) (lf 1080987068958376032) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910645915652) (lf 135803645329420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 84671925010446) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 7449468967) (lf 9371729701549977747484) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 16577429564) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 7674737332057157451802) (lf 2056419) (lf 2056419))) (node (node (lf 7822122132367603810436) (lf 1008913529518686238) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 1144006672785539112) (lf 8120639541) (lf 8120639541)) (node (lf 14430052505) (lf 7674485120582419595272) (lf 14430052505) (lf 14430052505)) (node (lf 16980598973) (lf 8707800060372300988486) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569883) (lf 878307492936286266) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 1080973869785677896) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 891797393312530444) (lf 15369789603) (lf 15369789603)) (lf 3260687)) (node (node (lf 106113677910173) (lf 1144040762276560998) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 1112477078420455438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 108861181181966) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p32970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc21b83e8a0ef11c47568db51e12061c83ac4471b6a3b8404a87751072215c839c58f0bf941c677e906f88f63c2a836c267165d38a67148ecca0a300842344fd59e1240947814e299c523f5477e80b320a141ae464820711a941a61338a68a0cf1a94345506582ce058c2a9839f20a71b6c195502387a21a2a714cfd5204638a40c38db4a047414c81183af20ca22243da829f088e419c2ff885710721dd404a82711ab9419e1388e00a0cb111c428876f0bfe02546db5063862a0efa115c2b3045541867b5884ea0bf36d40bd8e82a0b309b41d4829ea0a7414c82c503584da096a714c4471d523abc6c79035031a411c81d8eab1c52348401a8e9d20830f2c21984e28fb7217c3ed5023a082408c6c7505d8fbe1dda7eacfd520b711f46ff4155888a0552821c17b012940fe26a854e9fab40fc0da844520b2072476690431d063f546da50599d9a3ab4821885710721dd48228db4a0af196439386408f3f217c3cf50558f52221c3d94fd582f63f52417c889105d40fe23e8dff1d9a40fc829c0ad20a334fc78490471b69413e12882a0a07f023424884771d5a0ebc81f88890f6a0a7c136904d8156412e02c80bea07f111c42885ff207d41260658f80a08f00a481d503f9b6e1dbc81f8095030e02b47575045830e0252821c4470bfe3c22820c4470bfe3aba81fc76f10a2111c2ff8d411b6e40f60148092a077111c8145039805201ca81bc165002e0c6c055826d04b940d675790251b1d40ce07f836502053dce0b79009018a3f3a3c8c85f0f21070e04a876d110e1e3c0aac32102a9043e0aa8157021e3dcc0e15031807e022a817c6ff0e161a2a816c05f0842101a815c453089a19642d9863a9fab213c42b888710721e3c3ba8fd4a053406c04950258dde4092813c6590e9940960c985ff20473ce404a5021876e0ef417c501f889e115480ec2b1055e009280dcf390bfd40661288224a02f16cc20f8406a02b048c0fa808b2027092c15050118e9a18dc3a3500f90721ee2806c0351f95402e09f825305f104fe12a813f0115138e020847109c60f9a804c031030202420e6c1cd039e0be2803c2311e45401601880971e7217f2801c83910ad400601f843707d53ffe36386b30c4e1c827fec2ab01e20c441604ffb8aea1d327fcc5851fef194c30948139026112a7fac7ef102d3fce01a8ff18126125c7f7c7770fbe20727f6c5690aa53fae0468fba9fd3024c3b880730ed321dc3b44fa78cbe184a22ec08d08ba02ea44acfa711293f9e3bd8fe5911221427f1cf970571117622a845d011a12ac21e80b486470a9c0a783229fc305cc7efc2a706453f7604280b49fb7225c44a4fd9811a02ea7ebcfc901253f56048800302a51fbe44487ee9fa713541f34fd18cb612aa7e7c1531f9b3cf43b64fcb81220f6c7e4c7770fbe1fda7e3c7fd10ee1df23e0c87f0f813f1606d82b88fa7225c3e946c38d621b0a7e1c3a3050d3ea60898fa89c3305f470c4fc18af6164a689c17d1a253eee1cb8fba9f7f389c6b7816f1c313ef62ca868a83b7076c15c4fbb84720a1a7dcc45d08aa3ede21d84aa9f6b051410d4fb389961a2a7d8c4b109e53ebe00e800f1f5b04f407e4fab874a18fa7d4c6b10d2603bc36088239f4e208a7b9c2db1ee61e627d2c1911b051f161d08fa48ebb1d743e242b9854a0ae240fc88f103d1e367cf812e8eb71ac43c6875b11061b027d3c89710f13e9604782ad0dc20cc27d1c7e510fb21fc43e4fa182623e7e7c48882858b0aac1624f9d8c6e0a2a7cdc2ab061a0b020edc7bf10f5075608a83a703a9075e0eb82ef03b53e560bc8d789c2f385c0be8e348fd31d743f4486b9f2a04c23c5c87f0f15209e413884990d221223b0c76110d619c27ccc7bf0f113e5e3f187bf911e1efa3e3c7610f8e0b6a421c89710853e563c5887f0fc9219e43488669c2b062470a4f938daa1a2a7c8c6ab05853e3e2208f8d828a022a5d0c40f17413e2e0be816f1c5916b635b862507e616b27c4c75b0f193e1e15686b90dc21a2a15fc2ab057d0b0e15582c29f0b05040454f838bca17fa146c89710450a2e14582ed05193e062928162857b0aac15e4f7f94962b6c19d8ae09efb0ab436d832e9ef70c1417f8ada86530ab41944f798d4a1c6a7bbcd631c12064c6f64f7590a61fc643b87f089db1adc2764f7390fe1f2a203c3cd080d046615881191e613dc60198093053a3dbe3b788890f693db618b8f309ed7221c3d4475581261dc43aa87f107b93da63b98f6790be20ca7b2c3c30b1e00ec1ee47578eae1eba7b1c5ed08d13d8609d80fc9ebf00ec1e183dd04523d763fa87a590721e923d5c8890f553d6e13e809e9eb3027c79dcf3b0f553d5e0198f3701253d5633086169ea700ec12884111ea3012c0394f4f8bce09cc12d47f9910e1fe27a6c64b0bf93d2e2f285fc9e9304a40fc4f478f52221c3b64f4580a2027a7a1c09f1e83111c12d4f3f8eda1de644387789e7b221c3c74f3b91121dea79cc85710721dd279bc2271e6b1dc43d1c8770f453cce29986990de920f641f883c81df12bc27440e981d203bc0124f318d7608f417c4f2f87421b841964f2d891e02aa795c6b90c723ca612285ba96c70bfc1828b629e4f13cc08b85129e4b082c0d94b838d6a1adc5c14f238af616a235fc6b10d7d28be17d8303145d2d1635886b51689) (ReplayFast.packedGroup 6 0x1dd43b6876f1072221c44488570f1e1e74300815520ea1614744855904ce074c0e88acf1626033c52f84530e661902589ccc30a9611047b64acf96262cc414983bf04aa2b3a195d04d1f621eea067c5250e121bf4067832b02cd033e01080cf20bd42563dd909120e21b9482681b51f623c542fc8eb5075e331c661808d08ee110c6de8543030e1ddc3b6876f0fbe221c44487f70f1e1e740fb9075024615640aa8e890a4a01dc77480350eaa0f7c20688329f6342447d85045888e097a7d8cea9075e32940da80bf1b6241140c3876f11121e740fb90750246156422085110a2604747d8504da12a11dc2238543209a1dd413688390f5e096a84ac7bb2127424477e5071a0e211fc78b509188f2193c784508184aa0be23e8c2db0fd61f42832c07300de10340918512a08f0c4c1df4fd591363f4e43e86be9edb144c2ed8f6d0ba13f2e2ed85d90afa16ea714c3cb08e210e401f8fd298f70f2c23583e68f771eec714848118f637b27bbc56b0aa5397672e8d8b1af605cc6cf4e5d9cba05bc0c48e6c9cbb3a540be8e5c98f71eec0878e291db2368463d8ed3015e34c4823843b0ae211fc76d865d08ee12ac8348ec908223f526efc767198b22243b74c7b88da11fc76d84770cb610ec63cc56b0955217e63c8c7b05f121561e78468906712e428947bb821e38a42408cc51f96383c3dd816b1822358c7bb817b031a11b42b68ddf1ba2023c29280cb20c91eee2408447088a420470486ef0bfe215442f88330a7e12e46b184470bfe215c41c8775208e025c6818027006a1eec6fa50818ada424a797c2ad1e5d41b6103874a8fe720cc42f87f2a0b341646e1817f1b0941660bd81931d153f2e08780b1198935e637785fe998b38a42408447198a35e47048e0f1bd21bbc0c585ff10ae20e43ba80951ac535e6087857108ee043c7db84771c5211fc662810f1af23f2c229865d20920ebc24f906d077e0b8c17283150a223ec428950498e560a143204fcb888e3c7479090251b9535e675d8ec1088e40946ca4cc5821e1594662483b873220ec0ee432d855a0e7c1964cc5a126043a660ccc1030e05c40c58d82998333040c9817f1af133066c9817b1cc121b64868935052224ba423c2ad065920ee17183be8f770f2c235843307cd1ee615981028f0b0ebc14f410f9c5211e47688e29090211e40878e04895b21fc423410f895a38a423c810f038706d40e48e891b7a05ec22281c2821f38a423c810f0f0a1e6e78781931b791e160b5808d1b7a05ec0c68e892092393a376c7df0f75043e25680ad1c5211e46a3810f1c5211e425686ed1e1e36f478a86ef208d1bb623c883b011a11dc6de8cc3198e3c5482380950dca1dd441c856f0f720a7c13680ab00c6018432c907e821f38a4256808d08f202b437684791a8e0eac1d683a908f236f478a9047005215bc04a86e506721db43b78771110e222443b878f0ece1e140878e89033614942a88f81043612e406080cb0246037c727410f88f23314660804b03c21204222810f02ae0934062806f0f36393a41dc47f08f23c5a3cdc123034a086a256ce2908f212b4768474990da19c2256c4ad1c5211e4376c4471e1e36f48128f148dd320fc3cd44ad8ace12b22c3c3cb0872138a256ce2908f23c5422384ad0bfe215c41c87751c52150e23c8dbd208a3ad2256ce29090211e47028e2920b21bb437486e508fe11e423b808d1e2e36f475a83af030e41143ba876f107222243dc879d053e09b482681b503f6196423c8dbd0f720a84125829f04da111c42b85fd198e330c23f8f1708ee12b47748543212112b62c2847f08f23c5c2c3883b0a5a11dc2218fcb201a118c29187490c7e1cac2565059890211e4702847108a61bb437486e50a5a11fc23c8477088e110c78b8dbd1dd23ad401a83af030e024c3ba876f1072222432c88570f721e742fe8749053e0a842c285870e4e1cac136824b209a18fc0da81fb095a403441dc40d0bb512b632c8cc7198a330425c855d107621fc84a886f095a19c27eac03501263f2422183db0a66127c5bd4e299c523b32428c8511112205a3a4c74920b2190203bc471212101d603b800100e938a67148fd5210141a6332846b20d1425e17783bea1230f2c848854c9f9700d422185530a9a05ac25c8fca9fab3f542b290931fa941a621784aa8a87149422388570bfa161484b854320d1425e1e5855707da01040d450958b5e1d341df82dd061a1abc345509388da11dc7dbc6651f6d424627084d120bd200e43f8802a11f0394846c8770f09422e0628156a11321f441d482590fe2092843c23905114216156832aa107199425550819e061bbc784507d8cb21d0a82fc4690be717d42f9868a9fab38a482f907d088e3f52826c08d209941f66db86ef1b6541d61d781faa0bf38a483a907d0dca36d42b790810a4a417c74180950eda221c3c790831c8e069426c8556a1071114062832102ad420637284450aa615340b581a5033612e404a8e471d0600c4062876d0ee2221c43b878f0f0a055c19e80e4a0fb41d4228847120e241f477e507fa0421d3283ece290dca36d4770803501261ddc3ef87f70ade11f46ff8443015a34fc20a83db097215441079026a0ef081c3a35075a0ee41d4784507b861a0efa83ac4471d5a36d482287751072215c2fe8585030e02fc83a90798796)) (q (ReplayFast.packedGroup 6 0x40288ec8570d1617c4234510da21a40f288dc3cb08e611a2837c5ed0916194c83751078d1616c42e84fc784a2441c221410787fa3f1c7a24101820e0044080511984a2215681e8ddf20711c4e0e480aa8a4f149c345470188ea184c389870110ae2154345510da21a1db288bc1c921554456279850ca22711d42cd859510ae154c2a787011f6544461288fe8a21f0e74420510d8bce1f2a885cddf012144267a991079bbe40f2882c18f097e4032881d03d0eda1de4829488f911e1db2880cf3f1e8943fe383868aa1fb11d487dc70d0c2543e6019809721ef3d1c7a750f58b3a4252879c4bf07b5419e446877b198a025236cc3cd08e6107c2ce8469080e10141f286130b6212c436c9066a1e3107c1f450ef8e9a1d2c36a872ca1db1b6434550eb83fa02aa874c3a10dc21cb27dec59b1f79439e7a09048a1cb21243e443ed808216741f650e39e8e096a1f6c4dd07d9438621a83e8a0a7120c82950df8bda194c30b50dd8be217bc86dc4cd09b61a2a86cc51b02ad435e3fb90d5a0ba0242869c3fb21a30f6c3fc87eca17f00fc26e90bea19f12e406f50cd8ff21d92589c58f162542ce01c90b2a19704f4864c5750a25431e062817902a51dfe3c8877f013943163728600a1871aa42d150c18b66100a092c12500dd42fe21b83e6a17b017c01250bb84e242ec3bd809ea1771eac2f2827104b542e62f287cea127424c1ee50b78d560c4415f50b58f96213a858d0b104b542ce2fe8f75214142c63d88812a15f15d428850ad8882144a855c197213142a6140825aa14f169427383fea14b063c0188096a14717fc224853ca017065c80550a1897e0f7a84fc5a50ba14276430863080133cf428d815700121f2a84dc51b211542660658162a0e3122c837c5b30c7d415e022809ca0a701147ad5049808a027a80bc48d00ca02aa805c0cb01fd401e0498001013d3f3e37083a121093ede13e8f449f17177c13e86329f0310a42034f278b66101a791c0650fd5225e2389094911f1de4446c2711e89157e41e855e911309c404f4887807a402a3aac0350ea921fe35e8f2690ef00c47e7454388f2150a43ac3c31f0121ce247904890e315c47db486f8bea415a09fc03d027d21a635a900690b705d47c546b78d6a3c8a2d5c6b50b55169e35a85a68b531ad42d443db87860f6a1efc3c307bd0f661e183d887bb0f0c1ee44e98d6e13a2077c6b701dd1b0635886c089d71adc27547238d661c8a392c6b30e491c7e359871e8e431acc39043ff878a0ffa1fcc3c507f10ff61e283fc87f70f141fd4841855a414a41fd071101b11e483747eb8916405a3ecc7eb0fb11f7e43f880c8ec721fc3b1475190fe1d423acc7df0eb11ec63ef87b08f4f1f7c3d347938fbe1e4a3c1c7df0f051f3e44487ce8017222400547a191121e8228fc83f0a3d20a641f8828904320fc4104807907e201a41cc8691081201643488048e93223c3a4482b911e22323eac88f0fa9015e44b80568f2f225c3cb47dd90721f723a9c8770ea51ff643b87fc8f97221c3e5474f910e1d3a408c88710b519c643a8670901f21cc338480d90de19c2405c8710ce1147e415851e8897203c22547cf901a112a3e6c81108951f2e405844a85b71f3c16d47c98f9a0b6a3b1c7cb05b51d7e3e482da80af1d7c02b47518ec6015a005c75100151d663ac800a8ea71d4c005474f8e9e002a7a2c4811e89425601f83e8a0030f2c8004fff87223ffa7bdc3091ef50596047816482c3023c0b04167811e059a0b4c08f02d1102e1e6840a88070f342014f2d811a3cb2055c08d015528be1828a2e86630ab4198432f855a0cba396c6b90e59058e0478162896f0f3c25b43e787960f9a160c2ab05813ca635d8f288b771aec2dd4409879a1022202c3cd0809160e1e8858287cb0f2c1f243ed87960fb21f5c3cb07d50fa61e583e8843f0abc10f44f38d7a13ca271c3cb09c52e0e3588b829f9f05d40628fcf012d424e3f78766a123149483ac569207d215e2918856a0cb0f3420e84e2a07f11c481f505f889a11642a7486190722182826c5970b3e1a2a81bc5e520091dbe444876e9f0300d42c787548edf1dbc049405d80b60172767c585049616942ea405d80ba0be23ddcf750bf91ebe25c879a8f1f103c01a878f09311dae3ef876a8f37139c091850a8f1f205c3bbccc50121150e20984988887012c81c41c388761442067c0cf1da21eec23c864f1d9d033e06780ad08861eec8488efd1a8e012c0e18dbd015a351c01480930eea20e43b788890ece1ddc3ef88370f5e11142a1878f0f363c3c29e853f04a212e42ac90648f1f023423b84470336149481b8f808887033c05684770f764244838832b0ade1b9404684431986331c78a8dbd1a8e17e401480930eee1f7c3fb85430336149403b85511dd212e41ef45438052024c3ba88390f5e3a24190904482ab1a8c38d40cf8f76424406790931e1e0cac82681b502a90d3e186831501f9055675a818b075e111405f85430eea1ddc3b6876f10721f7c44388890fba20dc3c7879d069e14fc0aa81f7056612e406d8e890246393c065803d02053ec60948e4e962718043d4c84f110e1ea412d4acf83a20be2195cf0f0dde3c52067c7bb212241c484a904d019e0caa42bc5210d15033e78a8eb5075e331c66180a5036a02343238477088e02fc6de8543030e) (ReplayFast.packedGroup 6 0x1dc43b4876d0ff2012c23f80710f360fea953c47b09314a9644d8722a24301443bc87f92242027a951c5e506421f343ab9214a5430ebc150529f830e025a94ec02f082a0f6a94dc43509aa49aa63cc46d18f14a6602583fca52f11b443852958cee1392949c5710cca1d32948c5710a25435629e90d5106d4a3e3428677251e11ac272528f8d0a19dc2be83e909c94a363878614a447488c04a51b588ea46d28f8c29503f5132623d8e5a859b0bf48f840ef822603ba099c5330d321322095c133059a04aa945c6c70e3d450e0339142a513021418b814aa50f22143604f6d8a26142408b8f6d0bb60b7c042814aa50b06340c08e98a38347040385283885e0f92940c43d24ff0504289527d90fe142293dc04b082201c2024c0490f8d49e6032848d0809430624590c0a4ef120470752758952176a828d05102cd49ce20e83e4a4e311ec3268498a36746cc24c526f8702461a936c481243549ae23883e481ef1a4c36040ed81ee03b40124b15962a49ac52d833514bd49ae58a833706762c5a3c8c0c500621e440ab5269855649a49358b1f067e296a7c0c5b30c7e0a1c590c0651f012c5652e8b1506822c82935d269067a0cec5365269855a0aac5948b15068e297292bc2ad0556495a1bdc1a706f5499e9338b31163e0cd45945267a4ce2c8419e8b16a4cf0ce41a18b14a4cb00bc8499262a49b03e49265263882a00bc0385261806a024a92fc47d013d497632c85daa4b7069c92cc7110aa1495e0d383bb0e220de292ac8150931494e66288170931478632a91e08eb70c2c06d875aa4a3165442b513b806a44ea927c11b00491e463c88773012d493635682c2a4971b1c8fe86f5249320ac44c524788fa0282922c03907b53fde23184511fed490e34a9176a4831f4c445523f8882144291ec0351fae0f6a91dc479093148e635d86b90c7548de0169235808a01ca3aac3c30ea946c614f810f201e46c2919c1771da148c63b68092880313cc20085129fa3121c7e8522f897248a2916c5df08f61f2a915c64f093548a624e85fd081a16141f552278c9617fa912c18f214a488e7b4853aa443485c20788170fde43ca90fc771198a1fc440b83db092e12e42ac85508aaf01441fe45518aa211442ab516f84fa45ba90ec0352385406e80d8096a43701441fd50c78a36431a3f9c7f30a7d1e4e3c98836a4333fbc24d5217881e46e290ac5e504bd484e02583faa4233fd41ed520f82fa483601a80908c3b1a4435f46158c2a114c30e520b804a407411f82f8a413042c0f58130a297010420e914aa40f0e44390425d84e60972902c40f092d480e1e5847108d148063688fdea3ff1a6429c86f4a3fb1b1c39051fb8d320c0c1a18fc48eb71a4c3ad812ca3f30e1c1d951f7870a0eca8fac46b212947ce1b88ffca3e3036c096432d82b60cb28f7c38523db0c1436091eb9f460eca8f4c5750a19479e2238819093147963278542a3c711f424c881d013d47862f68618a3bf19848eec46f0955476e0198092a3b30e9c39651d79e7e3eda8ead1b508c643ea8dac5672369474e372854ca3a3153c2ab85150dca473e3e5884f0bfd47362318616a39716142d2824b0ba54726231854ea27300ac89c51c78996135c89551c5a38a3fbc8dc51c58052470e0c48090a38346dc24b5129828e04dc17c46d78c3a185c36b9128a37f1d4c3b851bd8e1a15bc2a984630c2546ee2f885ef09c21344345481d8f0620728dcc55b092d1e9e3d38858a36f1dac40e5155809600a48aa51b58e1a15328d9c7fd103146c640d8498a35f3ce404951ad9fde024a8d5c51b0f9d46a60188092a34f0a7405091a58ef21eca8d1c27123433dac8bc519f8b6e0be28cec7ab1e9d466e00b808aa3330b8c16f81dc90a7214c3d18226a32f17b4320519588b2029c84c51938d560afa84ed09d0f993d767ae83dca3171044017918aa3231b6c4234f5d9eba089a8c7c58521bd46363b58072a3173d4c2c79092a3131eac12d50b58bca42d42fe51878fa222128c2c03b0b1e0f7a8c1c051090202728c0c4f1080943d621c90f48eff10d43bf517f886a138a8bec27d014145ee1388258a2f3179412d513d82ce44f40b1516980be45a27adc4831eb545de17f86c0a2eb0bcc144517388523c9a7accf59215143ce01c90f2a2e320ac379516f836e120c050863110c21e028b6c0250b0309042c0821ea2d7163c7a65169885a3c9a7a6c5df1e9942061299080a2cf052409c82f8a2cb0c44160516387aa26828b0c283050a0be28afc4e707f145760cf80cb02cd456e1f383e90b2e436a3ecc76111161bca338cfdf0fb219c28acc5590a25455e2b3854ca2ab06048859138a2a7179c12d515180c2018c17c4acf83a62b3a8a7c16703a621028a6c041229711cc3bfc4dd07cd054e28d81b70efe054a322c6410b7a19128a4c143026a0be28a3c5e504be3d1c04a51459e7602827c2c03d1f09450e03482f8a283031406f513f80a212040db816f013a3cfc048513d873e210289dd12f012144e609480709e4f122c7934f4384e23d0a89bc22501a61d4a89acfc9214144ce01a911ea1eb11cc87a512da25a3d12898c0fd0d5a03fa897cfc907b944b63b7877aa25717c4894c5ef0d15449e07e80ff224b1ab415f51238e1a1862890c3fd04da169431f511f911e024a854c5e7215108ae25c83d50456))) (q (q (ReplayFast.packedGroup 6 0xa9401a8799038a3154616c19325cd1f6e153803508ea185c2ee825e869b0a9c152803518ee024c3ba87dd069a06340bd8c2d222e312a3ccc03518ee3194167d3210fb6024a0e2d21d0312156c0e28773082a47147b384450a7907168478fcd05a60b1c16882cf078648740c4855b0ee633148df879f102e485c3a880570f321e1c0e2812f03f14d2690c8090a68f032c0b44c3599aa423c61a53458d7a047417c534386ee056c1be53418d76174a99fc187031231da61ccc391f9a319299ec58526771b9430a4f5d80763d72004c17f0011456e21a915a82a705cc0a944ed8d2a13b2803c47d200d21ae0f4886aa28b0a048a2521788f2485a932c41524c91e460ba8790a37b11d48de51ef8d1e47ba7c5c64b1f154ca601c9328a03300b480c49f1890227c299cc6910d814a7e014929ea20b0f0c88250a1807242822d6c2330b594cde1c393028aaf12042ab525b8ade496a3bfc0410efd48061c69200a13705e484d47bb8f760f72972c36525c94c2e1b3930aa49b0c4492651f38d4e47ca99ac45b0c314c4e2c281ca9feb3fd424c4f478bce4c4a12fc0931e8e097a7facff507b94cc622085da839700d40e55313854e097a8bdc035262645ea997c48518f1483e1cb828ea2631c641924887a35a49c20e5c0930eea1e9499741c780be10ac7c28141007a032c0cb913101fa04fc15f81cb110e13c40e38120910f017c09f88871e621af42044fcd82fa483c7e69330a66712e491e533185520a9c86c51bf855200d48df920c9f573eac31d508f806a0aa415290a5097e423a89ac035226a4292997c2a5006608a2847c18f211e1dc2996c3c320194cae3318618a6530aa415284bf01c94c9e2109094a6271d5c98951f5886647d2992c53f0892180280cc2a520314c8e152803304494c8615382a5030e0ebc1a4517b854e45ea931c04b24c54c7e23c841325310c9629281a10aa9072e0cc83250396058298ec27d1ee14c6e8b3808aa6334b3c7f792de8edf00d43b75317890a1012982cddf00e94bfe0758024a5fb01948b95023879e408a8a0c16d22814bb6016921b84a24aea8c6c273044e0a743d187b6a2ef11ec3248498a21f13d42024feb8a4a066c83a4fd38b3a4a6a7bec473086216741f44f4388e6107472ec59d07c9330601f842107cd27d63f687f70fe21de43b58819013e01cc149849893b30944022802d13b127c6208921a93db10bc27149e788fa46e24ecc0730eca1de43b387ab1e85208e8c687f68c870d7c88744ed821a45dc41184ec8c7b190c22d863c933f032c0b049898d9a1bd249fc6970d9a17e4379469f8d3e0ae248eccc11cb9240635680f922c9238611986250d6d226634887d586121b023e2c30b01ed07564f381d488bb1f9443e86c283ab1f140ea899f123a262422e88e08f8b098449f445d8fca21f44f68357860a1b0a0eac1d513e21ccc4fa835713120e3439f873d0f8a22643ea920108ba081c107930512010d5e04783571ef923861c092fd13b223847f583b291c307544f881f311c20dcc49f491d83aa27c497f893e8f8b07544f8873313ea119e1c692ec83ab27b434781d50f8a3f4c44841d588ce1b9422a891d03aa267c39b86130666099c49f47c5923a07544cf89ed0d1e119c37284550e6e184c39c89d90f8a262436686f50a6e238449f88b986d2099a0eac91d0f8a262419c838125fa27640ea88b903ea47b44f641d5a5fa276448e87c513120e0419c808f011a27b48f681e103da075448053159fb64c0a97ec5750ae23f6248ec08d123a15c42ba80ba9fd70c144f649e792be24fa48ec91d0dca1d1a4afc33304c1247648e89e712bd24764fa86c7011a3fac48e89ed05161a3c184861f0d8221e47ed871e93cf27d4372846708aa279c3098265127d279e1c886c713da1a3c4f3891d06121b0497e887883bf04740ef49e793da279c7ea920693cf18ac2e289e690d7042c181886b23ed4c4e3ba8092a62304340964fa38d2a3e8a987c68f0d814c3634d82b8a6170c34984c6a7057d4c1e07881a8a60b053c47053038d8e1c8a980c39d06613e8e7d1917685b70b6c7c49208a5ff023c1af8f7ca5fb3f6c39152fb8d824be637a92f7905621ea8a2c483228a42a2962c48325894bd601a80931f92461279acf35045147b634791eca5e71c442a952f1861e3e42977d23b1fde0252976c6d10e454bae2128f26a5d301340278762a1cf1db43bc87750eae439a890c48122414b9e04b834d0fb71f6c3b952e58d5a03ec7cd48c782de06dc46352e385423dbc04a52e189b2144a96fc18901290c0614e8301053d4b7625884f2a5b7064c04a52d98e2e1a2a024c04700914b5e023806ea5ab1de444452d38252094403751a5a0a609f48d2525591121de492a52d1911246968d2829ca59f156c24d4f49830a3d2212ec5e704b94b3618b8256a59746dc24e52bb8096104c95d52c985e6095a95dd2bb0a854b1e18882bca58b4b1404f40098642179c00452c58f02218431952c38c621ec63d88862a583121421392bf80be101a95ed0a91e8e429295dd1b700e54ae640b849aa56f1dec66290a4a56b03340e38162a5670c3c15e52b180ca3c9a957d21921494ab623d8ef6a39b11448e652ab807e0faa954c2a707161f42828c2310af51c961c987248af715ec2d5479b88f6192424d43fb811e14a4193905080e3) (ReplayFast.packedGroup 6 0x46561cc8369077d2c4e2f28b129f93163c7e440cd819a00928c6c5070a0a15328bdc30f06da0af28afc47b08f23c328aec50f0b4a457a8a7c5a51811332e6658dc8a22f11047c24ccb9806445c665511d833a059a88bc4790c9e04c4847c8170fde3d92830c5851e954116220931a999736d424680591806332c8b4842d1b9a101c23d864d24e216947fcc81b1f9b218460447bb8c9e3d9401d858f0fe2479c3dd4fc98bbe1eea665d1691806332c7b24f778a364a8a7aac42d027e467c2034e9b873a0a22604c5e718113a56730901707320e9c3a34e61874a0e5c3a34e25974a2eb42088ca4974b10542078ba48817123420548538b1e214c7a54e158076341e2c78cd5a006179466a8f4a99bf104477e4cd58eae1e94113829304b531de28d8c7699971fd4801916b1b951e9e2f282270f4e1802653c5df0c96473a63bc1730a751ea62f287a89807300c6de4c5fa2ce144a62ac03d0282314e065819d01fd313e12985b50bb1312e0d0856724b1311606681688f531ea48394c03881e300c6da4c2d84e630b2620d0030c0130ee7f287b4987300bc32582510b1e463261ac5671719300e6018dbc985b454c830916a984f3f948b54c1d897e492a601c40d091a019420385a52562300c6e6847b0c9a303e2f3827325863d3a601c64f1b9611ec2ef8273180645aa604c2730c61300e3188811109d1c5e5c6854f0e2e215a5c9cb8d0e12215a5c6c5530aa2135c42b4a838a4a457242dc187031a38aa3edc85b0fb606040c78e608fb7216c70a8e1c8f33061c0c98eb28f2b06cc9a381ae8ea3454c789440b8d761af4032840a887f10fc0c9818f1c4910fe74a818d1c590d3674d81931d7d0d260bd818d1a0d0c9604b8fc907b50b4e23c8d3e85a346b424c42cf88ea4472163c4750c26118c2a6425f88ea47520e5c44d26690716065914f213101d6091824b00e9065628d8e8882b314f42a0844507aa125a0abc2b1055a059a02bc03501261dd43d2805722f6055c60481cb20324c8c2c28b8d0496198421f85da82af015c8bd82a7006a024c3ba875704be09647a3844719be00d40498cc5102e1dd43d2901926462e341499169180604c6207849880af071413082a704be112401a80930eda3cf415483c30e9e010c02b84890eea1d5c12c826d015606d40ac80af0f4a04c480c8b9282630b3c7bb805780ae09840e240e3881e48ea02bc2cf0692069c38c833308ea45ec15482a7006a0f0c04987750eda1d5c79e874f0086097c12c8f47088e11242ee826d064a038c90f8057081e055c62991731881038e15482a71996311479681b502b1015e01a83c30552024c3b6874f03c20b4c16382d1243e1054207875100ae1e543c38131006a024c90f826d07860aa43b6874f0086331440b8771211a3cf43ba87a50a5a0a9c15281cb26460f5414980e3093606542ac81590aa606d422c80aa86930b3c38c847505520a9c01a80930eea1db43ab8f3d04be3d1c22384490bba0d240ab832518a63fe40e5432583420c921a4c2a7006a024c3ba8757059e11d438c825904da097c2ee8449088e3d1c1e182a90eda1d3c0218cc5102e3cf43d282a502d60c941a68c0f06910d3662f816f18890d2615482a7093615642a98459015606d40ac8c4e864b00d40498cc5102e1dc43f8871908ea14941928553097215641ef85850c26191c24d865319950b3e01a80930eea1e9416780af20322eda167c2cf0f3200d41e182a901261db43a780430eea1f743ab82a7054a1f6c7e6834d222e31dc61d83491e9e0964629826d052a123c32a887321d60ca4541434d806a0f0c15480930eda1d3c02187750eae0a9c0e48259186a09b40cb834c8fb700d41e182a901261db43a780431e7a1dd43ab82a704be3d3c12c844919aa09b479681b5039205646254799859e307401a83c30552024c3b6874f00861dd43ab82a70392066412c8c3504da0d368ca80aa859f1f6c1a68c5f059e3b421a6c799208a00d41e182a901261db43a78043198a205c3b9879f0eea1f743ab82a7054a097c12c8447184e0d2414a834c984f0a9c12c8c55185a156c96781b523e11f6e01a8093198a205c3ba87570f4a1f6c7e68c271872311490b8f4f2032310462991691725309e847803501261dd43ab87a5054e0a946538c5f184e3d1c0c4819d04b24c8c66582910526194c5408a8306a22a2a653c34d006a024c3ba87570f4a0a9c1528259181f0a4c11247db806a024c66288170eea1d5c3d282a71972097c7a7825920324c8c2238cd5175e0a4c8b48499081e329a0e2d17b038a303a167c035059d07160e280b10fb531de63b8fcd032630ea63bcc7702f6312a640c65f0c2d1f6e9898c81038a198c3ed4c819902071423784890f3241147aa85852276103433191bf8ae212aa7aac46f1eaa445e2ee825ea08b064c99f8c549eef1c6423781a10a4a3dda640d313038a1c3c330861498d714a429341c5a6260712616c2a71e9e09646168c80986b0aa415380350786024c12f87750eda179c3ab874f186a09640218c2d84da3cb260ecc1d1f9a313a60ed1db0eea1e9480c80ad175d097e153803504bd071632f81c4869b31ac153921d0eea33143ab8817208a4b3a0e2d17b239a1854372928d0fb60d343cc81c5185a3b421a6c34d1f9a423c6168c1d222e30ea616c2a7054a00d461641c5854e)) (q (ReplayFast.packedGroup 6 0x14940ab541b8c9a2efa167c59b059d3a060b78e80a833476ca0bcf3927115056003922ca23b032c193911ca8271aac3455411874e405aa07c1851b5150361109388a8173da42a0540980524dc2a03ccc523b5501616393d924a3166c928540380660b42a00c40f10e94ffe02084dd086a0faa9fec16f1cf14fee22c855487db11cc1f653f989b24f642b3852124f94fde3728742a6430c4499053f589ce14428e9c85723a5472e2ad92aea38f012c2078817102a20643f787f90ed20f7498f91cb00e50b1e2b3870d08ea0b1c8e38612a5b311d496c53f3a47a024c7f984b90ee215643f8870d07ba4fc62c282c6a7df10d42ea53ed90fa18729f5d02f0e994fa62c2929a9cbb11cc21a8e5ca2ab10448aa53e7864239da9f2c0cb22394f8e1e5803f20394f86498822112813f2e0d48fcaa7bf0adc1144f35806600dc6b74bcb831a0adc79a809690a321449c4480f8076203a5e4cbcb17920be2736c55b1b2938760ba8e6c9c2f385c0bd81931c394f768c993090c294f6e7c88376a7634ec490b53d989b246d29c9c11503b14dde32382d0a5b31c649bb47058e0a4b629b6c6bb0ce619f49c95285831239327e5c32916293b561a18a6c9d1b48640494d15a7663f2a689d1351c8d3426689818902de346a1a4c3491a2a05d46844e719ce205ec0c98e8c9ce339c40be8ed49ccb4db473881871cc938e61b681029c634a1471881871c713a6674c818703263af274cce9903123b529ebc51b0a7d4c5e02f8427262d2c66564822116314f5623c9204a41738448b48dfe8487482c12182f8a7a70adc58d53a5890a4e929e8c46f090a21c29e7c4b9252310ec94853cd827a4f2e21490c8a7931c341634c07980a301c34553c78b4a17629e2c4630aa94ebe01a80930ee21fc41ee876d0ff21de491e93af27194f0e3bc87f9275d4e1e2f39386a783065c07e53bf89023b329dec58521254eee2168404a75f4ebc425533ba67605629dcc6fb0d15344e6898d249f931614998484b8aae49b48c18f4504661adc7e4884aa76f0e6c32053b580be445a42dc85b1da1300e1588c02a133067484c5387806a4e1a9d9c6bb0bb14ec67f7921ca75f3d143128556a75b06240c08d0ea65f109499753ab8b0a4ea621d9374a74f10ec63c515f8556457a9d2c42509554e8e1b98268a743064c0bd8e86a73f1b941bb539d8846101a9cdc6e506494e6617685baa35f46bc30153978b1e42ca9cac00501c94e4e2d185d6a72315b423685528c7b1ae431e4dcf9bba05d46e7538f8d721d2a9c6c47d05a146be01a91aea717177c32485fea713177c32485fca70f0a049c2d0e301254e0e3a5874d27031b541d2872c98d731ac0b4537f81261dd43ab9178a423484424c537d8afa1a8c2ed537b8b6617622bec5db0bb215f42d14fb389ae3eca9bcc56b1fa10c9601a854d0aa612e40b583248d671acc35a862ea6ef14940d08552a6eb19942ed508388da15ac8415373881632aa9b8c64908f60b42982c251260a476a9b7c4b70be54db60bd816f1d314dae317871d0e8d4da62ba874aa6cf10442215365959e405a9acccd50ee94c4e279850e98070aac08140cf980600d467380cea5c313cc284476f8a4a05a2067cf150ede193c067864d081e4c4a951c6a30b454a3644a8720a4771b947c14fcd88f64d623b7cc03006a1dbc673c0931a0e1dd23c8c14125c1147e06380c50a3d1dbe06784151aa61dbc790847b1806033c3b7803501261e44790840d091a016420385a51f9a1dd23c8cc03006a024c3ba87570ede033c2078f4f1e191dbe067840f251901d628980750bb513268108575254512762d2931e819f300c673864f006a024c6628817093a48f424c903b0a661b942ac8477088a48ec9388775201e12e43b79365019e019478e855126c206940cd90eb1db61324748826d0f220ce414f40cf819e4d847835365a5fa1b942ac80cf1e064d860d385508edf1dbc05f52a38e9a1d2c36a872d23b20e9480b4ce798061dbc01a92a325fa339a951cd5322123c228afc30d05f1339e0498cc5102e4a8a3b7c0ad180621d46018ce725461dbc40b4ce7a5fa300c43a8c03006a4d8467388871e19339e9b0915f19ce300a9b1c4e70a11339e01a8441012648f47f98771198a12e42ac87f1102e0f74938923b0b0a339c323915902823db29b0cf0908f2300c01a8441012648f47f98771097215643f883dd0cb21614289814102724a242ed51ada35a48ea9afc4b923094d76190825ca6b718dc31c85d28f274d5c3c990c6a6b3177c31853578a3612fc0bc853aa6ab13cc8f45353805e486a9a8c53307b54d3e3778602a69b09cc2f390b0a69702b467951b3a366484a9a3cf530ece1d943f787f9253a484c25c933f89ce47a2990c90105821a9c2a851d584a611049a2851099970e5c1444c039806332c8ea8d4726423c5299ac5df08fe1f2a991c5df08fe1f3a990c58f04a23d727e4c82901dd203e3248fc88a3f147c407531b8cb2174a989d28d1e414b9e15b8224a58709cc128829c981330242d28406a54749c4790528da5fa3c2292cc6ef0bbe17fa925c47b1aa9428e377818b214547c61d791e784e60a7a8eacdc918061eea8e7c899233f21244404b21891a2c82847c5670e99385684784989997300c70a8cca9ecb33543fa4e159eca38543fa4ccb999636fa8bac2ef22e9) (ReplayFast.packedGroup 6 0x103c1ed84b9219101f6053807d015a029c5e191db0eea33143ab88170a16301423c840f240a48f4453c559097221ae0a290ac8a1745a40aecc1702ba454a03ec07d014e04ec60184b905620aac07e81a302d6142c207886b22d232b2435c09905d20b9c147826104e2301c49690bc8a170f0c8068bea80fb01f45f582e901320b9c143833308fa029c01a80930eea1db480787790a161034138809f0142010c0a2806b0116092c14c886b114e22a480e450b85d20264173828704e2142c21689552179142e053850b17b648f4619c4b9160b051422090c88a1700ec23e80a71e8a1dec3be87790fde1ff440a83db24da481425c84e70ab20514220850a80fb026417482e704c20a1c582808f217a30cc207807c98670ba404c82e7050e09841558c75187e3092582c2e901320b9c143826100fa103c13882ad05562c0c582892d186642f463a407d84e224bc496807d161130fe13882b716052c6602487e0801f336c239800f16310f8e23983e298670adc1908c1a9633167487043e38b3a43c2007c00f007e124405c400f801e00fc5dc400f80820f8c6198041178a009c04987750eae11cc00782511e9e3d5c61b85850bda123c88d8b190c8e47343098bd18e1e098258cc04104a2009c00692bb0fd630921f1ccdb07c600fc17482dd101a2fd412b825116320aac1308bd1056e2b0a58cc5ed16320944013800d25761fac5ed4b198c8e1c3c401480d8c9a14ae1288f4f04e6415414e43e3987e2c6472e84d507c60b7401f82e904ae009c239800f014e1a0c34482ad056220342f68653091e437c88d880304c214ac1b981c902c1203634382e90b7620349bb93ee990b0bac2794b1985ba00fc1748257083a2c6261fc40d05ba00fc174825728662c667a183e30cbe176a053c491017e029c248921f0cab033c64b83d9811a509212fc87b0d810576139825e814f17ac05387750eae3d3c67040a782ba0f640538c6d09220ba417385ed0caa487c24791c7284617ac662881719a24b3c23c8f811959057632380a70e1e057423a8b190bda184c2ce849107b2191c053815d28462c642f691c717d631b48388f49187e3214600816f20cd471e17382eb03b231c258cc64d19c107e6396874282bb1934670864707b217b40ae847920e232b20aec5ed0bd6331440b87730f3e029c38783d918da124433d82e70d120bac58c8cd10ab646e420691c7243e02342478c71036a07e40ec812302ba067488d84e5256250aa90fc4910175471e15682ab06f20ea40fd81b518e202ea825c89110fa490a638d04b1e592c665f58c6d031233422f5d1db17d50f66053870f05d20b9c144865305d20b9c14485ed050e123c40183d919a231c47a48c9687b331b42ad82e905ce0a242f688030bd60a1c24783d917aa31c496f8c85198a11e495c43d998da0ba417382890bda0a1c2478c71238e2f6c58c8479242e488440b8bc50fde0f628e3d3b1195917ae05382e905ce0a242f686470bd61c3c4018c968bd70ba417382890bda191c2f58287091e31c46688f49814e1c3c2f684750c2616147a48479081e2fac7ecc0352276024c0b5921e9e931a241758bdb006a476c3b887f107ba0f7c20684b90ace4b822f5c64705d2029c17382890bda0a1c2478c6d1e9217ac40b8cc50fde4b7c387880318e22c645ea8bdb21e62f141ecc3d90972020c5c48fcb805e471a1ecc3d9253a0f6c2c28b89004e184c02c901e9e93191c23c82e905ce0a242f68287091e32b4638c2e905ce3e022f5cc6d0ab6125c32382e9014e0b9c14482870e1e2c6496f8775201e17aa58cc40d0bda4ac44018b1917b517ae636855b092e029c387840d0c8e0ba417382890bda0a1c63692b1100617ac5ea921717b5200e239859d0c2517ae63682e9014e0b9c1438289081a4ac43ab87a50e1e156c323826d066600cc2f5840f10060ea414c824b24ba167464b48038d0e1d1479585d90ba2092c2c282268bd700cc96f87731ece1e7c3b8908d031210342fb82a3170e096c22485eb0bd214ec29e86990de6224440187df097632147a484169633103c5ea425f84e2305a053c261014e2f4424880a70176097c05f46078caa3e0212fc08d055e0ac402c93e318e2097c01e9429004a181c63a425f98da307c0c0825f055e0ac40468059217a00949f18c7518e2181e2078441126d097e155803f18e243e46419169088231d4207913b01022c62053c49118da0b9c16e83bf055e0ab415582b1075e2c549338fd9126a02fc05d8059004a00f47e581b3286e149423a854b014e11a4303860504bd514632f874ca89f25dc19a898ea89b103c3dd544b88f24882a24c2710f51511e30885a2a88b0d0456c5443a33a205aa20c251121950fe79d9178a273104c89c543d84a22efaa1dc4490a7d50e619e9214a86f0ab4158876ea7bf00dc9ef4c078d0e1a0c33d8689180e2f6c9c38cb4a86b10545dc5433882632b27a4c2ad0562453472e8c25097204a47a480df0a7606d4062851502d2310aa18c4b91cb950be79c860097432e845cd841319092e8620a8ba0a85b226c41284eaa857103434482eb262542f615782b1079a42f2a14c3cd055e0ac401e90bca84f1364041542580b24f8aa11c1a12839020e01e8141180501f603e80832039508634d8988a83f1a6c36687e50fc21f043e982b91fbe03440a681aaa83b)))) (q (q (q (ReplayFast.packedGroup 6 0x24c03380b90bee033c7648cc5102e34c476885431d9a019405f877510c2400c20f87eb18063b6c2d2847b0bbe31e43cd8fcd0c5e1b942ac90fb84da1c7483b9016a147161421485d0a1231fac00683e2a0ff11e420991c09fcf3d347f38fb682bb3eac14340679b42057469880670912121c6f691031db540aea03877aa02713d493c406780ce21c2793c43d118d31e62ef922682bb019c0ae8ec9086642542c290f51db2476c019935882bb019c0ae8ed3087a15c47e88edb10e202cc24484851d2e37b476691d72439231e331857123b9019e4638edb0cb610ec6d0846b1d9200d42378453089a057463f8c7d0ae2024c3b68c79016602c46988ded1cde3b3479385b32056019c03485d10e4e055483f4e6f8822448263ccda108d63b2401a843b01261dc43b488c71db605747698e97031231e469880b525fa3b3420893670eaa092c2c2937498f336844638edb015e45a46f690671d99231e332846f1db236842358ec9006a192c2ef843b0942024c81487750dca400c8078f4d0b0a1d349ba83a920251816243887083370104851415d8c0a3a5c63c88c71c6e181474b856d033639bc236802b016237b46d0817502ba1dec8298edb20ce27b476648c7918e37b430280b11d2d231e3028e970ada11b44638483277e3b6c4f6c4251fa1231e3028e971b4227b476488c718f302cc69848c7808a498496a876c8c0b18144638da1033e37b40cd8e6f036e05bc01a920d227e1db4766877918f234c48b48edb2037120c8be4c79833639bc6d08035033e37b489f8ecd084a05bc906876d0ef206dc236905709064de476d48c793da3b22302c19b1cde067c6f681b703c2075c71b816d1b4206a446388c9006215940cd8e6f036e05b42368f73227e14547668553090a4cbc3028468833f122494b419b8a4a11b42b2819b1d9210bc26a83e50a9a36842c286e5252e121c76d8e5d1db2177ca1791da833715948788ecd03363a5c2369091033e368471b91551a6210f487d8c792036196c76d50fb88da1594848819f1c6e43c4766819b1d2e368424484871bda3b6c8eb9008a12343c4766819b1d2e136471b92970912121c6f68edb1b4206048eb920ca03745548048d310eda02bc3bc8fb71bd9181632385dd0dca181480d8ed88337066c8488da1016634c476490f122123b32878c485084a420a870c4f30a21436688091daa1af163c89a43a387460a3a85ec3a3268942b601a90d707bd428e21784dd18f5067e292819f0a9d3fb6294911c8b431c347f6459989aa0b1c2d0859910ae46d2838c27d053d4036138937e9fd3033c05c4ca9806a0f0c28d87cb0eda32a27b0c5df0c9635e27aec467112a490a7a4c55b0c9e4b3c40b882f1fca428a7a0c64d08f6126a038c4b900e1367e08592a9250d35ee0f491f69adb367c6b681791af532d62f78582995b11d438691e0995305f40484c75882611e48e24c43814e322a612c0332719300e032848d080d0c760d2813d06392f6e01e8bda83930ab415881c9032e05825edc2ab056204ec9e0407d9e76454a007c00f00fa325a3bbc2ab05623eb2303c47d2091127601e8f60863b1364080415d82ea1dda03eccdb001e01f40ae860705ba0ba412b8647093a1934053813d082a0c745fa8b8717b611e49a34b8788524dea18ec251014e04f4068802f082a0784155809322124c1491e8fe90eea1db425c80470f4a3cf40808f5d044a0b340b581a5032e0bf43c387890f7e1a7c9e5800505462e1c6548c4300920c7486c449d8c0e00bc20a82dd05d2095c323849d085219342ed85d90b0a16cc1ee87f720ba024c5fa449d8c0e0b741748257093a1a1c17485bb005e1054323864d196a3d4c9de85d2893b17b4303867b0d12300c27280a70aea0b7417482570d120bac279850d024632b4025926324ca1d942c287f9093a4c6a601c4150c8e029c23a92570e1a184c2c2802f07ba1fdc3b58f5f18060adc7a98c2498073d4c63a460785ba0ba412b8647014e1a24175941b0bda300c3038f41172215d47a49027077613cc5cc82b7201a11d430985851ebd403633d868909ca3e06109850c9e932e443868bb1220a2e227a0c2eb014e1a2409e8b89247a12e49aa4c03881a4dec5d0415d80fa336c01d943502b924b640d92a682bb057416891ad0126111c23d87750eae096c1368cad20de33820aecb89125a0944601827302ba2fd2601c29d0f6a403c3d5881b1e8212624aac41524e22074829492d9712486c5ed46078bda0ba417392fd050e41c20aec48b0bda0ba41738606814309447b8407d99b6003c03e8027007a24b40ae8beb01261dc43f889551806028420680a7028a432432985ed0cf61a2425c84e507be335e23a858521f502860498cc5102e057423e849b0ab2255420687710fe21db43bc8775201e029c33d82e905ce1a24155828f04e20a74050829f036a0ea466b84b9028a13941ef821b034e09841108b029807009c01e892d02ba2fac4aa840d01261dc43f880a718060f7c25c8c3e980716146014cd7814e30fe0a290c89807191c6014c07828a42ba602c19b2839300e040933092ab11f40498cc5102e1dc43f882d107ba16144aa91051861255623e8ff30ab2191c91e84b924e24ebc9e48ca922d2335a496c0ad014d142e27990ae82bb2f0c8ed87750ee21d5c3f8815d014e05142209169180a) (ReplayFast.packedGroup 6 0x2a7c52b8a4494830c44480837f232629f45208aa1152a2a6c54e8fff1cce3f52520c31106fe464c53e869714822a8c5538a57153e294252bc7d5262a21e2520c31106fe464c53e8a41150a2a1a520c69706fe0a9c5428aab14821ac454f8a57045e0c243ea88790f8e044c27e8a96953f02148f04a858bf2189c7ff889b113a21f4433865109220a4c30e8a53010a02fa53eca85155a29f454f8aa515521b4431393070e41298e7628901002e058470b93e314c61a74732837f1c5d4c1e9f6889aa393197c30a50b794da298c5378a5d14b229ac521869926ee21e43ea4ec582c2385c00b90b714cd399e3498699155138be5368a6f14d63f549814e17841a4c1a44aced11a56104c76241619c3a05820b8c6bf112a119a0b0d3b91cca0e644cf92c6802f39941cc8fa527c64ee4188816b1c2e1d040b8899f02c2059416084fd002e116423186770d56141c32084050b7617420b8c31112024f8c7d28e17042e1d0439f8170952717dc131417182d624745498e2f0c8205c48c990fc9c5f11349fd4e1782d639941cc8fa527c64ee448093c91c5e267c48e85512392417c386873d0c8205c61338e1700ce05c4a0c8d89030e399a0b8c17102f63664a0cc64b04e62c3a70bce1700cd505e04285d6a7df033c05e53218cbe1d0a75dd3211d763a840b88e78a6433b1c73481731d253aee0c5817f1cbd38be9e4816b264238bc75d80669c5f019c0c8818b1c5d3aee75d81831ca54f261db8e64a46748cc74353c19da206440bf8e1aa0b341640334e65862239927d2c311072e39961df93c922bd0816102839903b1387607892c69c2f39949e04d6d9f4a35b470b818f1c3935b67d28d6ca78b16ec2eb4a9388a64f12547c6b90e852a365468a930a662a3a9f1c6b90736457a9e5c3970d7609148af53c98ce604f416053c3a002052a3b7c1b30ede06a29e0cd8702e2365a7d2d3c11f4a35a40bf8d729f4b05dc7d253c1831a385a9dcc311072a4ee415f53bf8a7214dc4de53bd872a42129dcc67521094ebe327864b1dd929965328a6d0a66298a97fc4ff080e13ca11dc0f525fd08de11d8236a6ff08e405283a2a6f70c5c944808525914dde36893559fb609cc90346378c6e0a229a3c48910e144be017912f2079041e0288481020d08de11b8024a66b197c998527f89ba49fa995c58f21594c3e25f92248caf195c8ee52e18cbe48a2967c03b07bd4ae6237932a9ec702342478f62a52f1c342a85287a1fa49442a95265a1b616bc2e85241a82e02528e4c453239148de34a924322e345c443d5229a45244ac383859b0c2948a630b86190b3616549dc5227805a01ba910c57f043d486e33a867f0b4548163688720a3c30bb416f825690a321443cd507f809641fa8e5c58f2831471e2d88cb4a23b4cb489d878f27861db2598c45322392c7e1428f2c962f2c7c5988347162d2c7e1a28341163d46c636686f324823f7a340c67f0d0213cc17985baa32b0c3c98450bd847242f237bc6f70cce1be27f1c2fb1fc647e2868c219077d429e05a80b90ada12aa81cc69503b7076c9214f51805a09447a84fcd807e108402f808a8b4311d42d04f8b867a50826bdc3031af53d560ff9194838f2f6c0e34edb89063e2a76cc309261d31860538c609993003c6644ed3892246c2766c5f723611d3e01b874e845700ec1154ec98ae23f4274bc2511ead134e269904c9c6f1c9c31d484b8ef21fe44254ded89ce12e4868926c820f190431d826d0b4a041a6d0c6491f9934c602f8f5499830f1499a46d9a4461dd466284b92006205c91440679a6238dc0338ed11b4233046f690391db61b648b48ecd00a2471c764843908fa42fc26e8141089a114c8ed876d0ef21fe47a2865904da143c853863e9a63019c76891e11da634c474b8da1198237b436c91c71d9243d476c847d0c9e472a698ccc11bda1b648e38ec921ea3b646d08d311c6e478e018900c9a631b648e38ec9028a10e426e90c89983471c76486d9198238a47694cc18db2471c764803f015a3a5c69880671da236848f187750ee633148018f67102e0624967855b088a111c23c853b1d9a12e4660847324523b628f1d1db1b4134c68e38ec90db2019c768864f1a61478636c91c71c523b228e3cda1006a40e476d86d900ce3b448b48ecd08f2103c8808ff3247a024c3aa86470c9e156425c8cc50b0a3b649e488171da646e45828e96a29f103c9d750399b4200cc36c80671da23684326903922023b2487a8ed90bbe0f1404990290eda331491688171c521e6c2988ed2a20300d420791aca0731b6481c8ec921ea368476c85df0db23b3481c8ec90842017c0338ed10c9a11ec13591db00661dd4662905d2052400c40b93890f36161499392ab089a11c420384051da613e42989031102617144a250399d9a368401a80671da2193423d86d9085a024c9c387751bda21848a78c029a6343d476c46d98db2368263fc76918fb00b41288072859f165416746d9a38e37b404691011db234c40338ed118fe31f481c8413082a3b347648065091a3d0c86e865f0db140e681c903d1a6140e6698903900963b34662881700ce3b448e38ded24e24bf476d50398ee21da469882512071471e03391c5813202e28e0c251246d44068808da0a2fb0a048f1510180ce3b443279100a2ab10d42ec511d8bea456a880cd310052)) (q (ReplayFast.packedGroup 6 0x127492b8c0510be05ac0d28c37183e306c5e285df124e410c9208cc50b0a205c953840d04a22e4444b90731841217e05386590c8e0a6c24e925705560c7400785f7186e307c2ef89270bfe1b9442f4927814e301460d885920ba410c5e2449d893a30c22f5c84f1ed63d3a24ec0a7124e12740d18066893b249c053849d0bd650f224ec2ab056212722f5c00f014e292452386e52716216482e85ea949309445cc4a47855a0aac1dd8378924f1a0c33d800f0bee0ccc38d80a7055a0aac493826b041e499a493c6830cf60ccc38d885f84d649a214dc6590c8e330c00785f70536217c199826b055a0aac5628ac3066a0cf454e8ac690bf029c4938a470776068c42f800f0bee0ab4155827317ea292461b4a9f84ca0dda524c26500624e7c8144a4784e6320a493c00f0bee0ba4173828904ca2b0242fc5e5001d0a6e007885f0bca0a6a42fc2ad05562aac7bf8a9d10be0cf419f8a4690bf0ab41558ad9068e292214dc2ad0556217c14d8ae115b2292439b873d0e822bac5738ae915ca1b1c34a92430a6e4be214dc85f014e19643238927153e2aa41c48a7f05352a7e39e8a9e9553217c32c80a7124e003c2fb82ad05562aa49218879155a2b1c1bc8262955b196432383bb0e6e320c556826315a12ab69bb8f4f20aa0a6a554caef15522bf439b888b262a2bfa554caef0e7a2bbc5298afd0e823e2c29b8afa924f0aac56d83bb1551217e05381e1055a0aac42f892715b12aa664182e905ce0aac139828915a5249e1c08add060a117622e83b290bf0ea405381e105f62aa41c083b30fca1f843f187c110fa1f4c7ed882b2486217c3978aac90bf003c32c82e905ce0b7417582ad05560de4641847b1596217c7c5941d124e295461e8151194d2b2e2fb8afd0d9a4c341318fdf02f2290a554c3a9014e078432c82e905ce0b7417582ad055629245658ae906f22aa456f885e95530ea415680a703c22b2c2b7868305ce2aa256fc2ad014e14dc2ba8ae495970bec3978aeb15ce3e8c8fc4aad88ce2bfa555c2ad05562aac19b944495570ab41558a47066a2922554c72d0e8d2a9e028848104fa4b42552c5370de92a7e577872f0d2a05c45784a9d855a0aac39b873d16022ba456f8f5d15f929fe8c487b494af033c1ec8c8a8f534fa47a545f584e250fc446457f97ba328c86c8c0a86cf332464580cf0f5208ee1388c0a842f1fac006841f2182114c2fa83e707d212c4826405d871e042c3e340178622005c1b3836300ba1aac10b8a7f0426052c07c8a57016a02341da8a8d22be018c11d857f017e066c24485a3152f11bc4384a578d7a1ae452b8508951b0f2c1e884610b46197c53543df806a3f5c1ef4a87879e0f2c227855309c929fe02e831102823e42537c6e3204529ae1e5844f0c32168a533d2f714ed299634986be842f0c4410b8f9100b9085e10b81410ae202fa3edceab1d0236ca2a8c5271b1a503c6b744a98fb629ac6c18d7302da364a07acd7d1b5205e46b7405da49a005c1b3836506c6017418882ab153a03d4532423794ce2a3207ac3b5153d0176254814100b903ae05780ce80bb29bc00b84a901d603d402e855106c60c4411b8cf104a22b2a537ca9d095203d41f5805d0aa229fc536cdc50b1e36a2535ca6b1f2a35aa535c18502e635a2533ca670a7214d45be4a6796f214dc5bb44a98622084c9e19289153a154400b85db0e8212a24cfd2f7131112a62ed873706c60d941a8836706662994161868d095229ac52e817114dd12a6254899f164e2d245a586cd14ee0e3454b499f8d221afc43d882b0d22267c59d8a771645267e43c87d30d22267c59a8b29169a0f549008e3f02da3a824cfc87b105629dc8ff86c7165512a65a18b39164a2d0456586990a721b3418492fa80bb2a742a88a7f002e0d8c1b2835106ce0c44109805d2512052c9e184a88a4f149c71f81811d41149e0c4818f1c4d12a61d485d70bb64f2c39b90b70a4e29940c4818f09522a8471345278c8e149c7508e2d154246a432d80af0eea3afc6f3900f20e1149e0c084551c7d01761098a9d14fe0c4407a80eb07d608dc02e85db1dea11563328aa0846f084c042845504ae02fc244823710e1017654e80f507d6005c07582130aa229fc1b1836506a20d9c18882ab14ce29b49b6937505760d941a882ab017e02ec550808d150e267c293839900b929b6532817d0312084c53692751543033c05d4a6d9cbe2a7c1cc899e94cf29ac5338a6d14ba290c34885f90d9a0c2453486c10e6e21e45378fdb071a1c8a54fc74104392a761098087087602fa52bca570e852a6e0678441017929965328a9d15362cfa54ec5390a6e2cda293d3e51fda149a54dc5351675087654d85da80bb0f44155915f00ba087401245518ace154254dcf310ba1154600b836506ce49342a84a97a4921c8a54ac0bb00f202aa543d3fd1d412a169428e2a94ff005c1b38363239111561098fdc846f11542278236802f0c4400b82ed077e04f4963432387160c8a53ec393260529de19f898894eb1afc844856094c7234c46d88ef11d61a4c0b841d591c6075401248d791ae23640124a57810e084c25380be802f0c4498480169483189c9034017a7c6298c00b874302c3197c13540178622464c0b08e17002e39941cc837f1f4a4f8c9dc8901042e1d0453e8a4114ea29fc53d8a770d3a) (ReplayFast.packedGroup 6 0x1c441dd8145088242bc7da8747074e077a33fc67f17c52e6690c91da97230474279483381263fbc9154717a4a246f2290c16b031a05d40c08e6317c6148433fce2902ea0604731803101261dd43b687570ef23d3c73e91691cea22340568dd88b0712e456245218a42051422085690b0639ac8b48e730cef43dc8ed4583881e20cc91e45218bee003c22085691732103c6288bc51d050d26038818102ea398c0c783490166346a1a4c071030205d47318031069202cc058809319f2468c3b64349830205d473180b308da06040ba8e630ada01c4068816b172a0d245cb8d1d0e321c1433091130bde184a038c18102ea398c018818d02d62f8c38b852100e202c46eb407188da15b45c880b117f62fe46f087050cfe19dc34280930eea400c5fc8bfb08da15b421d8bd51fa237646f18c7900e23d343728ddb0b0a160c9c84b918ada1c649c8845926c212e426a80b11bb248f420691de8a431c5c5f18b91030205d4731818d01a205ac6238dcf18923b442b485210e324d8425c84d51cee302c73f923d081a2f12605c411247914866248c47019e148238bcb9102ea302c74445218a4239da382cb8d0e2e132c3824c0b97c606040ba8e630062302c01880452221302e60b840d013201ac6058647183e121c8818271225a3a1260fc46d214d305e236856d081a12142558647181709441388f7088071af435d8402980b1984242842523b9300679f8f5a97eb0eec3878ffa97232e445f1c175031e3a2a5c8c18d1722019a290d0750a42148c5ea4b91830205d47318b9109aa496a5edc64f001d2f56826929a979346ec4014bc388e21484291904d07ca13842c14b9182ea2e4420a8e7a8b07116423188570b622f0c2c14bc588ea1c648898b8d0aa616c422c8cb5178700642034b91830205d47318b911cf62e6638c856926664d825c8c49100d605d405c8491019e39ea2f9c85709a217cc9014b8f8c9a0b425bec70f23912de606e82b896ef14cc7c54b59862e14425a8c2df05c608040ad81d8969b38e407f44658a42119422c82ce969709b44374b49889e115c4384b4385fe40e25a0c6fb0e0e408a53fca7f05392cfe8f0904696770afc187830d158d2ce635382c095a711e420991b88faf045c97f46e9903e20ac56984c2837f0e2c7ef81bf0dd21f5a59bc8411f9e1d1a333cb3710f21b043338669285a1c8259bcfdb051a1c8433684ea93cf0e0c8f6481d88d60f9204ec47d013a20744f34b359e9a213c42c877920ba3d6c00080929657017c216808a9653094457e428188263f1a03ec28100fa497a4fac04508fa00bc20a89f486471b341914b27862608e412b4b25814a3e72580c03516012c8e0179093246916e603485b9080d2c2e2988c78960344849184aff8cbe448a553c64d154d2bf632591a495f7193c36745eb8bd63d32578c46b0c09214e2358852825b035c0968f9f24852bbe29b875d868e03743ae4aeb86162ba634792fa95cf0c14572c1e523ed2b860f791ec952b2a5405f4adf860a07cc8f580f695bb12bc06d84c685970b2c16a8adb83ea0eca56cc6670cda131244fc36d105308440d94821872603bc9818829113d075e05281d6823f047c92747c3821607ac166436186c246423aec69905721f0c3ae882111261314569c66d0de92b46242842709552b2e23e847b1acd2b162c283de9587104494c4aad8bce11fc4094aab801e330a554c2e905ce0b741758bc902e62f8a54ec18902de313252bc4b92001292621a90c8948f14043a6492d88de3b22429c42f07d120469c5900312591e6e2988cc080e300a4208807124791a1e2118c02834b00a40d2809286cf40f479c8f4c85473d3c3ab87811f6d01ee332807a853709f424192d080f701ec66141a59bbe4d9a03dc1a50cb2191c17482dd0b96095c125829b014e01ec056800f05460d9c5e18bd50aff1b3c8b54367801e0a8c8ed87750eda400c80788612716249c3cd407b807e41e403d901e85370a6c0198bf48537003c14d8c9f07b2305c8068bf48537214c00741a58cb20a6c0d28367001e17dc2bf86871022033c1ec8c9e9023003c60b91e317e91a1e05380ad05d20b9c1478687109e21647b5905d148d1b3e23d85df109e204435988590dda1de413e8edb1eb60a7c1808387282a4ba436792a4948f46a48548bc28d0f1a1c87b91a8924f11ec2ef86b30ef209f476d8f5b053e0c04363838710bf4ba4952479ba2d63002343c00f0bee0aac5e1827d281a0994581457f86ce069414d857f04a22e3c343876d23522e22343d1a3001d15fe32c8367034a0a6ca1e8251001e177c23d80a70cb2191c5c4803726e2476c814840d0eea3314372900310c2205c9c4879b0b0a15642bf8c030b4a18bc87d8da08aff103434382e927890d9e14d836704a22ea224ec65f019d0d9e1b38c0b0cbe295a1b3c647093a32ec32f83671c52322a1b3c3d306cd127617482e70cb202641478ccd04fa0a6c0d280d10cf61a24155852d093a43d464584e5097e2c2c5a8860d04422d6224eccc90bbe09f401b938517b9069614d8659034a333461482511752509c65d885f18161274645857f1f9a04ec05d457f981609f42bf485f80b2445a24ec49d0b1e197c664449d98521964666865f09060f0c66485df1e9a213c42c87cb20ba146c6238bdb18c248745ee41a58536196432380a7001e))) (q (q (ReplayFast.packedGroup 6 0x34842078d22a5f726dc1ea89eea5f30b9498452f785561a9c345520593ee48144c552f38d4e3dfc3a552e9866a019a971c00f168126561c3838113294b461828fa88c170f441e5860b0b454a1607d9284869f0054010834e9f5b0f2c00a83cf00423eb4272503985fe034481c52c785ca0bc41df52a981e64a9e3529284a54b1a947bf528587960f3c2a584e4a087410c46f527f92f208844f751a3a4fe468c502527f8c4e18ac4fc527b85ce0efa93ac5370ac149ce36088791fb64cda3e7c5310f9d49a63328ed0a4a714c43e5524f83aa23b2924c461089e464c30952418bf2075419f898aa16f118422783cb079e17dc309859b216e1bda918c5f7246d0fee230845f089e0f441e784570042059c1fd835323ba1a2a90cc7f925312f565ea89289c2f39cc70b520f93e625cc1a189a083ab008c00a801b004207542fc88e89faf0f441e58fd6a40f11841e88fbf0d5629aa901c7271f7948061e883cf0556504a8ffc381236147ae7e78e72a3c724d41a189309ce7462473951dd8d721d128eac4950ca13a061e883cd1d0107fe22f802102d207fc0b343a3917a23141d188c091530c2c360430386160c0c4d3471f8d361a3c4bc43a38d1e3f543638a7d1146473c45483a30c3e1c7a8e7c62b240d472611c920ea37b281c99c89f2874708e41d14b91879e0f345c84fbf92963efc4a351bb87a20f2c34686970d1e168c4f751b9829606b408a8c44a34b26dc4c0896d067a2d0a8d1c62513fd46462fb85a2a3130d0c19c8968a2d72d0c4bb5163867226325eac911068624525e5c037179518de1d2863694df0e6c5374b79805e49ea2d0c5f117a90e3e0d385a081370e3c04d4aa98d422de254eca9d15513f1617e8fc4955b0f14556515f886e49fa8a8c30b262144de01a83dc949312149ce4323867e0c8a32bc4870cad10ce2198a488b73122c2dc4ecd89223b32891c33d283d447612a91d48a3f1e8c89b42a98552147a5c9c4511725444e32f94048f1f11e43c75111878a4c8a87dc167095141c69f0890c937b41c44de47db879a1f6a825c3cb079e03ec2a3904aa1b3233419f8932a18f086410788dea16f14b42724a6f88c2117c178839514dd42a64e383d513e5429e4dd89f707aa2722849c94107aa24e2844c90307aa23ea83ac9b30b8a245a838c3d513b541ae4f583d5138541561e583cf20971ab4272504392e203744de4c49989225bc06b88b29fe3270c06e8976896f12dc2724fa387963e8a07ac3cb01e93fbe483814f131d3f761f989f89faf1aac2d14f9d920e22fc50089c312ee042c3ad48f587963a7c7ce88f49f8f118422b8397276d3efe2fc89409f4b005400d821301153e8e07a8569186d12de00a802101fa140c08240f5896e03d27d0c46108be0f3c178839b072a1b8c7de4f9f8d4a139231ac3d1079a18d47944f9da7ce3b427cccfcf13213e3e00a801b1f1d3e560078c8a9f03081c0554f7f8d721b548114f5d8a66237a79fc923044225da79dc3cb1a6e0f2c1e68ee708263b7a76ac4791fe139a60be8e689d8b12045cb4e8d80760f72745d357228207ac8634dd788be375a742c8e507e62372740c23d0b7539fe22080be9ceb1ab41624e7392d60cf44bf4e67a2c62662732c9350672252a72fc935066a24c247ac8f5130e07ac4564e39926224cc19e894a9c5f473c43441318c9a04c2716c40f0902447490649d98826276270cd1290631385e4d4897b066a264a6f1c8d512fe0cfc4d4478d821a0c2c3c686c09bc3017c9dd4ddf94b63b5452f4ddb88e213549394dd990324f526ebc02102c60d740b44dcf8e4e1b8a5f1c5751f0112de5f18e191c7d1016006801109de12dc22c84049b3f0bdc0ee4d7d8c964c7256cc87b1056207c32385f90e9a1be4378830d06662b6406882bc954b1a3c3638aa4851f0b7c17080a5051e187c94541ff873207fc1df4d6981b6044268ec6c723fd346e1cb8d1883b70c2c0ed4d198426418a367c64b0d9e4e2a5afc6db0e350b5e19b834116bd033634791ed0d820b5c7d0405b811e016c0664d1786161e3407b4307860e4ce267cc14d1fbd329e1b28f9a82b7056c1984c9fa0963e2a100c201014a02ea641ca7702e60eca0aac61102a931ee356851286c3056c1cf836095cf0dbc8ca482586163e82106c20d20c513a61868363077d044e0898ae7060a1f9443e882509d1314621b90308cd3494c04a44e989d219a43604aeb8d9a2baa626c30b183d06fe0a781be83774544055411185fa4c3204dc09b022206ea3e1c8a120d6234447688db05fa1f0c06d8f992619312606e80d91155079e0a781e71cc530f646588d10442238a61bcfbf00e236340b68d7c8d6b1ad4119805c95d714dc5754c3182164aa260fcfa10d81305e01d921083b71a5406b81da98171aec12282f897f711cc1f34bf98bda194c31d4205822a08125eac65f0df6184a5e2c3af030e4b8a5cbc271201a1794000825b1e7622225cac30b1b3d292601f8c7a8f531af4288471788ca3d8a290c3bb1ff50d2609e84dd1491077e23e8e8c82eb00cc7f8407182d606040ba80311cc601c41a48be303be34642908d1d201a1c5c67c80cf1a2d14865cb8b950a411c5e0498775200619fe32787a88b4315bc97941df869205d40ef8e888a43168432f871683bf2f8c1a4818102ea398c0c6816b0a4219fc067856900ce) (ReplayFast.packedGroup 6 0x18b642189a107aa2664347864707a20f041e786e11f0e0e84356896b126a11744a988d70442163c48a82a10de61bdc2e287b50d92268c3e782330c5a1ada313c99d0d1e1b9435c83d1079e1afc43d882b0c4e1b847c383a124021aa44b5899905fe14cc57788d510fe235e199908490ff1bdc2fb893506ba09aa313c9a90d1e25fc3138793260e39923c9c6cd1e6626244cc852d0a6e415407d88d48c4f25fc366896b1ce648c44b5897f07a20f2c5bb90c31331183e01083331bc6240407d876f172214422b0c96b12fe39cc366858f246d11763708fcf26022c946eb44558cbe11521b0c3cf079a49f21aac60f21110a3e3518f7e83b71ae41e883cf0dc23e1c90086ad2605044620a84110cca3aa207bc11103b60a3c1aa8997135e26dc182872f1372117407b86c3110a1fa42b0836111f247dc1998343120225b21b0c111135e076c4cb828f06aa26dc39789b908ba03dc18286c30ac2220c41e8023002a006c010836124ea235a1b0c115040603cc1b045618046005400d802103c207cc0f688d711f203cc08a8361a512245c148836081ef26dc4dc8997060a26bc4d5853301ee220c41e856103da23e4307cb910a1115862b089ae88bb144c4cb872f13720f441e7845d06860ce44b689810d5a3e1a22ec9af136e265c39789b9116207d48f789e711f20d86592895686ab01ec4cb89af13760e1c4db8747060a0d541b088b103ea11721b0c9af13760f440118015079e006c010836113564aa427c88d7135a07cc089806711f240bc1018c6e86c30c141c38023002a006c01080f715be21e444288d71fb61fa48fc81ed11f20d843c94355936e0c1403d83cf079a0d5431389ab01ee21e4146860f23e625b419a898106c223e443f80ef1359183e199845f089e008c00a801b0042235c2a78341066e25b449b89810d4e183c5af46278666008c00a801b00424aa448088d7068225b21aac3d1004600541e7801b0042144c35287a90d161b6c4c08335066e25b494288d6851f076c088874b051e076c088874c851f0a3c0ed899702224e3c1e883cf1efe40bc353896d25d229f2147c1db132e26d41e883cb079a19ec14a8957126e3caca2385d083b7076c39981db0e7a076c088844f0046005400d8457004212ac4db8725051e0aac16e82e712da34641df82ff11620784103820f11f2235c085812c851f076c4dd89b5136e118422b828f12ae19043138293122e24dc7408ae7136625b4119924310f2210c7ed85a90cd62902147c1db08ae044422784ab136a1c94191835506260a3a392c70f07762a821aac9b50646076c0888457089e12ac1e88015079e006c9d98b41205e033c68d828f01160ef405e432387a20f3430f86231e5226ca147c397136e346c1df88b1040e0c2c36188f910f23f6c39241db86aa0a3c08887370d720f441e783cd03b6255c79583230e4e21fc27982eb0d161aa42e84323851e1cdc0ed8957079a0f44795839b051208e42ec41db86aa26e414789b70d1e0e6c0ed8d19116222a443c87d306462a941df432388be008c00a801b0042081c10788f911ae058c1918f2f13012a961e783cd05c613ca0edc28f136e0e6c1dd8aa51162076c49b4aa5851e1cdc4da84570222113c2558aa486ab0a3c39b89b508ae044422784ab07a20f341aa89b31e56255c2888aa590420a4c48b4a7d9f9e26021aac28f02221cdc22b844f09560d54410851083b70ccc011801500360084274836912da076c46b4821810a18d610980be86ab169414787370bb10a3e0888821122e26e44dd86c7051e26cc4db8743061218d4361895726aa21e2147c9b913761b1c4d78023002a006c01089b70d1e1afc43c887b1fb620ac8e78a7d12ae23e47308207051e0efc1998467154a26041aa88d6904326e44dd824b104226d483a89b70d1e3f5436391cf14fa4a2c4ab88f90c3e4dfa410c1110c8e1d0a088d2731db226dc08889bb151a0c1418582ff132e22c44b6873f0a06005c4dc89ab022e04544d6882111f12a364db89b51376008c00a801b00422a344cb82190e7e0c4c4dc868f0d8e1b0443c887b0fa63f6c4158fff12ae0e5c1df83330dea24dc274835306d226048d288d7071a05e47ef4a8d936e26d44dd83a90e8a1b0c43c8fdb052a255c49b86430f27119c4c041119db226dc01180150036008439887391372265c34783050d8221e443d88850fa61efc3f48a8d0f260b8c16f830f062e25b44588343022235ec06b88f911ae2d440ec8981029a1b341c08fde951b008c00a801b0042084410488d711f20d1457247939db21e4c0429273136a1ce44cb825704724c8a3c9d2731db21ce44cb873111622a344d59337136e1cc44dc868f0e72265c18286c1110a1fa443d882b10f21f4c2ac83d1079e1aa47c389810d9a0ce44c483811fbe1bcc6bd87930bee3f5c8d24a8d9162265c4dc89b709721f1443d87bf23f625b45469337936a0f441e685d11e564c8e14a8956951b005401086ab25e2464c5a68a8c9db326dc93989b5122e4c8c4cb873f0e7226e44dd868f1db21b1c43c887b1fb620ac7ff89570ae20e5c4dc9273266e1bcc2fb80cf0bb20a1c2da828aa66f086400a801b06663464999c08b017d4c8e48b927326230a5c4da5273936e1d0439d8735132e26e44dd83050d1e49ca983c60d1fad4c0e97d89c4a5ff23ac1a089789a47)) (q (ReplayFast.packedGroup 6 0x48dc36688d308ba233c1c189e7060607849bd88a082b71b0c43d882b0e3e1cbc03d86470d720f441e083cf079a1bd437b86c50d921b2c345815120e612e4577884f0d5e1f2c2de849311ca19941f88efa81ab1c7c32389e111d625e40f9853705f6035457283b312120e0c592896481ab0bec3f287e30f8220ac55483f681a7183c07c871f0ac21ae41e883cf01aa034c4f08979054a0bec11a89910dc23e1c1d086a913de056c14682cb05b21f84110858f1292249437b835d08ba1714296832d12ca27ec79289090d6a23020adc3a10dc215841c2815a85b30ecc0f6815b82b6242211ac3810d9a08d44f7828d0596163c37942cb85f6224c3f483b3060608840f088c126f62492146c2fb01a203cc34f88c10f7e1f8c181423580f60f441e583cf0469034e30780f90e3e158418286c101aa01ec35c83d107960f3c06982358d520d5434540d390f620ac2b080d50972183c07c871f01ee18343eb80d312e6163c37986cd12d224c4370835d08ba0cb44a7835711e5034e298887b10561efc18282b90076034c85087f519aa1bcc366898b0fb62502069c87b0f7e0c1415c803b105621e4421872f078208842c786f30cda1b2436682350fb6244c2e2898d051a0fcc1f883f5130a204c27c875901a622b2146c8850fd221e414688430af60b6416584eb115a13e44c242358b16163c01d864708c2113c1e6861b20e217144a1844b0af6169c11a86650536033c700444b87820fcc1f883f51276112c3a984f901a622923edc35d00cd1f5e415816b079a276c49e858f0de61b34365898724460d746ce840f24d11836415871f0c8e0fde37a86f70d9205421abc1ed13cd05468c28f7520e5035630780f90e3e03dc2b0872f07a20f3c0a883d501aa1abc4de92fb16c63e1c29986c3133e1a5a06ac5610c1e03e40a880d511221f0443e819923f6490c460820b08a906661ab897881ab03dc2b0860f01f205440cc83d50dee17dc06a41998a6612fc4f08b4312e103562de871f0b96199406a8971122214cc14889891262253c22e896881ab113c22f872f0a9a191c17d80d513c2249429982911f1625244b2845d132103560b583c10d862d0c43c84bf01aa210c7c586f50dee19ac36486cb20e640144278f3d211606644a1890d04621d3c3e583f70b5506661358aa10332360a0a8c71f00f61cbc35c80150036271418286c110f620ac0a8860d0b9619945508fe90416022a306c60d12710d5632f921a82a31c7c1e883cf0d5e26fc345858f0d8a1bca07cc60f01ee01ec2b0815101f20d544de87e7138a0c1434786c110f6221441587e90fae1a5c37087da8fcf03dc97d8693060a1b0443d888510561fa43eb8f330d2e1b143edc35b065a42240f691f68faf1b3437985f721261e4e1b6826a8d2f260c1ea898a86ab1ae41e883cf0d5a03ec7c3868b20aa1b142968355060a2ba21aac0fb20aa14b44f0899113de0e0434b86f511261fa4181924d11810c0e1818ada81f3054430785610e5e117c227855306aa278447581db13224bec4f781f30a6e0e044e28697131203e444988c10fd20c0c1d943558ac21cbc0a8860f060a1a3c36088850fd20d5463d807b0d720f441e78f870d161b143c94355860a117c227855301ee03e43138ae506a9189e46d83d511c5054630780f70ac21cbc32386b908be113c1e7801b08ae16f490086c50dc2189c2a98151060a1a3c3c987d70fb61b0c43d882b1e661bd429b88db01f303e482a47db8d1e0c14010845f02ce1b144ee898711be272c1c083f30d8247b443c81e10fa63f843ed47938f26261c45b88df07022b823c9c68f060a1b0c43d882b0dea14dc46988a1070207d48f641518d8a16141e089e111d626440f9853707021e4c460830307661f843f187e70fa620ac41e8fdf0dee158c0a8849321691e4e4fd83cf0036115c1e687d713a60fcc78146278ac21ae490087270dc21b14355860f0c4e1e4c078916506da25223c9c991070227841e783cd11820c0c0fa83b30fc620ac79989c501f64bc4288892509e60a448ba89648c4f1ae490086c50d560f441e583050d1e1b0443d882b23221bca307c0f70ac21cbc35c8a0713c60c143618879110221ec44287d3100a1efc3f4860f0b7a27f43c9887f13260e041d981e103da07d448588c3074e2e444ea83f311ae25ec90086c50c4d235e5a180d126f624a4128894b083218342488aa090ff0c1439786b907a20f3c3708f8724021a34354897b138e2d0c5548fc501a223b4461820b26f624a4148894b08ba259a3c9c72f06661e4c4c983a1166d1e4e19a8e65260e25ea307c0f700f61cbc50389e3060a1b0c44287e910f21f4c35c83d1079e0f344f983d5138e183c4bd86ad1f0e1a2c4c986c50e52189c1998337120223b407d862d85820b8c870462787023f7c1d9814d03c207b40fa890b2726230a307c3050e5e252c3078b4304420344494862707660e0c1c0896708ba264a313c1e103ea4dec461460f854a210c182801b08ae0ccc1d78341066a23b44c986e108ba0cb44b3890b01560a4449485c513fa08cc35a86b7118609f41058de88ac301ec07b856113524a941478e668ac3267407b89a70d621b94347862713420f5430e899910f221ec441888510563e24316897f0ac21ab43c983331bc6183c7fe80fb03fa22bc95988f706064824618824d1229) (q (ReplayFast.packedGroup 6 0x35638785a281a7026c22f83d107960f3c06a82b301a61ce40e08333042a097c50089a7140e271417d86a91f0e26441bc83810422140c2a388c1224613946bd829527ca24240eb896484bf08540e0833301aa034c1e583cf1686097c06889c70d52159c272425f81360354069873903820ccc10a82cb07a20f2c9218b4310f60344415830304be168c14a86a91385097e92188850fd221ec4158b4301a20f441e583cd0606168c35489591e56176411c825f116635ec47d832d814a3f0a181c3d1079e17dc2cd90b7046a3e1c366898285970f441e589a913321aa49218b4310f6034441590b70b4508560e083330136035406987390d42085416589a724862d0c43d84bf01ba20ac4c488d512fe0d7449a42cb81360354069873903820854350833305f60b2c500924310f61efc41582b9155212fc4748989131e0d744a342cb8136035406987390382085414a8297051a2594492823905b223041658f9723f50b6604292cc859712e419988c11af624245c8850e851b1a841999243168621ec06884bf01b603744158989051a097c45288a106ba22b2146c90d11960d7448942158666280c50389a91686034406d88c3042a0a5c9bd8928838303540698739038226a403383351f9e264a0e0c739056647ac03340d381aa026c22f844f08ae0084255874d01a6281c34a82ff248621ec3df81c106660eec15c80d112960da41a988ed0aa643ea0e0c39b056600540108d1901f2053e07e80fb0a2503e668c801500360a32069c09b0e9a0e6c22b844f0956035407b80150036034c4f0924310f61efc07c8d19116e053c1a390c70381053e2c283cd1da235a420783df1b3903e6921887b0f7e0bfc34d82b306660ae407c8369127903e606880fb2085034e06a869b01361d3422b844f09560acc0a78a0105fe1b0c43d87bf01f20ccc1dd82b901a2034c1b488e901f63fc2069c461089e034a07cc09b029e280406a82ff0d86220c7c4874d01f203dc20a809b0736346445f9209120e081c1df8aa50a21053e04d8457089e12ac06a80f7092a053c1658ed1067a3e62165c4950e9a117c2278021079a0eec4a4836906a6154c0b388eb0a6e3bec7598e87082207c40b68d4511820504726414f81ee125404d874d08ae113c255846101f20eec0a7835301a5053e06a869b013603dc921887b0f7e0bfc24a80f906660ae4068882b0e9a053c1b480fb0596260c46d85371f150b2e17f8aa916ee234a0a7c46107a229ac354893916ee24ca07dc45f059503e604d874d0736115c22784ab01aa005400d8ed1068e0cf468c80f9051a234a07cc3d1079e3e1c354851281ab026c07b844f08ae03e407d839b0e7212ac06a89770e3e25c44bc84950d7e21ec441882b107a053c00a801b1a3222ac0cc88d1051b083c0e0d0472665066629b81f10ac5053e498836906a623444b4853714ed035622b809b089e03ec39c84ab08c20354186919281f7026c35c814f01f607044b540fb829e03ec4bc814f033203ee04d80fa83830f34900872723260b841878d14833303e40a7893123d63f3c4b486cd152608d20a7c09b01f21d340a7896b013625e438f83050d8221ec415881f06660f441e7819903821b344b48f870d5225bc14686f70a7223441ae8930851b25bc36689690cda1b9c49884c506ba03444688c4904bf08549bd41c1866608d42fb8265126106664bb82971221053e199809b0d7203dc90086c50dc21ca439381c103320db47eb85f70bb2421c0a78953046a25920a7c25f134e26944bf89a311aa1a3c1c486f3236222440a784ad11ee16b45c8899a84bf08d414a8a00846b1a3c18291710d81070635c92010e4e0f441e68f2b1d0207044d289630522248a0e0c6b924021c9c74083cd07a23cac0e081db92a60a5c48741c18d7248043938e81052a0a4c48a40f981361ae41e883cd140625ec90080f913521ca439381db1e5607020edca030bb2421c0e0c29512cd03ee07d9193061e17620ccc6ab02b711841e88a6a81f71ae4900872707a20f342dd82e1232503e6355830d01f20ccc15f40f98136280c07b8461089e115c39c89e30956125476880d587760d8c069c6191541026e39b87350ac2183c06983430672026c4bc81db1321026e07b860f0ac2034c1a18339068a03541d783ab06661cbc32380f9231224c40cc86e11e5e0cb422e8879029a23cc4a788430f2e0a4404d8bd50b8a25d411980fb0d6e172c90740fb8536070207cc3cf079a056c07c86ad01f62404316415b8d720f2c1aa920081f31a3c07b89bd0d2e03e42998a7481f31b841968f2f0036115c49c845d12b202ac148891922f609ac0cb86630175035635c83d1079e234446986e11f0e4804356862681a7183c2b0872f0c8e03e438f80d301aa0c140ad88df12e208d49df828d04be117c3df882b05721bcc2c780d113b60b2e3548a86851b0c1436689870d822d0c4428185127a1fa41d9845d0706257211ac30524861d7443d882b07ed056e2b080f70c1e03e406980d5060a117c227872f0aa61c7c32383c1079a1b0c43c887b1106210c415883d02b623440f9853723da279c2b186f505aa253c20784930cd61b2436590110b564274783415b81ee158430780f901a6035418286c3110a1fa443d87bf08be113c39785530e3e0ae4068815b0a6e14cc46d8a870d52238c61e858f119a) (ReplayFast.packedGroup 6 0x33435286e509720f2c00a83cf00420aac03d85db010a0b2c2ac854509ca03f40b58211014e32ec2a0883720ba476c5ee42cb85d60f3c1e690e0835b026c06686a507a20f2c1e78355254e139447185450e221bf40d6844b1f660854156807b12e6262c4f58bdb0595112e35d94170f5106b6066809b07961a941e7835509ca15144ed805d13de1bf429692a711c603dc1e883cd035a26843a5830503e601ec361868b11062e942af41ad80ba026c06683cb0d4a0f3c1aa84e50e1a118422b873d03590fde0678fba86ab033400a83f706aa1cf42ed85d101a60c4c35d8fc70e4a0efc107877716823fa21aac0f707ee034402e809b019a27bc4fb89a1070e0c1436188831f12112c45d83550e7613d406989cd0c3e04343338411025d0d564d083cd13b61d2c1fa865f0cb21054208806d019e0d547808afd1bf5112e09e80be87ef034402e809b019a27bc035825f13420c141d1873b13b61b0c4418f8907ea050445d43f583ea04aa1d1c9ef13420c1403585db0e96021445d84f50d862734164c883021a3e24097425f803604fc066801500421cf42ed80d3010a3f1c985872501fa070610783be822327dc4be82211255033602e81110e8e03340e083bb00cd070602e811103821d0a088c05d08c2113c22b81110e82184c0d6c5db01a6033c7dd8640822303dc02e809b0e8a197c1d187450c8e12e42f28150819b017404d80f704be04440d687450592197c05f806b019a163c1d1cf15079a103c78440cda41e412c06643579e32103c7864303802a006c99942c98222140c04d41ad8222097c199809b08c2113c3a086130a06005400d80cf017a022c18983bf1f8e034a088c25f0666017404d8015079e006c1e687430e8e01ec05f81110592058618a8d1901e60e5453781ff09ae06b2088c05d04be1d0c3a380bf066604441818d19072a058486c43038e8e00541e7801b079a0b260458313077e0bbc870411180ba1d0c3a3825f066603dc00a801b079a281c4f98a0b13c623b434886bf10f23f6c2338993072a418c1df88c3062607c404581111a45097e02e80f708be113c1e783cd03c215d43a187470426083c2a9851109e6042412f88c3140e27cc1858691183e105466f425f879a0f3c2ba845f040e084c107851109e60bcc010816306660b2412f905911d50b261de83d1079a19642dd82570bad097e2ba806b015a3e942e2868f079a0f3c02e82130a2213cc08481e1189a0e8a04dc09b0aea0d8204dc4550135070632f8aa083331af4284409b80ba429c98180f708c2115c04d81991cce0c141c380d30c3e19040e083d5267221e47ed87210da21a5c321893883830e1c4df8a6510f23f6c90286431281066604d805d0e7e115c22784ab08c2034c32087251a36144a069c5db1d02174204dc5d1260603dc854868f00ba429c363906b0e861d142ed83131d02187c7e390d10666026c4df85f90de62244445887d1fb64ce416491fc813742a434786c714ca21e443d8fdb105647f43798d1d07263efc3138f5521110176181805d01360704227845709560d5c3a688210a25017606984610136113c0e086130d7203dc1e883cf08ae0f3418184ab0e9a097c1cd80cf06ae0c4c41085d1043a3cac740861f0e4e1a2c34686ad03320d54288806b023a0fd44f089df12e2257447f88b70d621afc15282ff10f2220402e88670ca2103c13a8e0087eb0fd45008979121223048ea82fd24121e2c43243f58d7e220444188671f12475445f8907061648221f8c9ef1176276c481830b03d6307a0ccc6b90606070404d825f07a20f3c1ab80d30ba23a04393868b0d1a1d341cd8457089e12ac41080f71f7e0fc42c789eb13de22ec4ed88a9092a220c41e819911c60da407c43f181a607042c789f286af034c04d85da86ab0d54208840f1a910d566a084151dfd0cee84085da8607026c06981c1060503364f989a113de22ec4718305068a07bc066430388c2113c30985710aea2a820ebc3cb079e159c25b41c18e620704069809b0d7203dc22783d1079e115c25581d704be4a94817906b137a125476883351f9e1a5a12fc4570136113c25580d301ee0f2c1e783cd05d6176c279825f014e301c5d0425f81ee0f3465184111752021428841d783821ae436a821501a6026c1e883cd12ee0a542e88f2b129d070635c86d5042a075c0e0873312d508561e883cf25ed075e39989a68383034c07b81c1254a1ccc73341c181ee026c06983d1079a0ba43988733248626744d289a11102125443385d10b76187c2c7865081a7026c06981d703821ccc4d241c181a60a3c156809b03ae263c35c86d5240225dc351844f08ae0cd410a81c10e6212aa10ac3d10796464400741d78136034c14786b90daa4804351844f07a20f2c22b81d70e6212ac5ed8215288e24c210ac0f7079a328c2088ba9055a08540e0879106660cd40aa8932842b30a415b81c18d460f441e581c083af085407b809b03ae034c14782ad0d721b5490086a3089e115c4b5897f0d2a0bfc921873110f6220c255899d0f7e20f424a825f18520c0c4cc84bf0ab90c0e1e583cf09ca4a9c38888d505970cec768425f8d460f441e580d10572168c3088e5e842b1ccc06941d781a6026c07b828f055a264435c86d5240225e450086a3089e0f441e584570e621ccc25589e1134e125419a81c19da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c37f86fb0dfa0a3e710806702fe395211dcc49140a25dc4d2828f117e270c35081ef1fc503562b0805d002a008415680d500f6141c07e850103ae31246148c1b014e2f6c1048fee83af008400a80fd00f6236c46888e911422f6c06d8c2881ab017423084570e76035491c8b410882075a06ac0d505ea2d0407c81d78aea4fba06ac57507a20f342dd873b055a1cfc02e80d50ace14040eb93ef16820b9412b41d78ba60d540aa823a81ab0f441e685bb00ba0f2c044832f0d46035402e86a32046075c17886bd01120ab439f823b0c220554067856307ae124c033423b847612b2197c73b0ba50ab62b082ad07a20f3c198832f05e240ba2bdc54700b9158e10487091b3e408a2b0c45f0042058c104845f00422a84387913c8abf141c081423b9cbe24ca0a7c05d047602240a78fe88a8f11047f4423b84761ae436a8215029e41c4275c3d107964a8a11dc72f047513164b589110522253a11dc14f047609aa249c34111a20cdc4b4434186820cd446942d7a5fe269a11dc733029e1ae436a821500ba0f441e7902f0e16033c17482e705ba0f441e584410b46095c143826917b60d5c11d890e851f0b5c4d2414f8d7201740a7808909d5053e02e814f088217dc14792a4829f053c02e80870bee1ae45a0828f801e0f346518ba922122f720a7c5f70d721b5410a80150042040c0a7828f0c22003c61483f7927224c406d88a4829f1ae42fb92e3029d09a679f89ea829f1c3435c86d5042a41c401080150206053c61e8c4918522d020a7c6b908be00841b981b1036607f40b482ad168103e6220805c81ef280c4d48297125103ae1e883cf168240bc134409ba7b206ba02ec0eb01360174351860a80bb113c22b887101d6197c02e809b01ee2a8400a80210aea1d1c109820f029d03de04d8fd70cbe03ae02e8461089e005400d80eb01f203dc2ec84930e8a1d0c30c821902b6022c1fb449381ee17649d980f901d60174230845f089e0f441e5845700420f349be85f7051a2d0415682e9001e16ec3208287014a05a44388ed1188e0c84499428d85e20b9c5a040f7851a095404280eb013601741e783cd01ee124c26286a905de4c4a07bc0eb01360a3412a9193010a0f441e586a30b461c3407b873f0f52144c2a0927b168115061078fac81ef026c1e883cb0d46168c38686e5089e115c43880eb051a09548c9808500ba161407b83cd0e9615642a28b410d7a143c25c81d70a8232fc2078caa8a8305ac2a088310fe24b3a2a2c5f715550a3604d80eb00ba03dc1e883cb079a478426286a30b461c34146874b0ae23894275cb4105ba0ba412b428da32a478459f8d19041e0a32262c7450e860c4c86844938e8a1d0c86883f585ce29ba07cc09b07a20f2c07c86a3288d0f5e4d38999133623dc7bd8fa886af0a4c14b8952865b15d405e428d9f5a432207cc0eb013601743a28743043203e482382e71f42098a07cc0eb00ba1d143a1828d04324b1c04d8461002a115c01083cd0bb2056c68a86411f8e434427482dd06ae040c07c832d08c2117c1e783290dc63ef4131432d88be0084196816281f303e42b5882886af434416e828d04324b1c230845f089e0f441e7845700421aa434586e306520a1c052816310e203e2146c2e105da43420adc46107a2115c1e68d1b20c619049cc40eb8136017407b83f50e8a1d0c24980eb06d208641da84e902b60d4c010845f02ce166c0eb84c482b70d4c010845f06d2059c1e883cb0a8a168a075c24b0e8a1d0c199858508c2113c22b861902b61a3435586a90b8218ec4a480eb051a270c5018a0512ee258c5a191a307223072146c94308c2115c31d844f0c320a344e38a0b07ae188c3d38356851b24e4146893081d747240758b2686af113c22b83cd10e20d5a249c05d07ea1d0c3a2809b08c20f449d984930cf629ac155821908be0da40ab8547098b13ac262868f0d26271a2a3c67b0556075a249c05d07ea1d141da87430432026c230845f07a20f3c010849306d213a41a981670dc61a2c2a2c68d0d521314275c0150042041422f844f0aaa12a447544c586a60da4262896f12f625a44688a650a72299a262c369002a0084082845f089e15541a9816706662d0c921887b105612a425bc8d311b623b425f8988892701741fa874507720ed424985d8895b24e44a48931119a03745a14493879e113c914846107a2115c1e6849305e616ec320828710e2033a249cc0b089724344a38293125d0fde2b893ee87eb026c1aac3d107961a8c06a42cb87a20f3c17582f7205d097e13e80cd806a44b204dc09b0cca115c04d844f237d026e02e809b019a097c3a5865f1fd1097e04d81ad8aea02fa066c0cd0e7e03340d68213062a1cf40698fc70e4a0efa0d6c7a9019a017423084570e7a176c069864105962d041fb409b819a026c35d85d10e76112a04dc35500d606b404d80cd0d4a01741e883cb079e006c34586c50db6124c12f8b41205e1bf427280d1027e050415f826b095a26544a4861d10f2220c7ed8f890e4627941fa88c4895b269c4bf896b1cbe2d0a12fc09b019a1a941e883cf06aa1a2c1e5825f0dfa1392249c0cd0e76006c066809b0a8a0f2c35283cf09ca3e1412983d106aa1a2c36281ad00ba118422b80d30c3e19045a0902f01d609ac143837f08ab252430e88791fb61c844a643558136) (ReplayFast.packedGroup 6 0x6fe06a805d00461d341bc8039842207c2011c039051e06fc02e84a70a0a173c206807b0c8e08ec1d480d508be113c011801b0042170c32f83370aa613dc1608207076e0ef41dd812100ce0cc417c824904da0cbc1954331837e017401c84f70cbe0b0422084a7081a191c1e68bbd198e0cc46584337837e017432f820f058106fe02e81bf060f083c0f8c44f0a8906fe01c823b00ba141406a8015004206fc35480fb01fa0d3c8c981d588c20f441b18a6a837f117c11d80d5089e154c01c805d0a0a13dc147874308c2184c0df81d507760b020eac39b00ce075446e88eb11421a3c45488831f1207c479790d911a60cf4468905509d203440f0915083e3117c0108fcf02cd0756033845f07a20f3c010834703aa059c0b18f87040e1ab44b88537115607c475e41d580ce0cfc79789870a6e3c6a0dfc0390476017428284f701aa0a3c3a1845f00420dac0ea830703c2081c1dd81631e5e0cdc2fc89d1131e241c08686cd067e06fa19bc1d513b627ac4f7898b24822baa183c0d500ba113c230861305810a3e06a8a0701aa08ec4f1803900ba0a3c2e785051252230c19b85c913e60c1c4418f8906a24b9482a88ed09ee03440f8915113a90d4606a892913e608844bd433781aa08ec01c845f089e154c972897b248600e402e84f701aa2754441883d0072117c11d844f0aa64b944bd852d13c6017414785051186191c20684b909da157423c8c16851f0174358823b0072035422f844f07a20f3c01083cd0e861ae41cd84f70a0a2754461830b021a1b0c44283510aa6136426b820f25ca3e1c4bd8993054a0a3c494833706d20d041df876f1f660b8439385bb107627f4052823112ce0e243e8435181aa00e402e8505118613dc4ea823b13c6220c7c4835112f64b9482a88ed01a207c48a8435181aa017401c84f713aa1414461810d0476278c34a812d11da083c1478929066e0dc406882510f190cde06a894a851f035411d89e30072017428288c309ee2754086812d11da083c3a1839b08c2113c18983bf06d212b2096c30b03e204b211dc0390a02017201cc0390e7200e406a823b051a0cdc14789c7138a236c34786bf10f620ac53b898306a23f3a147c039051e035422f844f0a9a124c1cd814f04760a3419b82ab0a8e0f441e784c10ac223b447588e914ca21ec56c882b11c61aac7c38f9b066612da2b0c0d9118222fc53288c310f620ac1e883cf0d322b6445d8a770d563e1c456454780ba103435c80d508c2113c1e78457079a391443884411c9a343c7e591e524e2158219bc23b00720e6c24980d5051e151c1998337077e0b8c2b145498a92236a2b1c3cf079a445219bc3330736053c22f844f0a9a1ae423083cf08ae00840f082071f3a058c79783370a9230bc4388e4d0c9e19342b0ce551cae480c30945499892228406d88d08a8f08ec01c839b0926053c06a845f089e15341d48547077638d462487c32085151e227805d0a8b115c4388e7e847700e41cd8493029e0354147845f089e153402e8461041e0dc4256414f802a00840a7823a895b1864160449380ba021c1ebc213089e115c43880be86e30da40d9436b917e17e445d4337938e236c19f89828583113c22b887115350a3e39b8038851b0a344e388ed0a6a278a146d3bf1eba236a11dc0150042040c11d907a80730174220803900ba129410c80be807301741468039010e18d201cc28d081a035422f844f0a9a005401083cd066e07841dd820f077a081c1db80ff02c641f441f828f05821a3433a884706d600e49df8993140e05c450540398072394a1b5c20f14c500e691980d50e86191c01c428f879e0f3422f8337040e0354227854d051a008400a820f01fe143427981090e86197c0b183bb03c210341b88c49051e0dac3dd8e4c86d7083c22f8021040e058c00a80ff07760dac033437191d6228446d875b11a10dae624817f1c3d0cde1468e7e85e30b8c84b428d81aa129c3a1423b802a0084819414f841e03fa06ac0d508760172075c9a3066e263206ac0d5029e03ac11d874a81d703ac1b5820f258e0bc4146834116810bc6075820f05e10d5647488cb0526233a075c35501d60bc21aac65f01d603540a7874b0e1e0a341a092c716810d0616e83be8073126440b87ef007249147fa869d01b2230453a88b6866300bc23c85432422206425c876923d2048c931432f879a3b4a07cc81923c903ae07580f90e1a3fa2075c0eb047701740ebc65f0a8d03ae06a814f08c2115c075857b0e1e1c1c3a5821303ae2d0435d923920b2339447788e90c4623920ebc01505561ddc7d68d6d03ad03ae22f802120da058a06ac0d504760aac19782e501d50cbe06a823b06de4c2211dc0d5004208ec02e8507002a140407f86a705560f441e782c505860b94817423b81aa0dc4108873b04760bc607c93ee84770aac230844f1682185c172919281ab0174283801500420354280810304760ab62a48373105108ee07c873b01aa08442ac83cb00ba10341e8823b0b0a1a8c2d186fb0a8a408c01d83cd07ba1fc46588dd9198d08ee230844f0c2e4fba06ac05d0a0e1cfc06a823b0db6140446d88d111aa228435083411f8a1efc43d924311d508ee02e8021002a03f42808c4901aa158411d86ff0dfa4f04726423b80ba008400a80fd0a02312406a86db0ac21cfc0a7873b0476)) (q (ReplayFast.packedGroup 6 0x58634180d5136a0434011844f0796115c25581611dce07045a0864f1de1070601183cb05921934779416189b21bf406a89b908be2a1c1e883cf136e1d343a18ca71f0e25b464f8980825b0f2c01183cd1dc1035601183cd07963b84227845701aa140c2558023079604b40b08c431f1e0a3a0b0c5db0d52176422784570a0612ac1e6810d08c2117c1e8902303e2345479482f305c20bb487781c1028209245438287042605820e0c2132046117c1e883cf0036115c010814b01e602f405582051fda059c0e28f870e8504b6227845701aa140c255810d010a0a3c0968b410c6a1d32096c44f08ae035428184ab010a0a3c086802307a20f2c09681c1082607fc06981f120463ecc35284df1e761d346858213040e347a0f8c3d1079e115c39381f1059107fe1e883cb21850706227845701aa140c255810d07a20f2c0e085a3089e115c06a850309560214147810d0382408c1e883cf01a60cac39381f190de40bc68d874a8383140c35286a909be1d34109823a825b008c1e581c081ab07c406a8511025a1aa406985d10bb616d45528256838334ec2098eea825b113c22b81f1095603541478023079a0f2c288810d09720f441e79023025a1b945a0902f254a1b6c37e88950e963cec0e08eeb0afa0ea401183cb08ae092c18981ff1cee146c0bf853f106a20b48078cc105322d2c77641c1889e115c0f884ab01aa008c086828f20460f341e58511025a1bf479d92a50e960f3c1e8902f112a2d0420984791a7607043278f49128e347c573854083830f2c2be412d821a113c22b84ab051e408c1e6874d025a1a040e085d8851f008c1e583cd1742322a0e0c313079e0f3496484f281ab113c22b81f109560434011845f07a20f2c00a83cf00360084045923f04aa03540e085a30bee3e548118337168248a454382c10e9a1d0c7aa83690dc21dba0e0c10d079e0f34069812d09e6005401082eb05de0b2c9528249224e07043a5412d879e0f341648c852045035600a801b011607c4227828f04a60954011923f00d611841e5867b0d1a1a9435486ad0e9a1d0c30985d107363cc49a2810907e23bd43a6844f08c2184c06a8fbf117204b424a85f913c504b64ef8a0112ee04b4474428f889e115c0f884ab00460f2c645828f065e0cde08684df2046136400d844f07a20f2c1e7813f0b461bec914874d14de0cdc2a083bb24910cde00a8021077e13a41b480fc8663118422b87270b8218ea197c3cb089e115c0f884ab0046322c086828f09be408c26c80150036022c230845f07a20f3c010832b205e4a9436d80d30c8248fc09f90bd0e9646540b4854111e90cae06982c98e4e41f2147c3cb089e115c0f884ab0046322c00a801b0116092c08684611c7a092414780ad1b4e37c4018805109020b043098eeb012635f43b68eed0ef21fe47a2826d0c7e16949fa83fe858303ec107874c851f0f2c0118c8b049211841e8823b0d5203ec3a68a6f06260efc143c36914d508ee1e5802319160924230844f0c2608ec775424987960f3c35284e50dfa408a11dc5f700460f2c74f8e3d1916113c1e88fbf040e3b9c61a88b90e99081e7df852d030a1d341b8924e83e3008c1e585590aea159c2b881f11dd20f2c0118ea3089e11841e583cf09ca1a94354861300463bd423c83cb20aa008c11d8e3f0c9e3d24103423b87960f3c27286a50d5211e411d847900460f2c32792af1b5508ee22784610c260f2c327803713d620cc53641f180460f2c2b88ee900460f2c20981f11a71081e8b58a0083e3008c1e585710aea310c08684df20461b1406884f5089e0f441e7801b08ae3e140f8823d1d0204fc2e0886f0c3e1c9c2d08207043a0dfc7e38745205e0e8c1318454840f006c01082ef0242029414341f18826118422b81f1040e274c45a830b0d8621e44418fdb1f1204bc084810b11fa38dc362937f12b629044eb87292101081e20983f313f622f418582c90d85043601184610796115c1e686bd0d76321c91c805d194204343d48571191e19340f8cfdd13a104361e583cf0ce60434272805d079a008c643844f08ae140c0a084ab03bb2e742098c8e821b01741e583cd0046321c35c86bb0d7a159c26c938f0e861ea49538c230e22084c7428c730306317206ac36b118501764da802308c20f2c22b86bb0d7248e44d989bb0c46328201cc02307962f6c645402380ba043406a802300721d320dfc9fd0c4a259a01cc44f08c200e406a810d0c2606fa0ebc29112c506fe2ba82c0821b017425381d6807300e42e4805c807300e406a8023148e017201cc44f08ae21c406a802323ba0f441e7805d0b9a16fc3a687450a0e13ec0df86ab24023e1c362810d0072269c4928297140100e67eb85f700ba17340118039122a244c19c823480731a3c7eb85f70d560174283801500421f5443d882b0de60ccc162803901fd04365c180d5004626a44e388c31252281c4ea89fd13260c1434988a9021a08c4153926e837f035402e80230e9a1d142df83d1079e06fc7c3859b1f9e0e84370846108ae1cb431f81f1041202940ee82f3050d07c606a802303e2081c1be41f19bae4c020dfc1bf03e20354011874d00ce0de4103c211154106fe0f880d500ba008c3a685590e8a10348ee8585079e0f342fb81bf1da2003c7de8727107e125c40b87ef1d1907c601180d51c2d) (ReplayFast.packedGroup 6 0x1e448ab8b8d1c8212e40b582a901be03940fa940d0541035614889a681a7177c57d85fc80bb005c01183cb00ba1994774405d81aa01741e58023002e196477b865f1dea0f3477084e708be008406990af1a72084c1058203027a104c4cb816311b2390447c89b71cf605dc08940d580ba005c323802307960f3477084790cbe196477a8ef701a634e420991b281a7008c1e580ad1f1e36ac6fa824b1af901b601183cb0cb239f202ec02301a5005e02e8023038a0f2c00b8ee900460f2c1e684131dc1005e06a805d01ba005c27e806d02122204402802301b2106a084ca650d860c2c45940d981aa01740e280dd0aea043400b86bd09fa0f3c1e684f3021201b409681331722159c06c88bf1166228c3498a6510f221ec7ed882b025e22bc0a7815b04c222920adc021002a2d34452414f9146079445088a50366375c0d5412f8e7e1ce417888c3118a0ccc36383930de6192439040d981aa01740e280dd0aea043400b86bd09fa0f3c1e684f3021201b409681331722159c18586c311063e2409780d101b223ec0f181e911b626641b8893881b3034403680dd002e2e442b3869301b2036c0a788c911e6227c478414f81ba15d42b383cf079a017400b84f3025a01b418586c310f620ac06a81c5021a1af427e81090266053c0f488d512d6227c49a414f85de1cfc39c82f10666053c46888ed11de13a490386c70de5053e1b88365126104ce01183cb079a3a7474f80f70826270c45f88250f8904b606e801709fa07142ba830280db0f3c1e680dd002e13cc5c884fd0d7a071408685670aea0354484806d1182280417780f703c607a447589a7029e0dc44a440f78046118422783cb079e3a7c327864d1d4a3a9c5a0861306623ef2069c3cb1d4501b606e805d002e13f446080230796005400d808b124a01b469c4017838a03740d680d50a1e0214998814102923e441e683d1002e035428780850bb23cac06e8575038a034c22b8a9481a7034c19983cd07a2005c06a850f010a176479580dd00461ce439886b9038a04341e583a722ce313c39686c501ee13140968923124a4ebc91b412d86ae075c4d240d3879a0f4400b80d50a1e02142ec8f2b0046050406e85670aea0f2c414855106a9005e06a850f01a602149d980d50a1e034c0428017038a04340ad40d3802e035428781c5021a01740968143026a034c099802307960f340ee8c8681a7118422b80d32472071408680dd0aea118422b80d30c82458405e412d879a0f2c0e2805d01ba008c00b873f01aa143c08685670aea117c096889502c20b8c1778115167205c442091b882e3008c22f83cb00420b5c0b18ebb11aa232446e92d111b505860e280dd0aea043406a850f002e052c94482e502b7176c099cb4109d504b61e883cf205e0b2c172814a802f071400b81ad01b9005e3a280d50a1e07140868015003602149d985d92662161400b85b51f8e411200bc02307963bdc01187450272005c06e8575038a15641e5815b06663ba43268a0112ee281450186c710a248da086c05d01aa008c1e5828f187e310a06ec0d506c1017606a844f08ae26ac4da805d01ba26dc349812d095600e4811810d1efe1b6c4dd8171130104b606a89ab136e1a4c4da80dd00ba071435f803910f2408c7ed86c5025a3dfc36d89bb130229041c6895706461c82096c9b50046118422783cb137204b430989b10bf23bd2096c9b901ba0f441e585a301ba01744da81c50072408c36280d5135626dc34980230d7e21ec415881f0ace00541e78021079a17dc37886f30a720ccc46c882901a2131c25789ad09fa13cc08182e3232504364d780dd00ba26d40e28039204603544d5802308be113c1e589b922ae14cc0e08ee681bb26dc34686bf10f6207c4408839136a1a3402e80d51356008c00a802101ba0344263866f095e26b408689b9026626bc27e81030d5626c42fc8592821b19ec1e883cf168240bc135893681bb07144da867b00ba03544d58023079604345a080dd1c86193c71e410d838a21ec40f89b70d1a03544d5802307960f3c1e689b9021a38ec71e84c7026611e425789af092e26b440a84fd09e61fe445881092426345a06ec6750cf60f441e78709205e085406e410d81aa26ac22f844f22ae0434199812d01bb25b406e80db11b23c94458412d8d564acc2ed410d8046035422f844f22ae26e443d882b0d1a26d44d586e90a6614e44d788d90aea043435589b100ce24fc1ad8980821b26e406a89ab0a72236429989af10f21f4c4b680db1162043436389bb0e72265c988937b122d043649b8f2506e20d744cb81ab13020e0467c40d58046118422783cb01aa26d4086868d0d4a1aa435684df137226dc30989b112da0bfc36085f9110221ec72188391056164c15b866b0de5043606a89b5038a00e40868023079600541e7801b025a408c0b0852d09ca03440ff85590a0626dc458830b04762a340458ee91a7211e424b85d9102a169490c423b86160f441e786d50e723e1c4dc899713021a3c1c083390d822b8443d88d90f7e412c986896c83ff071401183cb1dd2035408689b5038a00e40ff8b4100460f2c103c64f1de907fe06a89af021a26d40e280392046058401183cb137214dc46c81ff0ab63a8c102c20f1ff507fe0e281f18796008c77441c5889e115c8df416180460f2c0b085671ddd))) (q (q (ReplayFast.packedGroup 6 0xccc1b1836d07f61d342838105021203fc7d1403981b200e45008a03046a2692086c62503b5041606c803911d6235411a88ec81f7113c23086130d560b948ee81d52491036604382ab01ba1c3c97c8b40810f037407d80d9021a021c01c870f0cbe04445a08105271d0446011844f0796115c4388f94821b005c00a80210a02157a082c20f258d036606e865f010e036406e80fb089e11843098017002a00842cd81050206141c3a6836907ea0832082c1050213140400b40d981f6034401c8023129224c44a5869501b2490c5a188810666478c71c883902123f044a041098796486c9de40d9802e1184227805d80ba036207dc0dd0cbe03740438017081a008c1e583cd01f630846118e3b168235bc79a81050ab2129476a8e3c820b041400b40fb81ba021c01c801708c2113c07d861901b60416183874c81b7005c2808211002e141c01180db12f625e4455896f0e3e1f1443d881f1056041429686f10cda130a082c1b306e206ac199835d12d605348ff896881b7084406d89c5138e1a54921887b105604140d9837103560ccc1ae8999029a47fc4c141058a5a1be437883430d8e266439c89c881b7005c283845f0d42036c46191b50422005c28381b306e206ac199835d115e05348ff88ac81f7021c00b92a701f6141c15683f681f7021c06e870f0e0e1c3422f83d1079e00840d981b1041e07f43a58f8702d103de107837081bb00e406e4087810e005c00a8021020a141407e40878072008c230844f07960f3c07b8c211846390c5a0865f0c262d242cd8e3d01f6021c27240fb80460f2c00b80fb0882342a07dc017081a0f3401183cb1c7611e422f8c2118462d0422785551c7e0a342ac84970266206207bc3cb0072008c0368ef4810f092422783d1186901b623083cb079e197c036808701ee139487e870d0ace03ea07bc461089e1a943548612810f31242a4406d8cbe113c1e583cf08ae01b437d870d0e0e13944388017010e141c01183cb1f2a3dfc81184ff0e960bdc1728be3029501b600b80870a0e197c1eb874c8073005c01c85c9007217dc00b845f089e0f441e5806d1402251c7eb897705fe490c43d87bf09d6168c50186a9138603dc6b48b43155222fc06888e90a0e463410583710e9903de199826a80db00e400b85cd007217dc27580390bee169400b802308c20f441e584570b463f5c339867b0d522d249d7863b0c7e01b4283873909f60c6407a8441065903d600d802122c20294090406d9692005c220845f089e153401183cb0c9e34d477382511252246c2998918807301b401c80f50c8e2a4c7df40f581ea005c05e86590b9e01b42fb8109021a205c66291db00460f2c135944119d903563778066817b110400b403980da019c5a480f700721b9403685f70b4a005c20683cd022202f42e7872f0e7a03540878ecd09320eb41d5881710363f9480785ff0c060a742f188691086212443c889d26721c845044111804611841e58457191e3bb432c863b0e4e1ccc7e78215289e269207bc0390dca01b42fb801700460f2c2ef80f7094e173c08882631282243411190291b4d044600b840d102103de01c80f580da17dc05ec263128d00e6011844f0796115c01c861f10e24eba01cc02307962d249d780170c8e169401c85d3169202240888461079e115c1e6863b0c7e3eac39892a5047202f407b91290a1a13cc1718256817b078405f4039889e115c01c406d889e0f441e7845700da02f407a864b022240bc01cc8710071044601184610796115c91c8ca081eb008c388833308be0084500894706de0dcc1af897711d2059c5a180d101e902f601183d107960f3c03d8c9b205d01b62d28017017a173c088811301aa01b40ad80170b9e17dc182812d10f2210c7ed814f123e24a448786b7045a0b5431b91fd1255053e323823110d216a42f085fd2342213a036c5a5017a044c08880170b9e0ccc22f802113de24944d38a0712921634434824f24fe2114426836d06b220ac3f488eb02ce26440368381190503560a780d51249053e0a7815b934238bc48a414f84660a44182891f2672467c35b411384e6044a096d1bd23761b02089c5a5017a191c089812c82671da47a8412d80460f2c00b84a70c8e369c7b88251088234d2089c61f0259044600b85a5017a173c25386470e6e19640898110825b043409688168227008c1e581331dda043440b8cc523b6044a099c3a90c5604be14f87b5025b1eac8a94111929a0d8c088411380460f2c6d7410d802e103401183cb079a45dc24c84791dc902f67df801707a20f3c08680bd06a61d343a28f870a021aba05ecfbf021a174c00b808923c217dc230845f089e115c0108113062622e459383bb04ae059c31f82f3017a154c438833300460f2c9d78a0111d225dc81c84a8817b005c00d8457094a02f2089c0170e9a0de42528211017d04362e980170112478422f801b08ae00841b1830f06da0d643a6825702ce129417982391ff602f605e81d90155042600b84a703e1037601183cb1de90366230844f190101762e48618802f036402e81e1002e199405f40d980ba005c01183cb079a199432c883f1dd236ac01183cb002e197c77a86591dee177c64c8c9b00f6191c22f844f07a20f048ed80330eea1db43b890291066400c807922d211a1b948dd85590ab63d343658eef0b12) (ReplayFast.packedGroup 6 0x15646f3887308824cc41298c5e825711e401a812b220a04c423c9261247a3fcc82e852f155904c62208e33028248f47f984b922b104ae5c78ebe824300d48d6411188f204c207dcea301f604342488111029e04840678e311c5a37aa090c12b08ea00cc2078479235a191c09085ed23b61dc43f883dd0b0a098430b412b887e103c053920d22764cb43c78cc5102e4f542ac8647097216142208f6c822333ac6cb8111025605361308cac825b005432984751ec61194096412b8222103c0a641119b1635ac15b803b081e364c87987f50f4a3d7c112858504964cd207dc2610256124405d811101f610349fc40fb88f203ec6c68033195a041a07dc03b08ea11e407d91010eaa463c09040fb88ea029c5e7814d0ca6437c2ca80fa829b00ec23c81211b32510c071412b829e04340b1826100ce06fc24880bb04c2029c00a8059007a02340658025029a02640688141222e1104511825504a604ac10f87870cfa1e5c5678ab3021606f20dfce63123a06bc1908a6114ba0224194839d072a290c52c829114bd06e6326917c836330d45c986fd1f66153a0d6c2c51c3a135c28941778bce09f49ae87571ed61eac3c087cd0f66217480d8f5b0a3a0c0431981b910bd05d60288479217505c6598915b064e1bfc6e740ef81de09d441386b682cf12fc29d4163881e3a8a0b0c0e5000a3d6a0adcafb24b1054ea2192708263510c098414f821a349a099c6bb0c7904b613091cc82431934323810727e63662089c5a522a904460678ea4821b3ab41408d94821300a40178d8c820f3a9c5c78d8c820b194c2f6848f17f218fc141935b259a1432081cf5304a227d43b28b2310960f6a07dc0150bda123c04684750e2e1c0207ac5e51fca1e843d58601287208a2075c6fb21fd039e31c938081c30bbc27940dd8d5a0c3c16140db9796019a06cc70d08ea0c947ec846319ad02f67148df481371ab47cd4087a62e4b048fa84330b8213e47e6406d8a363dca02ed2af088a4892001c0e700060382029c0510902054c001913e8073005412082470049008e2098f5080432c2c916401b884249e200bc2451d35005600b8461089e00e40108015003616fc309401b8cbe00e200ac021002a00e4a2880390cbe006c4fd801513460c1401089fd0d1e00e42fb8461089e184c8ee87450d8221ec415802324021b1437091630de5008e00d89fb002a268c1828023004227f434780170a0e22f427d89cf0d8221ec40f897515ba14044e04015802a008601c85f7004204445a0402180460f2c64d4015802a113c23080390e6e184c01080390bee006c00b83d1079e166c2df8f8713f627f44ba898d0d9a0cf491b40158072005c00a85072641005601c85f708c2113c00a80d10cbe18643a1802101b601b200ac039002a197c010c30d08c2113c30c83632491005601c8017002a197c2808742802b00e4230844f002a00840818fa7002e110400d801700460f2c68585cd0b7e09444904039802e00e42e1801b13f601744fe868f0072005c2e7892106121ac401183cb094e191c206845f089e0f3404383a90e821cdc4ee89ff013623942a985371dbe3b9c64884790932206c40a900f0ff20a7c1fe86c1045e0e440299186813722e44a14087803627ec02e89fd0d1e00e44a180170b9e24844d1829112c2021c39a845d13ba263419c86cd0b921f544f4887b044220ac4ba86f50a6e1e4c47240878036268c4fe89fb002e27fc3a383870a0e22f404381ef068a47b2043c0170a0e22f42538647081a008c1e583cd11ca0844100890503d23a7c74e92ef1b19017601c801b128627ec00b85cf12420c242e4872f0e7a1cec4f489ff13ba226444287e900ba4e8c472405d934607cc8fc80eb0522190c4b040398036005c02e80390b8e250a01cc05d003600e400b85bf128500e602e8017081a008c23083d10796115c1e693410ba600e47df8c9d1dc641c4043830d01361d0c283844b1e52041c6fb84fb01e9026e1e883cd1e56112a043c05d0072174c1e883cd0e8a3cac436403980ba4d042e98087002e0f441e783cd01360aac10a86a7261640bc36286db057e00e417083110a0216ec45289391292253449a861f0f8a2654946409b80ba41c2043c6d5042a41c202ecb490036008c1e583cd03e202f402e8ee31a764c7c3fd8cc5207a36b202ec01703e2017400d864f13f2171c2df826880bb005c22080bf0aea00e41dd826680730aac979874c8037037406c801708c2113c02e865f01b2021c230844f07a20f3c30986ab01f64804362810524920c343a28f870036280c4d2898f067200e200dc01701b2008c043810524920c343a684a5089e118430980fb24021d1439383cd107e156420683cb00363b440ba8d9a80370424043844f08c2036430980fb2402008c0829249061a1d1439383d10d560f3c7c380170e9a129416283cb0b9a117c00d8021079a044c108809b150605a48cc9117014a04340908ee51de63bb47538c751b5d04862d28625037e254419c8952821b008c1e5810d1a79026e06c8087020a4924186874d07a2113c23086130d560f3c3a28f870212044c10882c508be026a089c8d511a60ce44764109810e113c23080d90c260414924830d0d56005c3a68311058a0054010816b0a0203fa082c087089e118406c861301f6480436280170d560aac01180150042)) (q (ReplayFast.packedGroup 6 0x10d423884d507ce009c006929b0b2e167c7148fd30ad2066442b903f02d602443b88769045e123c8758283050a44a4864412d8126193c3ba90031e9500560ba82bd025a09bc87a8f1b07de11e409682c100b64c64323805b0ab6003c16a81db00b210d4627818923b61dcc7b3803f21ea337472c8b31040221cc8b390452102075c25c8c77244a3a3c28a8171002a0f840f841d7811a00fc21a92ab03ae143a16ad0f51c1d0b0687a80ad1c1d09be0ba82bd025a0a04007843504de354a096c47907de193c160803310660b5402d93191c1201640538559007e10d42488cd3166219644398c4f22ce411491f824b04aa4d140968f7085ab11e4019883323b61dd480180ad0eda38243278479078a0b3a160d1db0eea1db423c803310660b041e290031a9a193c167c5e524a63e0a160c479082600a408342bd82ea36ac21a82bd001e37242f686531cba11cc2ce880309b613341f4801302c6358c5f782c0859743d40568d648593168434542c1a1da071215ec3ef00ee03e49a58d62855b09ac03381ad831a0adc53481ad16350a3e23a85690e32069c94342878e2214820bac27504c605d4143428da102078a143cdab00d602da08cc119004909d644791da84df194c2f684730b3a200c1f283e90026058c5de86fb21b509a686d8e5c84c712448e242498dfa154a07ac0f51c15090e96e90ae8483156c02d423b8fda43ca081c02f020508be0118d04845b092c553412d84da31c207ac0cf1de102de6e490f519e502766e6822d19ed01de04e822f025a08ec03b809d045e08ec2488dab1c5202da03bc05b014e36ac2388e29086a1dfc94d85850b2e167c679847109aa0f9c0138011091e023402582410ab206646ba885700ee44e4388876701ea019a120c413091e023423c907f092e04a440a8bc70ff2215c90981bd09ce4dba07dc48f08ea17b432981c5247203ea11dd44d025b029c10f8dc881f704b492880fa845f027402d822f047609040538dab04861564123c4710bbe192426a8e29086a4a6c0cc85850b2e167c42b854d0dca17ec801881b0a8633ca121d29b0b0a2142120c4791b5e11c426a8e29086a1dfc67b8d770826012c0168129227241fc3b285590ff24d8c909423b881e203c6e54237846e3732117c22f04763722111c65f044508ee04e80a717de36ac32f8598846f3f4c6d742358b0a0852117c1111b9508562b3865f042908b687a8dae843f194c3868567151e087a111c2c724a246d210fc2c720fa165492887271f6646d210ac70d151e0b1a109ce0f0922033a108c479081e00ec7fa420d98fa193496540d38b0a295a005c649041a36a42ef8be117ca01441e28f5b04fa2bec0698aa727161dec96285850b12163411186c722224ffc00582a91ae508061358210813b370c04e805b0ab611e491588171e92193c1e28bed17d2080204ec09d1b91084603381b3075e0adc52f8a5b061a0af2106c479081e3852100c7ab1fca17947a58f8322f242e490a91ab0b121634373826f0a2e19c20ffd4431e8103e6011876901f1078e008919a82c716bc65a409d813a078c0b141fd85262c1a0f8c5810ba1078e02d81e321ea36aa0f1c653014e07c432981fd086a11cc2ce8e5d03c62e2c2d0926483fb078c67641f19b5233c421a859d00461d943fc909f263d07be2e885810049078e56991b70045077632692ec82c7027423c805b02c643d46d48daf0ab61934a21849a82c7124405f409d80b602740b1840f092200ec6e19217102e20543f787f907ba0f6c05d84b90b0a194c2f68479014e05ce2479239088221cc62785d122ce45720b1c05b1b86485c40c8769020b3d4c67940ef89ce041204ec03b02c6016c0ee9217102e1eac20787ef07ba0f6c7a784bb0972162c2c88585242e20543fc881b201e205ca25840f0bee11e46bb803d028202742208d6700b2445c12580ef0c8e45742e840ef97ee2fcc2ad8479078a4a846d180ef18a63622077c82f02e6146c8d5853d0d921f6204ed217102a1fe43bc840f00a202747a2855701de49b20eec1111e39058e02d816303ba485c40b87ab1e9e33da0eec05b242e197c7e5416382c6193478e416381c620643b488170f563d4c7a78d50821b3d4c67840fb8e32184a02dcead243e03ec0868d9502c6016c69391db0eea400c8078c6f0c9e418421b848f014e400432c925d0ba2092c2d7829d1696436a0edc43700b200fc247808d217e050426e93ff027e3e1422982530b96170491c8fab0a1e0be40ebd221023d016e07d810d1a4e43d47604015802a016a0eac0150485047e00a811e838b00547b141c1802a0b3a076c01501d906fe00a901c837b005423440e9802a03a2012c0150049058e6ca86771d85053e814879b0ed904c60be8e62825711e41e28f4f269a1d5c7b5881b109e48ac298938a81f703ec6ca94011d45041e32782d081f73b046ca80fb021a349c0b18106824300544398059011a00f409091170b0a42042e880c922d9048602c91170496089a083c01508f2029c09084750e3204ac62e81070bda500c323861308ca3d8c8ed8de50eda014496a412b88f2440491e8ff31fb2191c25c855927e104860908ea2820f11e40198106824304840958131088211e43aa923d1fe6161425c85590e1e409c5be8369046d04c62f6864708f2029c6348755247a3fcc8a785850972) (q (ReplayFast.packedGroup 6 0x31402a81db0016381404781d7214a1dcc7b3818f0ca617b42478169214a1dc43b4803100160f1469a804b03e105a6401911b0dca1454085d4310a7d031602a81db03ae4414208800b1a8d015600590f51dd201ac0eb81db214a1dcc7b38771211a1db4005805702d2080405684bf1e7a00c40c783c5181a377428d80c510ee4d5c84d874f01ca037c085838b00aa0ad416d420182d2002c01890a50eda3cf43b8908d0ee63d9c75a84bf1d163a220b4c00b02d202b470241698016330c89a8585220a10340c784bf214a1dcc7b387750eae002c70286530bda123c91c82010dca081c1368285050609648b3831b014a05a4228861282d331141468168840f123c91c8c7103a2074c19d42018a7e112412d826d18e207440e99081266107ee0058f0e83e3094428f806e837310440dc41dd97ea09820edc00b1c9d075e0058dbc83ab023c06580248373448411d415d82ba18fa0d6c02f10460f720bacf69005905ce0ea81ba824311042b387908223051428840d3812a1dcc7b387752006034c016410d8c9e19a2083c189030e3b5a082c4752261040e0678d6281f311040a28243160903be2c2934e81a7034c9a740e38ace4a5a06cc523037901de372940a804719e493e4003856e0634001400b8016036408380e30c8e044407c83ef00ee008c679840f0205008e0b98023081e00ec08283db097203bc8798cf31aea048409e933e81df103c01d810507ba16141ed84b90aea17b43dd800f08f204345f38d6119e21d9443981210ff206b407741058fee1dac0824023881e33dc6e3802302421d9c27387ef253a43cc25c8d77027a47a20b9c40f0f76003c10f8dca81f3103c3dd849119ea040c07c411180160fbc06c80770076044420781450aea2c146f6923e822302b46b140e38222098c1f780d900ee04440058107081e1eec9a9803b08f2038c9088cf519ee20543fc881b201e205c3d587a1097208442c2800f0ca617b42ba81b88223002c1f780d900ee11e4207803b18664842083c111001503e60678d6481b3002c0b9828101b20fbc07c805b2762353207cc00b08f2103c01a8107229e05cc8ed87710ed205d43aa8585247a12e47f9876d0502036407c83c503ae14bc3e585dd1aaa11e416886470ab2476c3b687f90eea1d5c3d2900f0502041c00781b988f2340c2478873247206b431f931b04da0a0c1258257062606e20ebc479081e00d408391db0ee21da40ba87550b0a0b44323923d09723fcc2ac876d0ff21dd43ab87a5201e0a040078d511a0217b4439848f176a103c23c81ad0c7e4c6c1368b27049606e6813829904b2089419a870f00cd06b62d285b507f244a499f4173801603e406c803508f2103c083914f23b6331440b8ff30ab248f425c82d1035a1d542c286470eda1fe400781b907de016c2ad84791e3a17b40b98e088373103c91e8479114e3fca0d6c3d309220fbc07a921710d6016a06cc4790016103c01a81071fe60b448a785590c8e036410941758922033c11740f988f2002c2078035171d00561d4874c8017002c33b801501f23bda095c6fb0e8903e60058677001600548ed877520060a0401980f91c5204ac7e98d5682572f045df847108f2193c419855909aa4a6c2c2859f0b2e474c30140f9825603e487a8f2081f30fbc07c805b087200fc8ed8771211a1db43ba900f200600cc23c83c50c9e20cc98c855919b2457c72b81810bea383402c90151f0617948a38f4b0f961b342c285890b1a4aac15490ce81f343d48ed876d0ef203e4056888d1c2503e607c80ad0bea3832095c2811aa20a045e08bbf01f2355c72e84730b3a197c86e84db099a200c5e886d681f311e48ed876d0eea400c01983c50c9e0b3c419409d8dca1482016c6ef28764092005cdab00160fbc03b8015005a38a404e80f90826012c106812109ce156421a84d50a1103e67e98cf4813b38a407c8b890ad2091a016c23701f238a467b400b9b56002c1f78077002a04ac016864d25da4d2a016c479013a37342098251004600b42ce84350eca4aec3fc8647213e4a62095c3ef00ee03e40ba812b015a33c20bac0ad19ed002e00a800b07de01dc00a817500d60b2c151809c82eb05d46b381dd19d105d621a805102ea06e42098cf50b3a197c11685da82eb276404e400b82ea371c0058d6082eb17d40958d6682e33f9441786ef1af20644a1d412d807e10e4238848f011a0f9c1f484e10b2e17ca090c479004643349094015802a0af40ba812108f204b40d680a701f605c401981d70ab2029c07d8c9b040e11043c8865923b61dd480780a701f612440ed82ad1c81076e2208659189e1c4483e90270e560ea41dc9167053e0be491f826d023a31c20ebc8331de906b6056847900660a045cd80fb1a76193c083840d0ad21964143826b035a04f426c90c8835b34ac0d68d0a825b02f4096412182ea0af400a817108f20fbc6fa8eef091e02b402d81db0ca617b491c81d70312156c0538441092221cc64a8c990066476c9a487750ee61e943ab879f1ece048472081f118e209b412c825b0da611242f490d50a761a6425e87df1016224441c86f30b264f7a0f8c033031206d40fd806d052e39ec11381d10b0a0cea0edcef503af193c98c4171850234e2096c28119f5005615e8175002a10d423884d507ce009c94d85851c52124409680bf001e) (ReplayFast.packedGroup 6 0x41e41f38e4f0b0a165c2cf84d1200a215c345816b049100de0968dbd01b6351c81e8771006e3bf4791815c806f00cc01b40db88e2331c661858720f2393c2c285970b3e215c1c780da825b36f48ed812d0eea3c5c134d00327d23d32096ceb50066476c3b88769025a38141348d4704a2011491a9227081a04a42718e4e84d33ad4096828d1c0904b68ed87710ed2331c6618f231dfa04b46a382510096489c8bf8fb0842f3c3c78a8dbd042e0a1478b864b0bbe09bc78a85df0c9636f41dd82691a8e00a4154d029051f1b947fd42699e2a36f40568268850b3c546de828f1c0a0a140aeccc7198616cc245815c851f3c8c0568efd1a8e40f40148771006f1da402583c504a201bc1a480371c9d085e10b8f0f1b7a3ad4140c18921f1085e78b8dbd1e2a331c66182811c0a2e5c76284771dfa16cc0aec217083e16e40ae428da2d20a167628efc85033c8c77e8f0f1d6a4b7c3b887690eea00cc1408d4704a2012c91381291c9e027e04f93fe8503123c3ab803f0872179466a825b0b0a09b483c83eb10de114c31f85af198e330c86d426fa04a019a134ce0504c7120c5cb417d8bde17c4134417982f205f46bb417980e2371c0bc8d88825f09cc0974247805e10547fa4243881632da11dc00b255a3bdc770823782a64674032848d081a217460441ef8bce07bc7a7422f8066077a0f7c7b10c65044628981ef022105f672b817d1c4508462059364820f041c1a64011802208420c8c6b9032108b632f8bf4845711d457f422988f2416a113c64b124d00de01b851e843f1ac45ca4219883e2f0a0bfc219032605fc6bf42199b3a39ac0be8eca84273f3c9334211896a047e08f84f28413083c10c8552840b1c54357420180be10ac7c641b79bea3a8c0db8e7a83f7100c0f8d14323020be20eecb151da1058e0b18ed083af075c5458a51052229e20ebc1d7052a0a4c52541d7948a0a5c53941c589be04020dfc1d3163d04ae09590ff0e8903ee07d8ed083231a947c9416382c636ec0c88d7082c7064c0c68e4c81f74e840eb8dba81f301a40ae40c98ab6349a02bc27121cd011e02b8047037d027e2c28f5680af032497e80b880ab019438980be808f07c407d805700aa011c0648d0308fa41bc13691db0eda1de407c809e821716145e540fb80aa015c023906f212209b4085841501f5042e6fa902b0c0d03ee1008c7d01f3010c8b9405580aa015e97e804680ab011c02a8d63008a4244837826d1b56497c20a8c7f0ef901560648cf2808f011c02a8f02808f081401980c900aa042c07c8057082a441407d855b04a2476c3aa930510aa1dd491e85910b16011c3d287dd097614d4299822505fa0b343c387890f7e0ae465780490ec20eac18f834a81f70324102810b01f21054882803304a2476c3aa93050eea1dcc662923d02461e947b3881709720894159865301920154723810102d607ec05f865303b903e607d8205091e023402a85ed23b61dcc7b386531dc2446c28a80f907da063c723410b80aa34fa07dc0551b6a3c0c8ed87710ed2032402a8d3f01f610548e08dfe81f701540648d3f1bfe476c3b98f670ee21da43b687790bee003c23e91c120ae412420681b504da194c0998ee10ca617b48a688031cba391c37281631d0612e403893d681f33b840858802819345a40df9169041203e402d8205042607142fb800f00aa03ec02a855b23b61dcc7b380c91c8e4d5c74140fb81f63c0a103ce291b6507168b48209038a084410f820500aa3c0c8ed87731ece1dd43ab8055015a17dc00785ed0ab6062432984410192391c89a81670b0a112481a8206843f45a4109c05521ea3b82108c209015a45a402d41d5807a0752106c24b1f91082607c80ba840b01546da41fb8b0a4cea0a6c033215a08a425c87b881f345a402a85ed01f2194c0fd8ca3194a0a3c0a641fb81f207c62fb800f043d03e607c81bf80aa3bf207cc05521ea194c5fa80f8823703fc115824b03c503e67818db51dc249843b98f670eea1e940a28441006a194c58290af09720f7c07c858505c6046c9989125049606fc03390591d064b9c28d8e470a7e00f4372820501f906fe3298441028a42bc2fb800f0aea1ea407c8b05096206fc27287071ff63fdc10792b4838b11d429281c483df12c427241638b3a11cc72e843507d2004400981630d4a436c36d8c6a83af05fc6c0405580aa075a0dfc65317ea032c0a0803d032e402c2678441224e0b8c16f833b09e63ef42888529041242aa0b4c2e70681046623a86130b06153202ac055023205a40058e291dd105a602a81190016330c07d816880ab01540fd800b03e20f4c88481bf01f607ba100d4070ecd07c602a81fb0bee3f4c7ca821e82d344cc702405582d201520f7d13319fd06fe6459109175105a6005816907da3ba20b4c00b2212351a08cc11923b61db43bc888d0016381208cc169019300f404680590ca617b424792390882445c09f824b1eae1614064863f232e02ac2c083a70231032602c813f007a02340df9161019207ba0b4c00b00aa3c3a062d0812089015602a81d7018a05a40edc18f20cd05a60058e3d21ea3434447903c818b075c899805583ae076c85287731ece063c32985ed0016031402a81691be23774401851b02171b94085416983ae42943b98f67031e002c247808d0ca617b40b48ee880ab))))) (q (q (q (ReplayFast.packedGroup 6 0x370216acb0509724bd478a42d18cb2007a166cc25081a022a165d2b71f6d0b060da8fb4857f2fa415ec2491b950ac66e38be10491046e93087710fe21dd43d2803d10ea461420684b902350a2e87f8612811709f432691db1ee21db412587790116010c7ad421988fa2e5a107c03b051508263b687790eea400c7b08e071f6e3bfa0e2c2bb0389038628d8e82800309f42f3919d270a1dec000401f800e43d4070842b00be051400380470aea1ea485780db219208b4277820904324ed409f84df003e0ac4173820f21dd007e12990812042007c7de9106841315d4104417b857a3b1c0bd8e78857b064c73442b99ede0a62107c03d041e449a070c007008e15d4070820988ea1c347fd82590e861cb436f820881c3011c07082198aea051422090c9022219d435281f984b207e2070c575028a011c10c820f088242bc86490ef0962038210cc03d0aea05140238441219208b410c827909be0ef415f8fae856b09cc7ac42ad889a11641c742a98d7610220d8c56703610a6e20685a51805057680788610ef20572147cb971bdd0a2e2c78f65230905462ef8150850f3fe47a0400180023d6a03ac575085201d2142c58f0bbe42ca08fc513023e144213cc13d219642bc26780110216449a12cc74d07361d0a08fc4b1023d089e0058da4843f11349ff93b50b8240b2027d1db0eda1de43ba87571c260994145827111123d5c9238259143a2c440278691043d08663a590ef074e086a103c00b040d039e3a680e70e95077615b8e4c82e32c3c1488b2e828f0dd40ee410b85c6051c28540dd82e21dea069d24d01ba022a00fc7290e95004600f8010814f3c747bb8e90813b193c0c980d2806f13e49554007813a001c053803702163bd40678e0f00163c246e482191aa610544aa80451e4221541258b868433002c78491691e4219341438121160a019c1358e5909ae0b149e9410b806e0274053810b01720a342169169045e08645f48dab0492358a10cd1cb1bea089c77b410b806e002c04e80a7019e325c6d58c9b1dc202b469c903d0eea400c06d8b2125fa16dc77b9021051e4e2a04ec00708e2029c01b800b013a3c242b7821920ca39640338dc904d609e405c810b20f109e60338e59056e02b47918d531e4209443268acd25662c6a04ec0071c52027405c421988e2495c1c783bb271e086204ec037014e001c71484710ad2135421a83e7013a3c8c93c8c03080a13c42db8401050a11ec2ef925b0c9e09ac4a2820b23a104de4068f2081b710a409b84f1215d008620f85b9170e095c16e80da800f029c01b8007001600847848dc91e36354c01482791dea033c20a8e0f12aa27d479083dd0b66428a13ccd531b9233240058f0904f2383c022834901b639647908c01214909e620f8cdd1e4649e460185b70aea13c4106d0211ff64da487780e72821008600380b90042083400380a7019e102c64b8dab1a7240f43ba900308522c8497e92790b6e3bdc2788c7920420a3a010c20d006e001c05380b9083e3c8c93c8c03081616dc278802117d61322010cf23083e300c2db927909e20a142d2840b00ca12342ef847b0c9e08a40108cd1204200cc15440218bbe193c8ed80330eea1db4814900310c214dc01082791b410a162058ce1099109e613690eb11cd08a63278b98841b00dc00380a7013b193c0058d3f1b6a40f43ba900f2006413c1d4923b1ff5001e01b80a7000e37240058f0922d23c84326809d1dea02b47078b0509724c7410683de813b002c78491691e42193401f80ad1c1e4c741258200800f00dc0538229015a001c8b4842d013a08bc1138be9049236aa113cd7d0496089a117cdcb050a3bda113c27d166a16142ea85a51b4221744318cc50f06401a04ed1690139001e056803f22d20fbc04e8201049611f4327822f0bbe09f41138d7d05360a745f48dc3000e1ed43e786ce845f092c0a283d30c9e01ac0f08dcb1e3a0d2458291db184a3dc472d84b901ba1dd43b9841704f2063c8078f67101200b415087e9145e0eca113c47d0c9e08bc24d8be91036089c40a409d8c9e38246b18e110bbe00cc8129029013a019a081c1031b550a360058db51dc20a1693087710fe204b2114c037014e002c6da80ad04522e5c6ff42498c9e15fa11dc27d1b41029e01b80a701763b040058f091b92033c77a8f231e4211ec326931904923c6a053c037014e08ec05d42278d9e403c430822684df1dd4430900f0eda32546fa82271ded09a61b4874c8477193c067800b1dc24bf411d40a7814e092671480be814f029c05f42179cda370a06dc4350fd643042d9848b001a1af427785d1166238dc82640a7817600dc01f80db0872300c2db801b0816017c1f7806b07a6193c05384f1018a085c033826b16662d1c20b880711061b0c92186bf075a093c58d868d1675085e2778c030b62102c8178e95076a13d43a283eb0e52413206dc64f00b6002c7818db50482062496f93190eea331422284472006205c9179222806f00dc06d415d8c96177c13e8483166a35f47ad8edb1f6e406c180863104624144026839321c904b69af8b0481b73ba40678e051b7a036c9c38f1681b736f47748f1501b6351c2c78e9681b7033c7028dbd22d244cc77e40379e2a085c6de812d0ade00dc78b864b0bbe036c6a3903d04d21dd206dc471198e330c01f84390b0e) (ReplayFast.packedGroup 6 0x14fa0bac4750e1a4b8410a85670cbe182408c40758ed212e42c2865f00e9058e78e80471e350586871926082bb002c6a0415ba4f213bc0e08214828b1dd46628861102e368414d917682771af4154412d8b3a3d0c20e84730b42174435d85b121b5046e1d2865f0255036e06d9020804319640104111808e007a086c49101cb191c00340dd8016350a061c00b1a7d02b632485df08f600a404990290eea1db466286eb0dce400c4308757102e1acc7a3849b059e0f241e3825b04ba1f7c405827f1136212423385ab0c5d02760058f088117002c785407da5fa3bda027c4410cbe4cd468a861105c20bb41df874c809b09f442c86ed0f090026377858f230a00243fa84491881007e32c800680131fcc8c24005801636d2001c003015a002400282d10016007c6da40059b7a000c00482d1160a13340a28575247e13cc00283bb023a3ed40b5803301221dd43ab8f4f1e2d007e005803f028a10dc785808b1bfd001605680048013000c01f801f040217142e5902d089a4c9a002c003007e007c21b8005040217142e5902d089a4252002c01f000643d47148647000a0b441a48b0509720024103800b1b3a2f646db8db902b63572004ced11b8236c46af8dbb1b7e35c406e8fb6800b000c00f864700120b440028066805b05748d44005828a38a487a800b007e001404e8f0d059a3802004c0031c5243d4768801f0c8e0b441a48b0502c612e48ed80091e22380c65e8cb902ba3c4a004c7731ece00b41048f18800b002c0274003803e00240018005015a2f4c5eb8da707de191c0f08d5b08fa09c48b48daf0bce3d3c60781ef228a01f453f87ad1ed608c41c9804d0496093c3d187b30f8e1f24172829f0fc221246b7905127be47e2002c0ad000600248b480050cee37e2002c01f0cbe007c0048003000a03948b480c31de903960018009003e32246468df122d23bb432f810c800700240568003003e02b48b480e51ace30b432f8d6481cb007c32f801f0c8e51246e44003803e197c072811b0012001400f864704ca000c2b7842d034e0ab492d83bb0e22378495f84b106f60df42d886ad1f0e1d1a072d169001300240728009015a04440058def08fa2e5c0008ef5008e3b92088cdf104ea3b72004c01f093a002400f86470222197c0058d5d289236da088c009003e191c6af8db100a251242408dbf008e0ad46e040098012001400f811b0cb20b6c088411b803e197c16a40e5844e369a061c647001601ac0908f3501264e343ba841710c220044218ef7166a35f4828823a800700d404987710fe242340f0806b028a2c1409084d709720b141ef91850b22019c08d812d056e06340018b1d01ca030c626411b81261db43bc81e11e424c747ad8221009a287c6268b1c822315bc005803501261db43b887790fe204440d3925b077612e48c28e011e1a0b0480d4111801600d404987710fe242343b68779160a048425c811b006a46147008f0d00ce3d6c15b818d2729043677a80f582ba476a002c0ad0009002616d80ce800b00146d580051bea0b6c16b8009000a3bd407a8f3501261dd48018ef704de31e207ac0a705ca092c6be8ef6814f002c7704009800a37d400280471dea0b5c005847d22d20a3a002c10d05ae007c0028d610012197c1588dc48013002c8b48db2800b007c32f811105ae0434004801f0c8e001470691cb01e90016930813b0ee21fc4846876d0ef21dd4807803503be15640a28b050972029c1ef924724be0a7414f81b5000a0ea410d816b0442039209dce5723963952088c03505ae002c086804722d237f48068f04821b0b6c086800905ae007c32382d1022235946b382851ab1044615f8dc8821b007c32f82d7021a04448b48e0f239608ba096cdd52396374a088c10d05ae002c1468e00821f0574049410d85ae11f400f8647001204b48b4810d021e4abc2ac83bb085a45a40a28b05247e04442588f9f0d5a1d1c8748a9e821f45a472c91cb1cb5043609d84bf031e49843b8908d0eda1de401a8067021a043c790413b80ce043472c412d80160a34784411b8016392c8e58e48821f0adc0b040a784fa04b478f404f809e37f2004c2db014e00240d1813b007a0b5c00f86470cb22b2c1dd8575043606d408d82010496043c6b28c2d1acd046e0058db717b235741248db8814f0b6c00482d7003e0eec01a800b034604ec01e807b0aea3ed408d80a70402092c88e839f04ca0dd493082b30eea1e94112411b8aea0eec0d18fb5036a04ec91f811d160a133c01e864708fa13cc100824b021f09c48d340a782363802027c00b059a3c1a004c2db00120b5c00f804f22d20b941258b050972029c6e282b11ac1029e00f864707be163c07a931d1e3d013e0058647021e36cc6fe8b971e09002609d82d7003e191c220826702ea45a417281c70496171495f8b4508ee019c1e180a700122fc46b28d8702ee3732004d2db0eda013c0048e8e814f0f0c377810d014e358c5f486ce821b064c086417585ae04ec01e801f04f2002c0bf817500cd09e6047827882eb002c32381751c0236dc16686591e1905d60058647021a2f646ae82490cb236e2086c6ef25b604340ba4279807a065c2208278821b00d48d7903b07aa0432172c03d02762caa0aec77502ba1db216bc2d705b7197c00f42d79dd2007c1688b050972191c16a8dbf02a2)) (q (ReplayFast.packedGroup 6 0x64e0028dba82f300147884175800a32ea0b1c0051e1d05760028dbc82b7001475a4159800a351a0a9c0051a6905160028eea826f0014773412d800a3ba2095c0051d3d04860028c8e82370014727410d800a3942081c0051c9903de0028d7081eb001461540c3800a38aa05cc0051dd902b60028f16814f00146a5409d800a3c4a045c0051ced01f60028e1a80eb0014744406d800a3c0202ec0051df9016e0028ca480ab00146a24037800a2eaa010c0051b4d006e0028bde802f0014702400f800a380a005ccff000b022c03a8021088249e42778059002e445c60185c50b620014248805b008e002c12185f7001e094c09f848d020607c200bc07501160084002849100b6011c02a809d0016090c2208c0324f213c403680a509de16c401b80a7243a331440b87731ece156c0c4801b0bee003c72d807d097e4c3c9ab858502b2017428a8e910dca191c30a801702ca0cec07b811a80db022c010844100ea300c2db8055013a00dc053801b000a016c2fb800f0922011c80b81b51cb601f403685851d22084412a9334814f006c00280c2813b00842488003000a016c0238ec280ab001405c401b800a124402d8047003600dc07a800b014d00de002809c803703d4248800500aa016c023801b006e37e2045c05b0922011c002808a814f090c05340379832029a002c00501ba02b40ef8036815b001405680dd8bce09cc0b040ad80aa02b2002c021088211ec24880f50c9a000c002821701ba300c2d282868207040c80b83a5072e04aa081c05b0bee003c1d38399025503d60108441000a037402d85f7001e017c09d848d011a056a06ec0551ac503263878268818712440b1805a813b124402d8047013902e624881c100b5029e02d85f7001e197c163822324a205d2050d3871d85015602a8099243d016e010849100b6000c550405b80363bd4010849100b6028405380cf0016472c90540a78172008402d80a1015a0164327801b006e45cc59092ad0b4a4c640538eef02423902053c01b014e3bda05cc01b092200840018ea2815b006c6fa40a78bbe11ec005864f004201ac0189009110e40a43ba8861082e3684317880104f64c52050c21900b5027600d8ef680fb396c89a8f1c809b177c026907280b7006c248810300b6002c0108be91b6a45a415e405b803636aa01bc0a70037124408880211c52002c01b801b1e0500de01090f5001601f400d84910042000c02d8f0d1b72193c01b407d803612440108003048207fa00dc02121ea124400d8075a43e01560108491000500de96f8cc5102e156c24d8445088e015200dc00700421084601801b00be17142de803720610156010803f25be062436c402180ea015469c805500420b4c010809d00aa4bf40d340218016015469f802125fa0272010c07d00aa00845cb8d02813b027403e800b004201540508b9f1746037407a8cfc814302b4050809d00fa01540108349005b2eec6818bb7005a3442050c0ad013a028403e8055004202e46ed8585166a340a05cc0550191027604e81df015b01546aa40a180aa492c03e82290041027602a80c280fb33cc02ac09d0042193c02a852b1b950156014809300fa1dd480180550cfe008202ac02100aa002c04e80ad1e0e09cc05040ad8042002c0568f0a813b027401040a18c9e028202ac4910172043403e848d004240f43ba900f0c9e124412880a1209e09b41c18055017e405c20f8c030b6e0194246840b1e4643ac10181cf03c20ea42fb84910692432400384d500f617140bc81cd1486294c70c826b06de0ccc8f68a54821b01f420f8c030b4a008481e8cc5102e1dd443090030c9e124423d85df025a31e47a0862f04da1b942ac871d202e41dc05f407d80ea029c03a8dab00fa01d40108029201a37d203ec07500fa124408680be825b051481e410d804202642fb8491020600842ef847b00ca12343278029207a502441990290eea051420685590dca21841368c031f0216949b5409d8bee064a010c021013a0574005809d004233bc24880470cee350a04ec10d00420272086c491008e002c010880d1e15008608680211aa504360078021025a01d469c4021821a008409b810d083a11cc00783e30b3a3d0c006801309b6133409d91c70591043603a810d0922054c0238dad00ae37da0a9c80d1bf236bc02bc05723b5043603a81ef021a14ac0a941ef80ea07bc24880470a563bda0f7c491008e193477b4153a5fa3be2096c65f025901d60a980750325054e0f781531aa907be0f7804508fa01d420a810d24a907be03a81530922033c00f8e108327124400f415383de064c0a98bb7049107be03a8491019e054c68140c9819235320c9c1531aa601d60c9800b00ea34fa0efc64d08f608da0c9c491017e12440238075032635520e3c70d042a197c2cd8595151e215c08c419380ea33cc0e3807524c2331440b81930c9a11ec24d840d180649e42ac85f7001e124402384f1081616dc32f820c838f01d46798035110d058e2fb816280eb054c03a84910383011c6e5407580ea054c0058491008e3c2a03ac075082a17dc0078235225d01d62488075017d054e20a815280eb105403a8491008e17dc0b19105247a396c25c93cc80eb00bc20a847b0c9a49c4123921100ea20620d3c47d1a0505d6265817483274e1c6814177a41a1dcc7b390ad267a) (ReplayFast.packedGroup 6 0x16740ed810f1d7d02160168ead010300040668f0b0302419a022d3a90cca02d42e88253010202142dd928f252100de06680ad270e04b401b80451c520562022c173257a058a01bc02d0062011401b8181025209441544037819a440c106402d805a440c0b98113006e029c2b980cd087600b48ef847704e241243bd8cc5214a3c72089c0cd006e3c8401680cd006e029c78e90a50ee21da43b687f9087600c408990d71ded044e2b980cd008a01ac235825100de048c3328269215e4a449d2847709ce12c478583ff032e044a053c573026204cc01b8c05014d04ce0188037223e03347854131a1e2033401b8ec51e15029e0668f20806f440c016c037016600b401b80a70262054c0c69067019a04ca098c25d005a04c401b80a702fe0a7c696417f831a43e20a9c0cd1a6504c60988019000234f2053c22d005900de001802d0262054c7e98047014e4af402a402d805a05fc018861f006d05fe0168173819a02b2016c02d016605ea016c02d0166354a016c031016600b40bf8172805b034404c802d026234ec7f5807121f105fe0c78031012e1dd48018c790dca1bbc03386650a4105ee0668d5482e708c40668d5082634e1c0984133a7a2350a098c3d3003204c400180a6826302cc6aa4037800600dc053411f84423a4c0598d2a81fb3d3c05640f9811a05ca070c64b1ec230ec8f840d5875e2f1406a82990c5232a206ac2990c420a82066c01915e20442065ce29016901e662582208033006403c811101320ab203cc13322d2006632c801880a702cc0014019819a0062028c18902610066003843b00fe121c065807900a6006409e80b30ae63f442288453219242bc25c84cf09e60bac07c80fd00fe032c03c80d502f602543b680511dc1035603f92610eda1dcc0288f671e0603840bf80d50a7d03f67388ef5241a1db40db8f088033026405a800700fe014c0d181af013201e40a0803d087615c40ce92911f72047c008801901fa04fc89241a3813202d403c800700a601fc2438099028215c4438819d2522114426784df09e60bc408e8c4516be1d32029c0070876014c03c813d0346071405990c9215e15f42678196836f39bc6a9419d8ae202d40a081c280a7001c03f8487019601e404c80530ae221c422880b52502050491f84cf09e6047484c8ef5013206dc77091830ef6331414292df050d014e04c80b500fe121c0a0857110e248fc94884510972133c279811d21324bd476080531e3501463fc8779090e21c422992390ae212040288f4504da18fc32085a50b6a1cac1ff914909ce070a0cbc4f302164b22065c0cb1b5503e60cb92b4819701e40658111090e02cc2b9865b087612ac2298cf3005e04f404c80f91b6a104473787ed279e0f6a065cdab03be03340dc8cf31b92032c6c28dc30a360f0c147848122d236d2065cdc900f2032c6e180670dde09c458940cb8196050401e819d01fe12e4107428f8bca09c485841b980fe0572066c047087624b4023407980f2011c066843b04e9033603c8571008d01e603c8ef5056201e404c812d019a0ab414740cd9b5601e60668e5900f203340dc82b503be026415e910508220ab478442bd837201e406682b503be01fc0178099055a447c78242b5819a37220dcc1cd019b033400f848700f201ac04c865b087635d405a8573055a3f44723845308222c02066c1b921ae007c03c81b9019a01ac04c8ec51e060ace15680b48373007c06680791b860ac432d8487013210ec2b98fd108a60ab40dc8db48563077c03c428d84964eaa0efc06b0267026405a40cd80fe007a03cc0791a72033403c81df226634fa066c07919e501fe243865b274d01e603c8ef503be01e41478daa80f3077c15880792266391a03cc01f0562077c146807901663ab203cd2610eda1fe4066826d087a014424084870cb604cc2b88ec908a6313c320863f0e5616941ff84e7247e01e403f901f22cd0a360ef82b1003e0ad4784828d03020acc78142b5a2660ac2159c4bf26550ac60ef8dc90bea36d2146c46d087a4de20efd1691a7245a46a982b103be00cc146935924c10a362c2828c856345a467941dfa2d2077c0a980e528910ab62b980f88553442c913429f9efa00342188151090a443c602429b8bca40a2147cec51dc10a3621285b30cb6174207cc65b13da114c24385b301f24baa0ded1690169023e047852503790a1e7528ec51d39014e74780531e110a167628ede80830104235843110a6134c1f3427f9c4e3634018825a809b192c0264267808a099a13ec181048509e658b8dde803b16548e34011803a004213ac657008d09be01892e682ff14b40bf410f98ca319c0878ebc84d315dc83442319a9e2ecc5d7810e806f00dc118810f03bd099e24182b484bb40ac7db425b98b6315c0878ea4849f400c8624249890e011a123cb5715aa0a5c5aa41518862167440e41478c960542002c005028d077600281dc81f7001407d4195800a0652121c00515090906002885a847700143a84237800a1e62118c005174d08be0028ba88453001478c4227800a2eb2110c0051da1086e0028bdc843300146e04217800a36fa10ac005198508360028eb8841300146144207800a3332101c0051b2108060028d8083ff001466741f1800a331a0f7c00518c5077e0028d48839b001478a41c1800a3ada0d3c0050831))) (q (q (ReplayFast.packedGroup 6 0x4bc1d7807880430084002801700060154067812b011605bc03e405580a2008400291b501c6118c0b5807d00aa081c026407da1f202e202ad0f7241900860028021002e033c00d821b044601460ae806b001e014487c80ac80a3000c0288237004a31541104025831e090a002c03f000a0094800843707ce2fec2268453002e161402a807d0066024c3ba875719aa3d3c114407d843217ac10b407184fa061407b4055814a1912012c005074e1ae4038801707b2420400b8005000610dc01f8bfb04ca40041d3807100b231447c281491f220764003872f0e6e4d0c1098220800b005c02c803f086e0f9c22680ab17f6400403883d9011a001402a9221004a004400385bd080d015635e82e105da091407c8c030021001600b8059007e38a421b83e7089a02ac5fd900100e20f6400282f505c20bb411c80f918a23e140038f9104ca000c28487410e76015413c837d0441015679281ab02be0152002c01700b200fc714807d086e0f9c22680ab17f609948008ccb05123a6c16f80070b3e172c88b850f0a120b0c39d800506ee3c9203ec437002e016401f807d1e5a0a0c58f807107b219649d980c480fb005c02c8f2d0506123c58f807107b200fc04483e707d6114c12a82f90b9648e2038c03f002e01648008437027231445fd808680ab09949ed404f809e080c03880c2809f013c100816d01ed013e038816f00f901362b381c6801f003c04e402b8056020a00bc001002d00de00080b30a5a01ac0268d631bd200dc372870d1c1e177c00c9029030200d46e890411be900de000846d1ac612ac0278e0f006e02f2027c00108da12ac22c855302d6029c25c8d63012a1dd48018f4d0b0a225c97a8df4809b0004007846d0c8e192c05985650956116402685530e1a37ac6b2871100ce061c027404d8c8e003c2368565095602cc325861f02d60134027c00121f23592026c45b08da2b4438692b90e9a09640649047009d00f6386803788b6116408c400f806e00f400780af04e645e43ab877523b6064a007c0010c96177c0078d6123b61dd48018f4d20e616148fa8df2807b000401b803d009a37cc00085e704e605846b0404d806e00f430f804d026e064c93087750eae09cc11d404d815e00da020c0011c1100f6000803f007a003c7be8e0a807b43d40578178806f00046808055091200dc3258a971a9d00de0978001006e34bc02a8bb1176a34042f382730162349467890f902c24eb468480411a6d00de00080551a020ebc0588d24800300dc000803d019a372c05d80cb01fe014c6ca804d00ce192c2ef815d08da15945f78beb02024b042d285b122de1c140d08d848203000401e80cd1b9602ec0658db51f6e309c3bd40ff800205742b280cd1b9602ec0658cf3005e414c21d877b0efa1fbc3b487fd01fe36d42088b7913e21ebc1ed40ff800243c40ae40bb807a03340008e291b962ca4679404d809a00f2042c43b010902de332874a807b000401e8dc8806f00dc0008dc2813319849d3404f809e08aa042c6650bb1020e09480de806f020c0358001017602dc01b8083017647d42c28099019a02cc04280011b963f9c6da40bb8176032e0008daa817703340008dcb0176020c0a08037252212e401e8001028e372205dc03d000237246ba85df0c964e5a034c0690b6e2922041c083000203346e540838002099c67940419fda0102040c43b0ece1fec5bc812300a642bc94884e709620ffc0cb93c680bf10bc9e8866300a616749d4815100af1744266823d0216095a01ec001019a372c000803d054636d201ed3d1006f00040ae402d88220f7200cc0951e7231e2000c00100ad003610f90be8003043c01a911f021e4e1c065802d0002043c1e98019001a4f44725402d80a6026405d810f005a44cc1e98019270e3c2a016c00108de10f40a0805300be04ec9608081262e160427781d50cc230142d8813f265e13d4041802d04c206bc9ee8100805b00b4895868b0e06184a016c2bb04090006000810f07a6006401b8f57049600b40a0803d021e49841ef87750ee212e43d287f1226e10340f180ff02d60532016c10f270e0f4c00c802c821f000406680ad019a3bdc066800d0336396a065c099000602ea043c5cb000d02069da85c12581015e000805702f500de2c78f20805b396c006c02d013202d40668037010212142139083010200340c0803700d60fbc04390090ee21dcc84687f11ece032c9949105226a069c4029387097e338c8c2858b0b223c840878c050ab2059a065cf1d270e021e06592bd010200dc0438eee821f145c28c880a8197020401b80871ded02865578af303da2bb2042c087016900360168ec3001a00b41318ec0801b00b401b8081010a108c2428c051d460f8c7a1800d221d021601680a08103033401680811d86440c0408085005a348401680cd1a52026412f8fb71a3e1dec0658cc5214a3492042c081006e00b404291f50032044c758802d006e47d400c810e822700dc04291f5010200b4089803723ea00b4018825f04b60b2c08f4113a70e3a72053c46d0a9902160428081005a0334053810f0b0a033405381310226097c08fc037005a00c40688ea10aca3edc3bd8cc5012e30dc0c692d9023d04c60169135214a475c7534113814e00b4068811304be09fa089c0cd005a043e8998ea6814f033401680311c52) (ReplayFast.packedGroup 6 0x5a010c021008100b601380210082027403e8095226a16140148079002e0084020801f016610f49e880448053435c04a40278042010404e80270116025400b801f23ea1614852877520063d3487a8078804f2bc400b402180aa022c0168029002e11b401380510042159426a842f012a49ac2c28e5d0b3e165c05388570bbe476c2a6824f0ee900b600b802909aa00e2014c07d004e00b404a807900aa021c00b80b3002e15b401a846d0066022c81e864b0eda00dc0448411198214540144037a1e2005a016c02d016a025400b856d0cc200f404c402d805a005a013c02700aa005c21e8565006e022a016c43d005a025202ac07f002d00b6236856b0cc600f4255402b85222bd2014c5df00bd009e0f080b4803f022c00f85df012a00cc014903d0c96409481487750ee21bac3739003201e1e943b4908d0bfa015480c904f04a2162414e827b018a089401482fb00da062401387c7005a1ef43a4869f097a031c015406d85f60ecc3f287e10f821a7c06287630092049202ac277049a0a72016c3b10ebe009e09392d6803f01e404a808b006601b400b866108fe10ec00f8027010e15cc8ef845b221201f48a681511006027425c86e523b6063ca054027802e10ec00f866100aa00a48e1876d0ee21fe43b487f1004e01f49b38ac31d9e00b200fc559003e477a036c08927a2005a019c083012233cc03b8d2725be1dd40368d5319e600cc68380751a7101de0408d4c80eb0564235807500ee3352048c0b102b102060cf815880ef1614941407582b201d469c846b268e020a03ac0771aaa01d425c814680ef020c25c8cf302b22bc469c85710cba48f420683df0b0a4bf49d485d1047a095c17192dd16b101d66a9806d80da0562037c5a1051501b621d88c70912020a013c189000219847be815102fa009c25c880300ee470a02fd39b2051010e017841121a5006623593468003000400c8af1192e02c4636807b0032121c9d392fd015e2bc421d85710d120bac279850909723b24228867b09ca1444079815717d600d404682af01da010c0918a9d012242b43b885850ed24ea4125806f177100662b882e70d061cb403d8001091210ec9d391df095602c42358ce119b62fac03d805f192631640c493f70031017e32585df00f600d49fb9028803f007c244806d090a11dc03a80790cc6025404480b30106012c81e8cc500be020403e4075803e1224243808b012a1214044806d00ea02cc04140758c96177c014807480db007c2438489004b021c04582810129007e00b815d089a14b4036801f091a033c096877f00ba009401980970ee21da40ad800b00964b4c08d401f82ba005c0018159003e123402e401f878a01b423b903d0eea400c00f80ad039a2c2c886406d8172000c0ac8017091a0574014824901261dd43ab8f4f015201b205cc15d049202b4140815a80af197c21a8e5d0b3a015c2ed40a980964424128911923b602e42068775229a1e94116810d04de088204dc411220901d60a7903c80e3123c243801680b328c45b681eb156d0136208804b035900ee3429294806f199401b40398ada11b443892910416417a007c00f006a339a007c46b00f9002e0ae800b001e04b401d80390125003e0ae800b02b200140f08e2909ba003c03880330016024401cc7750eae03f2005c15d0016056400b8047019e04b400284dd0235002e0ac8017008e0784067812d1c5210dc00284dd04fa01343ba900f0ee242340058031002e033c096803f000a12e402c8163032a489403a81cd2282032480a400b808e07340ac8017019200140f08047019e04b471484dd04fa01340f88771211a1dd480780310016088414d90370dca161400b8047019e04b421b8059037e001426e803f0caa12e4046809b18a2048c8b380df018200e42eb409b802e016402380cf025a00fc002824b053a0a8413683a918e20994069934280b7102c02d408f89ba0012026c09725be00c4081400b8136013426c80050016023c26c8005044e08bc889408f819e45fc096404d82b2026c19981e1002e00147148e75025a033c023804d05ce0ba4103820904e605a41d782b705122d3a026c04d030e060c07b404d802e026c714812d019e001426b84cb0152013404740a9808e44ac0ff90f90035023e00280cb0a960ccc0f081a9002e38a409680cf08ea011c73a84b9011e02a4130861b1606161485682730431032e19982610195013600b8e29025a033c15b804d01ed032e00b8e29025a033c19980051cea12e452d82b701ee08d4856409b866607840ac8017000a026c0078047019e04b426e8e7503ba040c0c181b304d6296a04dc15901360574065818b21f1032e00b800509ba032c096409b83160564002833303c206cc73a809b025a43d41358a5b056e046a04dc09b25b61dd43ab833303c206cc00b818b019e011c1308333000a39d452d82b71e9e043204dc33303c206cc0c5800501ee0ebc15b895f14b6026c52f40cd819e005a065c0ad008e033a064c5f701c900060008c10818b000460940bd8002380205dc0011bed029e0008dea813b00046e840958002358a045c0011c2102260008dfe810f00046f440838002340a03ec0011be901e60008e0e80ab000460a405180022ffa005c001001500860008bfc800b04440288005002e000c0108055019e051409580b9275e)) (q (ReplayFast.packedGroup 6 0x8c22881e12522142493e811700221a14944800d810a3cac031800d06be0162002c03100860012018c15d000a00c4003864700a60444056903d0eea403c961402380061c6c7bc80228063009c1d48025808e014c32f857521de4e0c01e807700ae0092013c00302c500160ad8d95000a009a015c08709de15c4000866500624faa013c0191d45001621d801f07520014761801700b63ab4208802a800b49843ba9003000a31e43729292800b187c00c8665000a15c4027805b00564e0c8778027074e01da03ac0030002409c027843b0e561c9c38d8f790d460222007c08f001e048404d801a80c7075c1b9805980b205c414b81fc80b32b345608295158d0126031826d053100ce17682df01550096051812d01360172006c00302d643ea001c03300320444019929b0b0a0064012800d000601240e0820306ce0832024c03309aa11c421a80190ace144c0cc929b0b2e000c003807b041606c2019c033009211b4096404980b604b2006c00d004a00fe0f0809c8067000c00680cc806316c4045402580a6007c00580b1013200c40498003003e02c4005809900620334096803f08e201d43ba803307d2161466a40038cbe000a010ca33146e0a5c50d4003804200940018719211d000e01283bb0092011c10680250bce09cc63081ef04061c6487c8161000604b45e48104809300941dd809e804b008423a80470e1a01242b78259004a1d0a024c047013a02d400580a921f20832012c02504c2072a015c4a1093e11b42518451008601240158039016e02e405080bb156e2cb402c864315122da40b281e681770a5c5648aaf00b2190c526816503ce2b8a05ccaf3052e2db2050c46f093e02dc050804901720a5c1328b2c8173127c236846f0086006457b80bf1d7a365c05c8ea4816f127c2518049005600e4250846d08a2010c5bd874d16662aec02c8643152205940f38b6a8143007c251849f09420124015803904a2028202cc64306e61e52024c0190086007c23784a308da127c2508049007202dc125805901763634752903d0c9602f205dc0190086007c23784a3093e092c024846d094200e405b80591d82192c061912f0175030e2c280e70ba1030611c82d880b3012425082390072127c16c80c100b2284c0f68a348183048c02c81f503d22ae205fc01f008600642fc864b017640f43aa80bd8ee23a9c3b4801708863a7205dc01f008600646c68d99009a005c6c740b784da092c5bd8b7315760e140f680b71702042414e87b5198a1fbc81e8d8d26a2364a05bc10904da092c599829d0c862b9c3da87b716d62d946628769054e0cd417d903d00e60ecc5e68b188093128424f84a308de007c0218019016e2dec5b9874d166601240f993a3152101265998ae716ca0bec1528b570706092c0848b7f0d62365481e87710ed201cc0248879248502de25084a3016e1d3205cc533247902de24f80b7165a02dc24f801908de2dd45aa80b916e208f45738b6104d60ccc1b98b431512035c16c8a30817318941198b2d15ce2d849218879108623842d48b6f0af24a8a05bc49f08de0a541328b088057091c05b802b16e502de149829515d902d604e80b0816728945108297143102c60058202815f192c8f3406b80d6052a055c06b04ad00ce21b803280a7014c019403f807e00ca037c65f00dd015e0298056806f00dc0fd404f8ae202da001c003009d02a6001824080e301c431f40a780e248e2052c07f1965028e001811a8133000c061408f800603d2044c5130bb60c5c2e88509022e3cc203ac00b0381008601a8098802f109403a400d88da016a002c035118d000e047805d000610a404384f109de01f42d8800d025a03340168037011e003c0198005002e445c69880210b8a03ac12c400380060272006c003001a02fa001c0890852021c27884ef00fa16c42db808f001e197c0014089a79a033426e812c8053027c0ad4003814601f42db8429014a000c02382ab05ba1a0c10d8089063a4f342ba822d005205d425c81f901f6095c0bb81550bb502968a5812c814740840758ffa812f0ebc15c929e811f025c047809f8016027603580be812f0d24096815d00060272047c097025a080c047803304a2027a047c097011e04b204ed1090065025e0668047041a0374101405b806a21c2007c05b001d0256343800e81230844007408d8376003a00bc0172851022e601800e811307240074087a4f2003a041d161001d02069b9800e80ff102c007407d9642003a03cd2fd001d01de80b800e80eb4ac4007406d90e6003a032c1d3001d018e796800e80c302ac007405f8146003a02ac063001d0146030800e808b005c07440438162003a020c1d1001d00f60e7800e807302940074037891a003a01ac489001d00b6032800e803300640074029832a058a013cea508223aba012c0170e5a1b7406c4021801e1404809401f801e02bc0194017811a003e00b843b004e066c0078025006600a423780bb003e02f402580b5027a432493b90af0972139c021401f802e009401082b3003d0096007801708760084059857100f209d4012400f804e003c00b80950ae24a0425c92f5002e009c0cd807c801f025400b800f0053008400f8605002d009e013807d012a00d4010809d011200a404d80328053005c04e8021005a121c0148f2700f100d601681bd055a) (q (ReplayFast.packedGroup 6 0x40238059096213cc028811d000a092c02e925d0b5e0032000c021008a114c036803b001e005c00885f70002016c001928900d6017418a9027000e039c0314003803a00ec0078021008a114c036800100b6029c0048011207a1dcc7b38775201e400c00b802300a20b8c08a811700160014284824b0972000c02e925d1e56161483e86e52649003e00b8009001e007400a903d0eea403c019801900a2045408b80050a12092c25c8ac524b90066007803f008a114c036803b0012005481e8775201e00cc000802322120074944925d0b0a344a000c0a7026a050c00080550b6a01c200ac011231600246da400f801200546da80150042003c23f8dca802b002488480131e1500260048079007636547618013802240f43ba900f00910026004879d198a40f400940098012004e03f801300f2008c0088dcb01c2019a004c00900fe008c008903d0eea400c80780290496004c02b80ef00cd002601180110c9600240c5818900fe01e40098da28013004400c808b00f2192c323807f005a008c015801700260054033805909720022011c03b006200940118d9500f219dc01c4025804a01e40088027005e30e401e402f804a00c402980130032022c03c802d0022009c81e87750ee6403c3cf8049002e008401d804f25ea005425c8058804b0044013802f006200948ed82510b1e3cda019c017008e016425c84b107be13cc2c28051023a015c1258004804f00c40138011006e40f43ba8079201e010c01a403180621044019875500820692007c411009600740078ac30b4a01742e8824b0b0a0132024c64b06ce00a4020c5850496015a008c01100820112003c075000d00160028048801b00348614043800a02ba00fc01f000d00ee02180068007000c006803a80bb0214003400180024522005c0010016023202dc003001a149a02cd291000d015e9d4800680ab0004041405380060202027c003020d011e0e18006808b016c003404188de001a01fc65d000d00f60018dc68073000c75f4037800600346d440358006003477940338006370a018c00d00063bba015c00d1ded00a600282a0804f000c0068ede804b000c6d9402380063aaa010c665000d007621d8006803700346d540198846001a00bc571000d00466e480172212004200bcf09000e005c05280131e42000c003800100d2019c6e4801100863a6404a8423005a3b0478d920d0ae219943ba8773201e1e7c00a9291097242b42c285db0496025c06a826d1d1e01dc0488065062643ba00ac0050016048c0fb81b500c2346c0734013800e0004034842300560ed41dc80368023003477a400f800e00bc3fd87ff0fde1dac1ee828d00e500060008006801b0064003400b806a001e005803f001e056c003800d086a167400580270cbe009402b85d10bb60ef42db80aa801f001c00684350b3a11cc1f480131cba133410d801b040605f4037801d00ad00360ae812d014600a401380070016003c04d821500ba009403e85b701b5002e005805302b5001e0038659015a0014072812e800b00140f0809f0cca15c400680d1000a0ea41d7801502861d2c3a686d500460a540108011061e00c40fa8b5d16862d4a018ca291686289a010c00d00460a5c2b883a9002a1d343a586d5028600141d7938f01a200c401081f303da00e40198a0d007a02ca019c30f168600ca01cc039142d00ce01c8a10804300c4006814305be00141d780d1004228e41878b43145500c616f8005075e003406881f503d200841878039157e2d0c55a4023801a00540a180050ae2008c01981f503d200c2019c005146e07b401c8a14804715c41d480150e9a1d2c36a800d028600141d780d10022015418781f5145a2d0c51d40158752013c0068023008a005400283af0ae2034436a8033074e011c02c829500822d745868b4315ce2d4a020c00d01a200140fa8041162228745a180f11605016600680d1008e00141d7805503ea01040688b47144a2d0c0788b1a8083000c00081e106e605540d780410876087202ac005075e2e145a18b6715ce2cf2023c005008e2b9c02a8a6903e62cf202ac005052a29640f98b0c808f00141d78055052a011c5a18b5d03e629ea023c04700090156002805516862d9c0f98a8080ab015400240338752008c022801f0ae24e3c00080350066023202acaa303e62e12023cb5303e629c2022c01f047202aa011c015075215c49c7874b0daa00441d28021007200140f981ed008e0034000802300be011411f9148808f00e451f8297147900f6001803c8023000c0028571075200440f981d700b200f61b981552751008e00281f503da008a00ac5710029008e50a8297141d00860108023052e00c601c8abc804700e45584021801a000400283a903d20794010914900aa08fc0228a4f052e2a62008c011052e0a5456b401196b60a4457c400d875219942b8804f0e9a1b54006801723b24e0c03b400d8006001400f83a9009e15c4332874d0876000400c81e1002200ec0c884b10a22003487782ef05be01aa006c0030ae210ec008801900760ea402786650e9a00040c884b10a224e3c01a800503c21cac006928916b2030408a808c801b000c00c801100760ea402785710cca1d3400081910966001402d846f0daa10ec011845103c20032008c0050752013c02d85710cca1d3423786d50876) (ReplayFast.packedGroup 0 0x7c000800f003500060078013005600740048011207a1dd480780170bee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32970 : (runProg 6 (evenMask 217) (s32970,get4 s32970 0) p32970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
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
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h24 h38 h47 h52 h70 h72 h82 h85 h88 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z807,(R Z4712 u124 124),Z807,Z807⟩,⟨Z1799,Z6130,Z1799,Z1799⟩,⟨(R (R Z2778 u22 22) u38 38),Z7142,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z179 72),Z3862,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u21 Z1164 21),Z5123,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1971 37),Z6525,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),Z7364,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z508,Z4230,Z508,Z508⟩,⟨(R u27 Z1399 27),Z5417,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),Z6742,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3192,Z7774,Z3192,Z3192⟩⟩,⟨⟨Z682,Z4476,Z682,Z682⟩,⟨(R u27 Z1554 27),Z5784,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),(R Z6924 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z898 18),(R Z4955 u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1848,Z6194,Z1848,Z1848⟩,⟨Z2810,Z7185,Z2810,Z2810⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4052,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z5182,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u72 Z2052 72),Z6564,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2956 57),Z7447,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨(R u21 Z1455 21),(R Z5443 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2307 101),Z6784,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3233 u64 64),(R (R Z7846 u47 47) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z707,Z4532,Z707,Z707⟩,⟨(R u91 Z1592 91),Z5994,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,(R (R (R Z6987 u47 47) u70 70) u111 111),Z2584,Z2584⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z977 91),Z5072,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6257,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2856,(R (R Z7252 u47 47) u111 111),Z2856,Z2856⟩⟩,⟨⟨Z406,(R Z4112 u124 124),Z406,Z406⟩,⟨Z1356,(R Z5313 u22 22),Z1356,Z1356⟩,⟨Z2137,(R (R Z6609 u47 47) u111 111),Z2137,Z2137⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7480 u47 47) u111 111),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4348 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1512,(R (R Z5496 u22 22) u124 124),Z1512,Z1512⟩,⟨(R Z2355 u38 38),Z6853,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z748 u47 47),Z4604,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1659,Z6024,Z1659,Z1659⟩,⟨(R u116 Z2677 116),(R Z7014 u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R Z5092 u22 22),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1899 101),Z6318,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u116 Z2897 116),Z7301,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z482,Z4166,Z482,Z482⟩,⟨(R u91 Z1380 91),Z5352,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2160,(R (R Z6682 u47 47) u111 111),Z2160,Z2160⟩,⟨(R u121 Z3144 121),(R (R Z7736 u47 47) u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z665,Z4404,Z665,Z665⟩,⟨Z1536,Z5598,Z1536,Z1536⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z6895 u70 70),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3341⟩,⟨⟨Z777,(R Z4664 u124 124),Z777,Z777⟩,⟨Z1755,(R Z6077 u70 70),Z1755,Z1755⟩,⟨(R u37 Z2706 37),Z7065,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u72 Z812 72),(R Z4728 u124 124),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1815,Z6137,Z1815,Z1815⟩,⟨Z2786,(R (R Z7158 u47 47) u111 111),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z186 72),Z3868,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5138,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1988 101),Z6537,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2944 121),(R (R Z7372 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,(R Z4244 u124 124),Z512,Z512⟩,⟨(R u27 Z1403 27),(R Z5421 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6753,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R u128 Z3196 128),(R (R Z7788 u47 47) u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z686,Z4490,Z686,Z686⟩,⟨(R u27 Z1564 27),(R Z5954 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u18 Z2548 18),(R Z6930 u70 70),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R Z4976 u124 124),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6202,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2816,Z7193,Z2816,Z2816⟩⟩,⟨⟨(R u72 Z336 72),Z4068,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u72 Z2057 72),Z6578,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 Z2980 121),Z7453,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z576,Z4308,Z576,Z576⟩,⟨(R Z1494 u85 85),(R Z5452 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),Z6791,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z718 u70 70),Z4548,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨(R Z2616 u52 52),(R Z6995 u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,Z5076,Z985,Z985⟩,⟨(R u37 Z1885 37),Z6264,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2862,Z7262,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),(R Z5317 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2143 u44 44),Z6618,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z3110 57),(R (R Z7692 u47 47) u111 111),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4360 u22 22) u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1521 u22 22),(R (R Z5506 u22 22) u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2371,Z6860,Z2371,Z2371⟩,(R u128 Z3314 128)⟩,⟨⟨Z752,Z4620,Z752,Z752⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6038 u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2685 116),(R (R (R Z7028 u47 47) u70 70) u111 111),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z5098 u22 22),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1904 101),Z6328,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2917 57),Z7343,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z486,Z4176,Z486,Z486⟩,⟨(R u91 Z1384 91),Z5361,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6713 u70 70),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨Z3167,(R (R Z7743 u47 47) u111 111),Z3167,Z3167⟩⟩,⟨⟨Z670,Z4424,Z670,Z670⟩,⟨Z1540,Z5653,Z1540,Z1540⟩,⟨(R u108 Z2474 108),(R Z6901 u70 70),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3353⟩,⟨⟨Z783,Z4676,Z783,Z783⟩,⟨Z1761,(R (R (R Z6081 u47 47) u70 70) u111 111),Z1761,Z1761⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7077 u47 47) u111 111),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z818 72),Z4924,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1822,(R (R Z6150 u47 47) u111 111),Z1822,Z1822⟩,⟨Z2797,(R (R Z7165 u47 47) u111 111),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3876,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1206 24),Z5153,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2011,Z6545,Z2011,Z2011⟩,⟨(R u57 Z2948 57),(R (R Z7390 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4264,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1423 91),(R (R Z5428 u22 22) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R Z6759 u47 47) u111 111),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨(R u128 Z3200 128),Z7805,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z690,(R Z4504 u124 124),Z690,Z690⟩,⟨(R u27 Z1571 27),Z5962,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u18 Z2561 18),(R Z6938 u70 70),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z945 27),Z5002,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1856 116),(R (R Z6214 u47 47) u111 111),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2829,Z7199,Z2829,Z2829⟩⟩,⟨⟨(R u72 Z388 72),Z4084,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5201,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z6584 u47 47) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7459,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4320 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1499 u85 85),(R Z5462 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2332,(R (R Z6834 u47 47) u111 111),Z2332,Z2332⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z722 u70 70),Z4568,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u24 Z1623 24),Z6006,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 Z2623 116),(R Z7001 u70 70),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u18 Z1001 18) 24),Z5084,(R u24 (R u18 Z1001 18) 24),(R u24 (R u18 Z1001 18) 24)⟩,⟨(R u101 Z1891 101),(R (R Z6276 u47 47) u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7270,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨(R u27 Z1368 27),(R Z5326 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2148,(R (R Z6654 u47 47) u111 111),Z2148,Z2148⟩,⟨(R u57 Z3118 57),(R (R Z7707 u47 47) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z628,Z4376,Z628,Z628⟩,⟨Z1527,Z5512,Z1527,Z1527⟩,⟨Z2378,Z6872,Z2378,Z2378⟩,Z3319⟩,⟨⟨Z761,Z4636,Z761,Z761⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6058 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7048 u47 47) u111 111),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3579⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3839,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5102,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1936 101),Z6494,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2929 57),Z7350,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z497,(R Z4196 u22 22),Z497,Z497⟩,⟨(R u91 Z1389 91),Z5372,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),(R Z6725 u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3179 u64 64),Z7756,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z674,Z4444,Z674,Z674⟩,⟨Z1545,Z5712,Z1545,Z1545⟩,⟨(R u128 (R u108 Z2478 108) 128),(R Z6909 u70 70),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3375⟩,⟨⟨Z790,Z4686,Z790,Z790⟩,⟨Z1771,(R Z6089 u70 70),Z1771,Z1771⟩,⟨(R u101 Z2734 101),Z7129,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z823 72),(R Z4937 u22 22),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6164,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2803,Z7178,Z2803,Z2803⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5174,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6551 u47 47) u111 111),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2952 57),Z7441,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4280,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1446 u124 124),(R Z5433 u22 22),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z2284 37),Z6771,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3204,Z7815,Z3204,Z3204⟩⟩,⟨⟨Z700,Z4520,Z700,Z700⟩,⟨(R u91 Z1585 91),Z5986,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,(R Z6944 u70 70),Z2573,Z2573⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),(R Z5039 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 Z1860 116),Z6233,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2850,Z7245,Z2850,Z2850⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4098,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨Z1330,Z5270,Z1330,Z1330⟩,⟨Z2117,Z6605,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7466,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4336 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1504,(R Z5475 u22 22),Z1504,Z1504⟩,⟨Z2348,(R (R Z6843 u47 47) u111 111),Z2348,Z2348⟩,(R u128 Z3300 128)⟩,⟨⟨Z738,Z4584,Z738,Z738⟩,⟨(R u128 Z1645 128),(R (R Z6010 u47 47) u111 111),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2639,(R Z7007 u70 70),Z2639,Z2639⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z5088 u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1895 101),Z6310,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7284 u47 47) u111 111),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z472,Z4152,Z472,Z472⟩,⟨(R u27 Z1374 27),Z5340,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2156 108),Z6667,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3137 121),(R (R Z7724 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4388,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1531,Z5553,Z1531,Z1531⟩,⟨Z2435,(R Z6884 u70 70),Z2435,Z2435⟩,Z3327⟩,⟨⟨(R Z773 u111 111),Z4650,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1733 u38 38),(R Z6065 u70 70),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7058,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3858,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1156 24),Z5111,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u37 Z1959 37),Z6510,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),Z7356,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z501,Z4216,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5399,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),Z6732,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3184 u64 64),Z7766,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z678,(R Z4460 u124 124),Z678,Z678⟩,⟨Z1549,Z5759,Z1549,Z1549⟩,⟨Z2488,(R Z6917 u70 70),Z2488,Z2488⟩,Z3382⟩,⟨⟨(R Z799 u8 8),Z4696,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1786,Z6106,Z1786,Z1786⟩,⟨Z2764,Z7135,Z2764,Z2764⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z808 72),Z4716,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1812,Z6133,Z1812,Z1812⟩,⟨(R (R Z2779 u22 22) u38 38),Z7146,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z180 72),Z3863,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1193,Z5134,Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z6526,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R (R Z7365 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z509,Z4232,Z509,Z509⟩,⟨(R u27 Z1400 27),(R Z5418 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2262 108),(R (R Z6743 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3193,(R (R Z7782 u47 47) u111 111),Z3193,Z3193⟩⟩,⟨⟨Z683,Z4480,Z683,Z683⟩,⟨(R u27 Z1558 27),(R Z5829 u124 124),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R Z6926 u70 70),Z2537,Z2537⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z899 18),(R Z4956 u22 22),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u108 Z1849 108),Z6196,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2811,Z7186,Z2811,Z2811⟩⟩,⟨⟨(R u72 Z332 72),Z4056,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1254,(R Z5187 u124 124),Z1254,Z1254⟩,⟨(R u72 Z2053 72),Z6570,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2977 121),(R (R Z7448 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,Z4300,Z565,Z565⟩,⟨Z1470,(R Z5445 u22 22),Z1470,Z1470⟩,⟨(R u101 Z2310 101),Z6785,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z709,Z4536,Z709,Z709⟩,⟨(R u91 Z1596 91),Z5995,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u82 82),(R Z6990 u70 70),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R u91 Z979 91),(R Z5073 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1878 37),Z6258,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2857,Z7254,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1357 u82 82),(R Z5314 u22 22),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2138 u44 44),(R (R Z6610 u47 47) u111 111),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7481 u47 47) u111 111),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4352 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1513,(R Z5497 u22 22),Z1513,Z1513⟩,⟨Z2362,Z6854,Z2362,Z2362⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z749 u47 47),Z4608,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6030 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2679 116),(R (R (R Z7022 u47 47) u70 70) u111 111),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R Z5093 u22 22),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1901 101),Z6320,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u128 Z2899 128),(R (R Z7302 u47 47) u111 111),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z483,Z4168,Z483,Z483⟩,⟨(R u91 Z1381 91),Z5353,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2161,(R (R Z6683 u47 47) u111 111),Z2161,Z2161⟩,⟨Z3155,Z7738,Z3155,Z3155⟩⟩,⟨⟨Z666,Z4408,Z666,Z666⟩,⟨Z1537,Z5602,Z1537,Z1537⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R Z6896 u47 47) u70 70) u111 111),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3343⟩,⟨⟨Z778,Z4668,Z778,Z778⟩,⟨Z1758,(R Z6078 u70 70),Z1758,Z1758⟩,⟨(R u37 Z2708 37),Z7066,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3661,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u72 Z814 72),Z4732,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1817,Z6138,Z1817,Z1817⟩,⟨Z2790,Z7160,Z2790,Z2790⟩⟩,⟨⟨Z191,Z3873,Z191,Z191⟩,⟨(R (R Z1197 u85 85) u88 88),Z5144,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z6538,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),(R (R Z7383 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4248,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R Z5422 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2271 108),Z6754,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u128 Z3197 128),(R (R Z7789 u47 47) u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z687,Z4492,Z687,Z687⟩,⟨(R u27 Z1565 27),(R Z5956 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u18 Z2551 18),(R Z6935 u70 70),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u18 Z909 18) u22 22),Z4984,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R u108 Z1853 108),Z6204,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2824,Z7194,Z2824,Z2824⟩⟩,⟨⟨Z352,Z4072,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5191 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2058,Z6580,Z2058,Z2058⟩,⟨(R u121 Z2981 121),Z7455,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z587 u44 44),Z4312,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1495 u85 85),(R Z5453 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2325 u111 111),Z6829,(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z719 u70 70),Z4556,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u24 Z1608 24),Z5999,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2618 u52 52),(R (R (R Z6996 u47 47) u70 70) u111 111),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z5077,Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6269,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u24 Z2863 24),Z7263,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1364 27),(R Z5321 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2144 108),Z6621,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3111 57),Z7699,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z612,(R Z4364 u22 22),Z612,Z612⟩,⟨(R Z1524 u22 22),(R (R Z5507 u22 22) u124 124),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2374,Z6861,Z2374,Z2374⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z753,Z4624,Z753,Z753⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6040 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2686 116),(R (R (R Z7029 u47 47) u70 70) u111 111),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R Z5099 u22 22) u124 124),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨(R u101 Z1932 101),(R (R Z6329 u47 47) u111 111),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2923 57),Z7344,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z488,(R Z4180 u124 124),Z488,Z488⟩,⟨(R u91 Z1385 91),Z5362,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2194 u44 44),(R Z6716 u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3175,Z7745,Z3175,Z3175⟩⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨Z1542,Z5668,Z1542,Z1542⟩,⟨(R u128 Z2475 128),(R Z6902 u70 70),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3359⟩,⟨⟨Z784,Z4680,Z784,Z784⟩,⟨Z1762,(R (R (R Z6082 u47 47) u70 70) u111 111),Z1762,Z1762⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7079,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z820 72),Z4927,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1825,(R (R Z6151 u47 47) u111 111),Z1825,Z1825⟩,⟨Z2800,Z7170,Z2800,Z2800⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3879,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1208 24),Z5155,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2016,Z6546,Z2016,Z2016⟩,⟨(R u57 Z2949 57),Z7434,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4268,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R Z5429 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6764,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨Z3201,Z7806,Z3201,Z3201⟩⟩,⟨⟨Z691,Z4508,Z691,Z691⟩,⟨(R u27 Z1572 27),Z5965,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2562 u52 52),(R Z6940 u70 70),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3449⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3746,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u27 Z954 27),Z5005,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1857,Z6222,Z1857,Z1857⟩,⟨Z2830,Z7200,Z2830,Z2830⟩⟩,⟨⟨(R u72 Z397 72),Z4088,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1307,(R Z5212 u22 22),Z1307,Z1307⟩,⟨(R u121 Z2100 121),Z6592,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7462,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4324 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,(R Z5469 u22 22),Z1500,Z1500⟩,⟨Z2341,Z6837,Z2341,Z2341⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z723 u70 70),Z4572,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1629 u64 64),Z6007,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2626 116),(R Z7003 u70 70),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1025 116),(R Z5085 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1892 101),Z6285,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2886 116),(R (R Z7278 u47 47) u111 111),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z462,Z4144,Z462,Z462⟩,⟨(R u27 Z1369 27),Z5327,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2152,(R (R Z6656 u47 47) u111 111),Z2152,Z2152⟩,⟨(R u57 Z3123 57),(R (R Z7718 u47 47) u111 111),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4380,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1528,Z5514,Z1528,Z1528⟩,⟨Z2379,(R (R Z6875 u47 47) u111 111),Z2379,Z2379⟩,Z3321⟩,⟨⟨Z764,(R Z4640 u124 124),Z764,Z764⟩,⟨Z1712,(R Z6061 u70 70),Z1712,Z1712⟩,⟨(R (R u116 Z2695 116) u124 124),Z7050,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3840,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5104,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1937 101),Z6496,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2930 121),Z7351,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z498,Z4204,Z498,Z498⟩,⟨(R u91 Z1390 91),Z5375,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2222 u111 111),(R (R (R Z6726 u47 47) u70 70) u111 111),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R Z3180 u64 64),Z7757,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z675,Z4448,Z675,Z675⟩,⟨Z1546,Z5713,Z1546,Z1546⟩,⟨(R u108 Z2479 108),(R Z6911 u70 70),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3376⟩,⟨⟨Z793,Z4688,Z793,Z793⟩,⟨Z1773,(R Z6093 u70 70),Z1773,Z1773⟩,⟨(R u101 Z2738 101),Z7131,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z826,Z4945,Z826,Z826⟩,⟨(R (R Z1844 u44 44) u52 52),Z6170,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2804,Z7180,Z2804,Z2804⟩⟩,⟨⟨Z317,Z3883,Z317,Z317⟩,⟨(R u24 (R Z1223 u22 22) 24),Z5179,(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6552 u47 47) u111 111),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),Z7442,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z5439 u22 22),Z1447,Z1447⟩,⟨(R u37 Z2285 37),Z6773,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3209,(R (R Z7834 u47 47) u111 111),Z3209,Z3209⟩⟩,⟨⟨Z701,Z4524,Z701,Z701⟩,⟨(R u91 Z1586 91),Z5990,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2578 116),(R Z6982 u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3760,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u91 Z970 91),(R Z5051 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6249,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2853,Z7248,Z2853,Z2853⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z4100,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨Z1352,Z5273,Z1352,Z1352⟩,⟨Z2122,Z6606,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7474 u47 47) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z602,(R Z4340 u22 22),Z602,Z602⟩,⟨Z1506,(R Z5479 u22 22),Z1506,Z1506⟩,⟨(R Z2351 u38 38),Z6845,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 Z3304 128)⟩,⟨⟨Z745,Z4588,Z745,Z745⟩,⟨(R u128 Z1648 128),(R (R Z6011 u47 47) u111 111),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2646,(R Z7010 u70 70),Z2646,Z2646⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z5089 u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1896 101),Z6311,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2891 116),(R (R Z7285 u47 47) u111 111),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z475,Z4156,Z475,Z475⟩,⟨(R u27 Z1377 27),Z5341,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),(R (R Z6678 u47 47) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3138 121),(R (R Z7725 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z647,Z4392,Z647,Z647⟩,⟨Z1532,Z5568,Z1532,Z1532⟩,⟨Z2450,(R Z6891 u70 70),Z2450,Z2450⟩,Z3337⟩,⟨⟨(R Z774 u111 111),Z4652,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1734 u38 38),(R Z6066 u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7059,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,Z3602⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3859,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1157 24),(R Z5112 u124 124),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z1961 37),Z6512,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),(R (R Z7357 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z504,Z4220,Z504,Z504⟩,⟨(R u27 Z1395 27),(R Z5400 u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2254 108),Z6738,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u128 Z3186 128),Z7770,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z679,Z4464,Z679,Z679⟩,⟨Z1550,Z5770,Z1550,Z1550⟩,⟨(R u57 Z2490 57),(R Z6921 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨(R Z801 u8 8),(R Z4700 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1787,Z6108,Z1787,Z1787⟩,⟨(R Z2774 u38 38),Z7137,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z809,Z4720,Z809,Z809⟩,⟨Z1813,Z6134,Z1813,Z1813⟩,⟨Z2781,(R (R Z7147 u47 47) u111 111),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z184 72),Z3864,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1194,Z5136,Z1194,Z1194⟩,⟨(R u101 Z1985 101),Z6534,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2942 121),Z7368,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z510,Z4236,Z510,Z510⟩,⟨(R u27 Z1401 27),(R Z5419 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2264 108),Z6745,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3194,Z7784,Z3194,Z3194⟩⟩,⟨⟨Z684,Z4484,Z684,Z684⟩,⟨(R u27 Z1559 27),(R Z5847 u124 124),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R (R (R Z6927 u47 47) u70 70) u111 111),Z2541,Z2541⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R Z4962 u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u116 Z1850 116),Z6198,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2813,Z7191,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z334 72),(R Z4064 u22 22),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5188,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u72 Z2055 72),Z6572,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2978 121),Z7450,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z567,(R Z4304 u124 124),Z567,Z567⟩,⟨Z1476,(R Z5448 u22 22),Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z6787,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z710,Z4540,Z710,Z710⟩,⟨(R u91 Z1597 91),Z5996,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z6992 u70 70),Z2594,Z2594⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3786,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z5074,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z6261,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2858,Z7259,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z411 1),Z4120,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1358 u82 82),(R Z5315 u22 22),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2140 u44 44),(R (R Z6611 u47 47) u111 111),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3105,Z7688,Z3105,Z3105⟩⟩,⟨⟨(R u108 Z609 108),(R Z4355 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1516,(R (R Z5500 u22 22) u124 124),Z1516,Z1516⟩,⟨Z2367,Z6857,Z2367,Z2367⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z750 u47 47),(R Z4612 u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6034 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2680 116),(R Z7024 u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R Z5095 u22 22),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1902 101),Z6325,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7304,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z484,Z4172,Z484,Z484⟩,⟨(R u91 Z1382 91),Z5356,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2168,(R (R Z6684 u47 47) u111 111),Z2168,Z2168⟩,⟨Z3158,Z7739,Z3158,Z3158⟩⟩,⟨⟨Z668,(R Z4412 u124 124),Z668,Z668⟩,⟨Z1538,Z5613,Z1538,Z1538⟩,⟨(R u108 Z2472 108),(R Z6898 u70 70),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3351⟩,⟨⟨Z780,Z4672,Z780,Z780⟩,⟨Z1759,(R Z6079 u70 70),Z1759,Z1759⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7072,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4905,Z815,Z815⟩,⟨Z1818,Z6139,Z1818,Z1818⟩,⟨Z2792,Z7161,Z2792,Z2792⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5148,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z6539,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2946,Z7385,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z522 27),(R Z4256 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R Z5424 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6756,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R u128 Z3198 128),Z7794,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z688,Z4496,Z688,Z688⟩,⟨(R u27 Z1566 27),Z5957,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u18 Z2559 18),(R Z6936 u70 70),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3437⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3742,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z936,Z4987,Z936,Z936⟩,⟨(R u116 Z1854 116),Z6209,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2825,Z7196,Z2825,Z2825⟩⟩,⟨⟨(R u72 Z384 72),Z4076,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5192,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2064,(R (R Z6582 u47 47) u111 111),Z2064,Z2064⟩,⟨(R u121 Z2982 121),(R (R Z7456 u47 47) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4314 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1496,(R Z5454 u22 22),Z1496,Z1496⟩,⟨Z2329,Z6830,Z2329,Z2329⟩,(R Z3263 u111 111)⟩,⟨⟨Z720,Z4560,Z720,Z720⟩,⟨(R u24 Z1617 24),Z6000,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2619 u52 52),(R Z6998 u70 70),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z995 24),Z5078,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1889 101),Z6270,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u24 Z2869 24),Z7266,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4132 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1365 27),(R Z5323 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2145 108),Z6622,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3112 57),(R (R Z7700 u47 47) u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,(R Z4368 u22 22),Z618,Z618⟩,⟨(R Z1525 u22 22),(R Z5508 u22 22),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2376,(R (R Z6869 u47 47) u111 111),Z2376,Z2376⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z755,Z4628,Z755,Z755⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6043 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2689 116),(R Z7034 u70 70),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3577⟩⟩,⟨⟨⟨Z161,Z3835,Z161,Z161⟩,⟨Z1148,(R Z5100 u22 22),Z1148,Z1148⟩,⟨(R u101 Z1933 101),(R (R Z6330 u47 47) u111 111),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2924 57),Z7347,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z489,Z4184,Z489,Z489⟩,⟨(R u91 Z1387 91),Z5363,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2195 u44 44) u47 47),(R Z6721 u70 70),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨Z3176,Z7746,Z3176,Z3176⟩⟩,⟨⟨Z672,Z4432,Z672,Z672⟩,⟨Z1543,Z5710,Z1543,Z1543⟩,⟨Z2476,(R Z6906 u70 70),Z2476,Z2476⟩,Z3372⟩,⟨⟨Z787,(R Z4682 u124 124),Z787,Z787⟩,⟨Z1763,(R (R (R Z6083 u47 47) u70 70) u111 111),Z1763,Z1763⟩,⟨(R u101 Z2729 101),(R (R Z7123 u47 47) u111 111),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z821 72),Z4933,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1831,(R (R Z6152 u47 47) u111 111),Z1831,Z1831⟩,⟨Z2801,Z7173,Z2801,Z2801⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3880,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1210 24),Z5159,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2028,(R (R Z6549 u47 47) u111 111),Z2028,Z2028⟩,⟨(R u57 Z2950 57),Z7438,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4272,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R Z5431 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,Z6768,Z2276,Z2276⟩,⟨Z3202,(R (R Z7809 u47 47) u111 111),Z3202,Z3202⟩⟩,⟨⟨Z694,Z4512,Z694,Z694⟩,⟨(R u91 Z1580 91),Z5966,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2568 116),(R (R (R Z6941 u47 47) u70 70) u111 111),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z956 27),Z5014,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6225,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2839,Z7242,Z2839,Z2839⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z4092,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u18 Z1321 18),Z5240,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R u121 Z2106 121),Z6594,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7463 u47 47) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4328 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1501,(R Z5471 u22 22),Z1501,Z1501⟩,⟨Z2342,Z6840,Z2342,Z2342⟩,(R u128 Z3298 128)⟩,⟨⟨Z724,Z4576,Z724,Z724⟩,⟨(R u128 Z1636 128),Z6008,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2627 116),(R (R (R Z7004 u47 47) u70 70) u111 111),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1035 116),Z5086,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1893 101),Z6305,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u128 Z2887 128),Z7280,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,⟨(R u27 Z1371 27),Z5330,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2154 108),Z6665,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3132 121),Z7720,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4382,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1529,Z5532,Z1529,Z1529⟩,⟨Z2380,(R (R Z6876 u47 47) u111 111),Z2380,Z2380⟩,Z3322⟩,⟨⟨Z771,Z4644,Z771,Z771⟩,⟨Z1726,(R Z6062 u70 70),Z1726,Z1726⟩,⟨(R u116 Z2696 116),Z7051,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3591⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3841,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 Z1154 24),Z5106,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1939 101),Z6498,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),Z7353,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z499,Z4208,Z499,Z499⟩,⟨(R u91 Z1391 91),Z5378,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2250 108),(R Z6728 u70 70),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3181 u64 64),(R (R Z7760 u47 47) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z676,Z4452,Z676,Z676⟩,⟨Z1547,(R Z5714 u124 124),Z1547,Z1547⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R (R Z6912 u47 47) u70 70) u111 111),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3378⟩,⟨⟨Z796,Z4690,Z796,Z796⟩,⟨Z1775,(R Z6094 u70 70),Z1775,Z1775⟩,⟨(R u101 Z2740 101),(R (R Z7132 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z872 65),(R Z4952 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u108 Z1846 108),Z6189,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2805,Z7182,Z2805,Z2805⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3884,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R Z5180 u124 124),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6558,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),Z7444,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4290,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1450,(R (R Z5440 u22 22) u124 124),Z1450,Z1450⟩,⟨(R u37 Z2296 37),Z6776,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3211,(R (R Z7835 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z703,Z4528,Z703,Z703⟩,⟨(R u91 Z1590 91),Z5992,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2579 116),(R Z6983 u70 70),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z5057,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1862 108),Z6250,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2854,Z7249,Z2854,Z2854⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4104,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1354 u82 82),Z5294,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2124,Z6607,Z2124,Z2124⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7476,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4344 u22 22),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1507,(R Z5490 u22 22),Z1507,Z1507⟩,⟨(R Z2353 u38 38),Z6846,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z746 u47 47),Z4596,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u128 Z1651 128),(R (R Z6012 u47 47) u111 111),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2674 116),(R (R (R Z7011 u47 47) u70 70) u111 111),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5090 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),Z6312,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u128 Z2893 128),Z7296,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,⟨(R u91 Z1378 91),(R Z5349 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),(R (R Z6680 u47 47) u111 111),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3142 121),Z7733,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z648,Z4396,Z648,Z648⟩,⟨Z1534,(R Z5569 u124 124),Z1534,Z1534⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z6892 u70 70),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3339⟩,⟨⟨(R Z775 u111 111),Z4656,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1735 u38 38),(R Z6070 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,Z7060,Z2700,Z2700⟩,Z3603⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3860,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1158 24),Z5113,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1962 37),(R (R Z6514 u47 47) u111 111),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),Z7360,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z506,Z4224,Z506,Z506⟩,⟨(R u27 Z1397 27),(R Z5415 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2256 108),Z6739,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u128 Z3187 128),(R (R Z7771 u47 47) u111 111),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨Z1552,Z5772,Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R Z6922 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3385⟩,⟨⟨(R u72 Z805 72),Z4704,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1788,Z6110,Z1788,Z1788⟩,⟨(R (R Z2776 u22 22) u38 38),Z7139,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3658,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u72 Z811 72),(R Z4724 u124 124),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1814,Z6136,Z1814,Z1814⟩,⟨Z2784,Z7149,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z185 72),Z3866,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5137,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),Z6536,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2943 121),Z7371,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z511,Z4240,Z511,Z511⟩,⟨(R u27 Z1402 27),(R Z5420 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),Z6748,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u128 Z3195 128),Z7785,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z685,Z4488,Z685,Z685⟩,⟨(R u27 Z1560 27),Z5919,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2547,(R Z6929 u70 70),Z2547,Z2547⟩,Z3432⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z4966,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨Z1851,Z6201,Z1851,Z1851⟩,⟨Z2815,Z7192,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z335 72),Z4066,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5189,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u72 Z2056 72),Z6577,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z570,Z4307,Z570,Z570⟩,⟨Z1483,(R (R Z5451 u22 22) u124 124),Z1483,Z1483⟩,⟨(R u101 Z2320 101),(R (R Z6788 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3239 128)⟩,⟨⟨Z713,(R Z4544 u124 124),Z713,Z713⟩,⟨(R u91 Z1598 91),Z5997,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2615 u52 52),(R Z6993 u70 70),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3787,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),Z5075,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z6262,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2859,(R (R Z7260 u47 47) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z4122,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1362 27),(R Z5316 u22 22),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2141 u44 44),(R (R Z6612 u47 47) u111 111),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3106 57),Z7691,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4356 u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1519,(R (R Z5503 u22 22) u124 124),Z1519,Z1519⟩,⟨Z2368,(R (R Z6858 u47 47) u111 111),Z2368,Z2368⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z751,Z4616,Z751,Z751⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6036 u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2683 116),(R Z7025 u70 70),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5096 u22 22),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1903 101),Z6327,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2915 57),Z7305,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z485,Z4175,Z485,Z485⟩,⟨(R u91 Z1383 91),(R Z5360 u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,Z6702,Z2170,Z2170⟩,⟨Z3166,Z7742,Z3166,Z3166⟩⟩,⟨⟨Z669,Z4416,Z669,Z669⟩,⟨Z1539,Z5634,Z1539,Z1539⟩,⟨(R u128 (R u108 Z2473 108) 128),(R Z6899 u70 70),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3352⟩,⟨⟨Z781,Z4674,Z781,Z781⟩,⟨Z1760,(R Z6080 u70 70),Z1760,Z1760⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7076,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u72 Z817 72),Z4921,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1819,(R (R Z6149 u47 47) u111 111),Z1819,Z1819⟩,⟨Z2794,(R (R Z7164 u47 47) u111 111),Z2794,Z2794⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1199 u88 88),Z5150,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2000 101),Z6540,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2947 57),(R (R Z7389 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4260,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1422 91),(R Z5427 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6758,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u128 Z3199 128),(R (R Z7803 u47 47) u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z689,Z4500,Z689,Z689⟩,⟨(R u27 Z1570 27),Z5958,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u18 Z2560 18),(R Z6937 u70 70),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),(R Z4988 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1855 108),Z6210,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2827,(R (R Z7197 u47 47) u111 111),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z386 72),Z4080,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5198,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),(R (R Z6583 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2998 u124 124),Z7458,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4316 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1498 u85 85),(R Z5460 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2330,Z6833,Z2330,Z2330⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z721 u70 70),Z4564,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u24 Z1620 24),Z6005,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2621 116),(R Z6999 u70 70),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u18 Z1000 18) 24),Z5081,(R u24 (R u18 Z1000 18) 24),(R u24 (R u18 Z1000 18) 24)⟩,⟨(R u101 Z1890 101),(R (R Z6273 u47 47) u111 111),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u24 Z2875 24),(R (R Z7267 u47 47) u111 111),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1367 27),(R Z5325 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2147 108),Z6624,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3117 57),Z7702,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z621,Z4372,Z621,Z621⟩,⟨(R Z1526 u22 22),Z5510,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2377,Z6871,Z2377,Z2377⟩,Z3317⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6044 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2692 116),Z7045,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3578⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3837,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5101 u22 22),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1934 101),(R (R Z6332 u47 47) u111 111),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2926 57),(R (R Z7348 u47 47) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z496,Z4188,Z496,Z496⟩,⟨(R u91 Z1388 91),(R Z5370 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2198 108),(R Z6722 u70 70),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3178,(R (R Z7754 u47 47) u111 111),Z3178,Z3178⟩⟩,⟨⟨Z673,Z4436,Z673,Z673⟩,⟨Z1544,Z5711,Z1544,Z1544⟩,⟨(R u128 Z2477 128),(R Z6907 u70 70),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3373⟩,⟨⟨Z789,(R Z4684 u124 124),Z789,Z789⟩,⟨Z1765,(R (R (R Z6084 u47 47) u70 70) u111 111),Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z7128,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,(R Z4934 u124 124),Z822,Z822⟩,⟨(R (R Z1842 u44 44) u52 52),Z6162,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2802,Z7177,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3881,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u24 Z1219 24),Z5171,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6550 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2951 57),(R (R Z7439 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),(R Z5432 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),Z6769,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3203,(R (R Z7810 u47 47) u111 111),Z3203,Z3203⟩⟩,⟨⟨Z698,Z4516,Z698,Z698⟩,⟨(R u91 Z1584 91),Z5968,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2570 116),(R Z6943 u70 70),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3460⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3749,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u91 Z964 91),Z5038,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1859 108),Z6226,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2841,(R (R Z7243 u47 47) u111 111),Z2841,Z2841⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z4096,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u18 Z1324 18),Z5258,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2112,Z6596,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7465,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4332 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1503,(R Z5474 u22 22),Z1503,Z1503⟩,⟨Z2345,Z6842,Z2345,Z2345⟩,(R u128 Z3299 128)⟩,⟨⟨Z726,(R Z4580 u124 124),Z726,Z726⟩,⟨(R u128 Z1642 128),(R (R Z6009 u47 47) u111 111),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2630 116),(R Z7006 u70 70),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3547⟩⟩,⟨⟨⟨Z113,Z3816,Z113,Z113⟩,⟨(R (R Z1036 u82 82) u88 88),Z5087,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1894 101),Z6309,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2888,Z7281,Z2888,Z2888⟩⟩,⟨⟨Z471,Z4150,Z471,Z471⟩,⟨(R u27 Z1372 27),Z5333,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2155 108),Z6666,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3136 121),Z7721,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4384,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1530,Z5547,Z1530,Z1530⟩,⟨Z2381,Z6881,Z2381,Z2381⟩,Z3326⟩,⟨⟨(R Z772 u111 111),Z4648,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1727,(R Z6063 u70 70),Z1727,Z1727⟩,⟨(R (R u116 Z2697 116) u124 124),Z7057,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3595⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3854,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1155 24),Z5109,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1958,Z6509,Z1958,Z1958⟩,⟨(R u121 Z2932 121),Z7354,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z500,Z4212,Z500,Z500⟩,⟨(R u91 Z1392 91),Z5380,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2251 108),(R Z6729 u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3182 u64 64),(R (R Z7761 u47 47) u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z677,Z4456,Z677,Z677⟩,⟨Z1548,Z5754,Z1548,Z1548⟩,⟨(R u128 Z2481 128),(R Z6915 u70 70),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3380⟩,⟨⟨(R Z798 u8 8),Z4692,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1784,(R Z6095 u70 70),Z1784,Z1784⟩,⟨Z2753,Z7134,Z2753,Z2753⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R Z4953 u22 22),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u116 Z1847 116),Z6190,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2806,(R (R Z7183 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3885,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5181,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u72 Z2050 72),Z6562,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 Z2955 57),Z7445,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4292,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1451,(R Z5441 u22 22),Z1451,Z1451⟩,⟨(R Z2299 u47 47),Z6783,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7840,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z704,Z4530,Z704,Z704⟩,⟨(R u91 Z1591 91),Z5993,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2581 116),(R Z6986 u70 70),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z973 91),Z5069,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1863 116),Z6254,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2855,Z7251,Z2855,Z2855⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z4108,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R Z1355 u82 82),(R Z5295 u124 124),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2135,Z6608,Z2135,Z2135⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7477,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z605,(R Z4346 u22 22),Z605,Z605⟩,⟨Z1510,(R Z5492 u22 22),Z1510,Z1510⟩,⟨(R Z2354 u38 38),(R (R Z6851 u47 47) u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z747 u47 47),Z4600,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1653 u88 88),Z6022,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2676 116),(R Z7013 u70 70),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R Z5091 u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1898 101),Z6317,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7297,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,⟨(R u91 Z1379 91),Z5350,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),(R (R Z6681 u47 47) u111 111),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3143 121),Z7735,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z650,Z4398,Z650,Z650⟩,⟨Z1535,Z5594,Z1535,Z1535⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6893 u70 70),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3340⟩,⟨⟨(R Z776 u111 111),Z4660,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1737 u38 38),(R Z6072 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7063 u47 47) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3861,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u21 Z1161 21),Z5114,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1970 37),(R (R Z6516 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),Z7362,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z507,Z4228,Z507,Z507⟩,⟨(R u27 Z1398 27),(R Z5416 u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2258 108),Z6740,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u128 Z3188 128),Z7773,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z681,Z4472,Z681,Z681⟩,⟨Z1553,(R Z5783 u124 124),Z1553,Z1553⟩,⟨(R u121 Z2523 121),(R Z6923 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3386⟩,⟨⟨Z806,Z4708,Z806,Z806⟩,⟨Z1791,Z6112,Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7140 u47 47) u111 111),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32970 ok32970)
