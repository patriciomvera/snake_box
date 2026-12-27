import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35605 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3293453) (lf 990888681219424304) (lf 155655)) (node (lf 1384489) (lf 954870334929666092) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 8412553052910864777244) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 1071977669606621276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 148439304617990) (lf 3227975) (lf 1044956066809086032) (lf 148439304617990)) (node (lf 516143) (lf 126457260564582) (lf 516143) (lf 516143)) (node (lf 6376005711) (lf 900815594528817196) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 8707709954294892953608) (lf 7449747505) (lf 7449747505))) (node (node (lf 32437673615379) (lf 83572548526104) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564823) (lf 1116978479159509020) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 9150621006130030886998) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 1071960072789655564) (lf 2039929) (lf 2039929))) (node (node (lf 18144022470681) (lf 783712106397941788) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899516968988) (lf 1144030863249358932) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838113) (lf 1062947928685772826) (lf 8657838113) (lf 8657838113)) (node (lf 141304358985951) (lf 8560289133987883630618) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597603) (lf 3178785) (lf 8781695110963702595632) (lf 1597603)) (node (lf 828759099802173576) (lf 1135014320159031342) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602263833815416992) (lf 9371909845535072895004) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 909419) (lf 1071986465699643500) (lf 909419) (lf 909419))) (node (node (lf 10403111059) (lf 3195229) (lf 8781650099156684619868) (lf 10403111059)) (node (lf 4362477615) (lf 1144030866671910996) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 9298113870836938735660) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 8560280116893024223240) (lf 958563) (lf 958563))) (node (node (lf 51129505521691) (lf 105562781081664) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 774711504548495400) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 846775145363636232) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 1044956066809085964) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 774706006654812190) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 1008916277895102488) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 846775148047990832) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 8117414157129253093408) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1122313) (lf 3309873) (lf 8560280145480326545468) (lf 1122313)) (node (lf 401453) (lf 109964250529850) (lf 401453) (lf 401453)) (node (lf 8486430125394151096454) (lf 900814494077648926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127590573) (lf 1152996279987568648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519223940) (lf 3309933) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 864788446912544936) (lf 1144037463741677664) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 1135017069743407162) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 84667764260876) (lf 1859763) (lf 1859763))) (node (node (lf 14832378013) (lf 138548129915004) (lf 14832378013) (lf 14832378013)) (node (lf 138001394393243) (lf 1135001673762045996) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 135800021008396) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672121417788) (lf 7305631313796454940698) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123708011454617) (lf 1134993976845107230) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 6420223628153316507676) (lf 4228341791) (lf 4228341791)) (node (lf 134156258181349) (lf 1153018270221000752) (lf 134156258181349) (lf 134156258181349)) (node (lf 8657838145) (lf 1071944679627030560) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 6198790635083801870468) (lf 3309885) (lf 1062958370958999622) (lf 6198790635083801870468)) (node (lf 4094009357) (lf 1008911878976176192) (lf 4094009357) (lf 4094009357)) (node (lf 1925325) (lf 7822257249148155150376) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 8560009900915381501960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825475609) (lf 3473785) (lf 3825475609) (lf 3825475609)) (node (lf 16443187381) (lf 1144052856904466556) (lf 16443187381) (lf 16443187381)) (node (lf 8120868889) (lf 1117015866312949856) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 1153009474127265804) (lf 16712114389) (lf 16712114389))) (node (node (lf 6375858207) (lf 954870333587488792) (lf 6375858207) (lf 6375858207)) (node (lf 68723570860077) (lf 109964048859200) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329693) (lf 127555362160652) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664395965) (lf 8117414153830718210074) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 160535408967724) (lf 1026927928699289640) (lf 160535408967724) (lf 160535408967724)) (node (lf 1581121) (lf 8412490002516081475612) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1062958375723958342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 9445804910420125663264) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1071953475720052784) (lf 1204357)) (node (lf 7046832169) (lf 1026927928967725100) (lf 7046832169) (lf 7046832169)) (node (lf 106115557105825) (lf 900825489059872796) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835899561) (lf 1044957167327445086) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96767761850504) (lf 3195211) (lf 1044957166320730192) (lf 96767761850504)) (node (lf 104465417232550) (lf 138551888470140) (lf 104465417232550) (lf 104465417232550)) (node (lf 7449731143) (lf 7822257251347178405932) (lf 7449731143) (lf 7449731143)) (node (lf 8657936465) (lf 8117459179931387346952) (lf 8657936465) (lf 8657936465))) (node (node (lf 10404368998033204142098) (lf 86871083409438) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023575) (lf 774706006990356510) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 9372063005305799114848) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 999907975236206604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 53328528793625) (lf 109964250284060) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 1117015862554853472) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490593) (lf 846775146974248992) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358756543) (lf 9445804907121590779930) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 73735) (lf 3227941) (lf 891816085681651772) (lf 73735)) (node (lf 8560118009301034123400) (lf 109964250480692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 21744091220) (lf 9371954881531346681884) (lf 21744091220) (lf 21744091220)) (node (lf 16846266603) (lf 1153057310265835630) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441555) (lf 3342685) (lf 9445777921807710224476) (lf 14295441555)) (node (lf 4362477609) (lf 1035945575126450262) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 9372062976718496792620) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8560289124092278980616) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 116557897359444) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 1116985076229275688) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 990890333439754248) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 1044957166320730124) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954585) (lf 878304192522305566) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084401006900703232156) (lf 9150539907251877609496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 827491) (lf 135801497845808) (lf 827491) (lf 827491)) (node (lf 8658083937) (lf 8781496943784004911136) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 145138219417609) (lf 3473717) (lf 8560289152679581302844) (lf 145138219417609)) (node (lf 499757) (lf 1008908580441292858) (lf 499757) (lf 499757)) (node (lf 15570903238) (lf 1008916278297755678) (lf 15570903238) (lf 15570903238)) (node (lf 1067481769849749676) (lf 693629114774667272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838725143) (lf 3457393) (lf 5838725143) (lf 5838725143)) (node (lf 864788446778294416) (lf 1117018065000661092) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1108007568553951382) (lf 9298194943326812946490) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 1062934181702746124) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 702645114081869848) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1008901983707070510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025097375) (lf 135801497583628) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224768189) (lf 8560009910810986151962) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8265006124671624773784) (lf 878296496611885096) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 8412471988117571960860) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118569510) (lf 999902477677985843) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358969569) (lf 8707854082677108604960) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 7379454317793767399558) (lf 3440961) (lf 8560280150977884684358) (lf 7379454317793767399558)) (node (lf 130304812916909) (lf 1116998270033264704) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 1026930677478359080) (lf 1925327) (lf 1925327)) (node (lf 1144045712696787118) (lf 6936768480020026228744) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88520954929289) (lf 3375485) (lf 88520954929289) (lf 88520954929289)) (node (lf 417831) (lf 1116976280136253464) (lf 417831) (lf 417831)) (node (lf 6241869907) (lf 1117019164847833190) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 990888681219162124) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326811) (lf 1026904287253135384) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311925) (lf 1135012668878323776) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338081) (lf 130849266098188) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513900345000124) (lf 9445579727140221845530) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912548903) (lf 1135014319756378152) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567457) (lf 9371720694350722990108) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500755045) (lf 127555362160720) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293443) (lf 8191201142220318539824) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 8707854091473201627184) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 1135001673426501676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197695665) (lf 1026930676673052700) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425576) (lf 1071978769118249054) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 96767761850504) (lf 3342667) (lf 1062977062656868432) (lf 96767761850504)) (node (lf 1071961176731410598) (lf 1008922877850550356) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 909391) (lf 9371810775139363586092) (lf 909391) (lf 909391)) (node (lf 8657903665) (lf 9445624753240890982408) (lf 8657903665) (lf 8657903665))) (node (node (lf 6862900449933387776138) (lf 94567664803884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639449) (lf 864777999537930270) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 9372081032898448162936) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284664) (lf 1153030364848504844) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293661) (lf 963877533110681628) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021037) (lf 1135032460087623780) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 135800424103968) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106302) (lf 8117360113933724549152) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3424553) (lf 9445624781828193304636) (lf 188423)) (node (lf 7181131821) (lf 1026927929504596020) (lf 7181131821) (lf 7181131821)) (node (lf 1630279) (lf 9150620974244193681436) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 846751500762972168) (lf 7315742821) (lf 7315742821))) (node (node (lf 12147957893) (lf 3277151) (lf 9445777922907221852254) (lf 12147957893)) (node (lf 97318524526737) (lf 1144031966183538774) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852499029) (lf 9297996778346138517550) (lf 7852499029) (lf 7852499029)) (node (lf 2056439) (lf 8707908112678497615880) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020239958042) (lf 123154967126112) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711622825) (lf 864785696119324716) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1062924286098300936) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 1062977062656868364) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521223381137) (lf 954849991749959710) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298010295745849426076) (lf 6420178592157042720796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 893029) (lf 1112516663121346608) (lf 893029) (lf 893029)) (node (lf 70926889590881) (lf 8191246169420499304480) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 8707908141265799938108) (lf 110511187370119)) (node (lf 7315365933) (lf 1035935129162006586) (lf 7315365933) (lf 7315365933)) (node (lf 15570903176) (lf 9298194927933650157598) (lf 15570903176) (lf 15570903176)) (node (lf 1957999) (lf 8707556831907562078216) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 1144039662764933220) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 9371954901322555981888) (lf 6510272597) (lf 6510272597)) (node (lf 8389566565) (lf 846764694902669324) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165847) (lf 878294296514854936) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026805) (lf 1008905282241953844) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 5369126924) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719085) (lf 6936768489915630878746) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15235080355) (lf 878307491728326696) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 9371702679952213475356) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 1153024870713393212) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 8707863089876363362336) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 17985404941) (lf 3178821) (lf 8707863110767084290118) (lf 17985404941)) (node (lf 15839232173) (lf 1144019867797536832) (lf 15839232173) (lf 15839232173)) (node (lf 1925339) (lf 9150539916047970631720) (lf 1925339) (lf 1925339)) (node (lf 8657952877) (lf 8191147077034557440008) (lf 8657952877) (lf 8657952877))) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 783712106733486108) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 9150593983432754987092) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 1071953475719790604) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 1134990678310223896) (lf 122608365592731) (lf 122608365592731)) (node (lf 33538661785629) (lf 123158725263456) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321745) (lf 140749501890572) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 999883785980477466) (lf 2089087) (lf 2089087))) (node (node (lf 11342766215) (lf 810742500255236140) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288176160) (lf 8412499009715336232988) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500754985) (lf 130853897093200) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178761) (lf 9445579739234849751088) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3277083) (lf 8707863098672456384560) (lf 1335435)) (node (lf 101716705222793) (lf 109964250431534) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 9150539909450900865052) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1117020815994978472) (lf 1112519965414375528) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10109185075051814371347) (lf 3260753) (lf 1153051255569743952) (lf 10109185075051814371347)) (node (lf 35737416622125) (lf 1117009265149542484) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 8265096202707324796972) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380159482921549872) (lf 1062924286098538504) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 8043618172539877081226) (lf 98965711314996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 1008893187614048286) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 135798812934152) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 129749620490252) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225560) (lf 1116999920441557020) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 1144050654458658936) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181492323) (lf 1062947929088426016) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 8781442900588476366880) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 1062952873400860732) (lf 11208302727)) (node (lf 1342130966965370924) (lf 1144021519816441908) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127007486189767) (lf 9372062967922403770396) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389500973) (lf 999873890375270408) (lf 8389500973) (lf 8389500973))) (node (node (lf 810733705035399300) (lf 3408231) (lf 8781713156148537688168) (lf 810733705035399300)) (node (lf 106114751766697) (lf 1117015865977405536) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443482325) (lf 9372080992216517935150) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 720660604922314764) (lf 2056419) (lf 2056419))) (node (node (lf 12684861595) (lf 126453502009446) (lf 12684861595) (lf 12684861595)) (node (lf 4094124059) (lf 1008900884195442732) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701903) (lf 1071955126732570632) (lf 69825498701903) (lf 69825498701903)) (node (lf 68726792364093) (lf 1153051255569743884) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123705863938193) (lf 1026907585788018718) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592303) (lf 8264852999531353325596) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 1071955129416925232) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889394241) (lf 990879885126402080) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92919001391241) (lf 3440955) (lf 9445804925813288452156) (lf 92919001391241)) (node (lf 7315267629) (lf 1144021520219095098) (lf 7315267629) (lf 7315267629)) (node (lf 181426532859982) (lf 900815594260381736) (lf 181426532859982) (lf 181426532859982)) (node (lf 7449927727) (lf 6936696422425988169736) (lf 7449927727) (lf 7449927727))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 1135043458626453624) (lf 1466515) (lf 1466515)) (node (lf 6510272537) (lf 1008922878186094676) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 999887084514967564) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228112411) (lf 878304192119652376) (lf 4228112411) (lf 4228112411)) (node (lf 33539064504365) (lf 1008908580776837178) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 120958292295692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224653501) (lf 8707655920994969059354) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6778429481) (lf 963877533915988008) (lf 6778429481) (lf 6778429481)) (node (lf 12819226783) (lf 7084324429206577840156) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 990900781685899334) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124410560) (lf 8781695102167609573408) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 3154370567) (lf 3293509) (lf 8781713137456840015942) (lf 3154370567)) (node (lf 7449485359) (lf 123158725222496) (lf 7449485359) (lf 7449485359)) (node (lf 15906611405) (lf 8486529186987256873000) (lf 15906611405) (lf 15906611405)) (node (lf 7449944145) (lf 846751502105542664) (lf 7449944145) (lf 7449944145))) (node (node (lf 32437673631771) (lf 3408255) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 109961632940060) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 9298276022413756923988) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 990895278289027084) (lf 2040055) (lf 2040055))) (node (node (lf 999903581619609754) (lf 878288799225069596) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 95507501207548606221221916) (lf 1008922874427998292) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555735073) (lf 1112485875318915098) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711704186634616894) (lf 1153006175592775706) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419399) (lf 864785695783780396) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 9371729701549977747484) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121032745) (lf 1112516666074136668) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 8560181059691454447664) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 17314234374) (lf 3326221) (lf 999895880608383024) (lf 17314234374)) (node (lf 2751782921) (lf 1008900883859898412) (lf 2751782921) (lf 2751782921)) (node (lf 106115557171377) (lf 9150422815860589019164) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835915945) (lf 1153042462899437660) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 148439304618014) (lf 3260743) (lf 1062970465587003472) (lf 148439304618014)) (node (lf 909359) (lf 136352864755832) (lf 909359) (lf 909359)) (node (lf 7449747535) (lf 6862999537914772619308) (lf 7449747535) (lf 7449747535)) (node (lf 8657936489) (lf 8781496930589865377800) (lf 8657936489) (lf 8657936489))) (node (node (lf 50031738740763) (lf 107212585435160) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023615) (lf 1134992877669023772) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 9372081014206750490710) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 1153024867290284044) (lf 8658034793) (lf 8658034793))) (node (node (lf 35736342749213) (lf 837755301926486044) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187765) (lf 1008923973939626070) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 1071941381091909658) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358985919) (lf 8781650062872800903194) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 8781713125362212110384) (lf 7158066364012550996100)) (node (lf 1044936280432255142) (lf 837768496066019380) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1630403) (lf 8412724189696705167388) (lf 1630403) (lf 1630403)) (node (lf 1007723) (lf 1112519965682810988) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 3244381) (lf 9445732885811436437596) (lf 14161240211)) (node (lf 35737416605737) (lf 1008923977362178134) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 9371900847131911159852) (lf 14295916691) (lf 14295916691)) (node (lf 1007715) (lf 8707854069482969071624) (lf 1007715) (lf 1007715))) (node (node (lf 33537051025421) (lf 107215269789760) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 783718703803252776) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 891811141637423112) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 1062970465587003404) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954589) (lf 878296495940796446) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 1117002668952191000) (lf 139100905971885) (lf 139100905971885)) (node (lf 8634112179769926238370) (lf 1112492473865175088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658083961) (lf 8191201133424225517600) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 145137145552902) (lf 3375413) (lf 8707854098070271393852) (lf 145137145552902)) (node (lf 4094042157) (lf 954865384912748602) (lf 4094042157) (lf 4094042157)) (node (lf 8486466154191170060422) (lf 9297942726354516951070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127393965) (lf 5903651732698609958920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087519273092) (lf 3285391) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 797232803100295312) (lf 1035953267949748324) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 8486457139288823463994) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 990876586591076364) (lf 1728691) (lf 1728691))) (node (node (lf 121508719763613) (lf 138551552508028) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528610971) (lf 1144008873016803372) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658228184424395685918) (lf 98417028366348) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792886373586534460) (lf 720660608143589402) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123708011454609) (lf 1144001176099864606) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341883) (lf 6862945485923151052828) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1153057306105086000) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 1153009474127659040) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 1071965570347958342) (lf 7379382255801213173892)) (node (lf 7315365933) (lf 1008913531800387648) (lf 7315365933) (lf 7315365933)) (node (lf 1679499) (lf 9297996775047603634216) (lf 1679499) (lf 1679499)) (node (lf 1144045712696983758) (lf 8707583853505326350344) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16443220149) (lf 711652313672171544) (lf 16443220149) (lf 16443220149)) (node (lf 8120967193) (lf 1135030264822464608) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 846773490995822604) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 963877532842246168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 1008911879311720512) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051105) (lf 135805256138764) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104127525053) (lf 8560136011600552755226) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1315106070263595048) (lf 1035935127954047016) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 70922862583857) (lf 8486276978811053899804) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076870067985174806694) (lf 1153030368271532102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195139) (lf 7305757426680649449520) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1153018270220681264) (lf 1335429)) (node (lf 3825541129) (lf 1035935128222482476) (lf 3825541129) (lf 3825541129)) (node (lf 141300197728433) (lf 8265006121918684200988) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108474212521) (lf 1112516666208354398) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10738606216) (lf 3244363) (lf 1062971565098647632) (lf 10738606216)) (node (lf 1071961176731410598) (lf 139651400097918) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 647239) (lf 9297996777246626889772) (lf 647239) (lf 647239)) (node (lf 8657936433) (lf 8560181037701221892104) (lf 8657936433) (lf 8657936433))) (node (node (lf 10404369013426501156891) (lf 107212988088350) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9076653869361316282518) (lf 783713206245113886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 9372081019704308629600) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 1044943972181000204) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293663) (lf 954848892238331932) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665325) (lf 1135030261064368224) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345474209) (lf 891811143248035872) (lf 141302345474209) (lf 141302345474209)) (node (lf 140204578824415) (lf 6936768493214165762080) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 8117459208518689669180) (lf 1543577607)) (node (lf 1044936280432255112) (lf 963877534721294388) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 2654292) (lf 9150611967044938924060) (lf 2654292) (lf 2654292)) (node (lf 16040943843) (lf 693629111150673928) (lf 16040943843) (lf 16040943843))) (node (node (lf 10537345157) (lf 3162463) (lf 8781713149551467921500) (lf 10537345157)) (node (lf 11215908654132681343016) (lf 1117010364661170262) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 696403) (lf 9372080991117006307372) (lf 696403) (lf 696403)) (node (lf 2007267) (lf 8707863076682223829000) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 116561319952468) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 783720902826508332) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 999897532694511624) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 1062971565098647564) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910161) (lf 864777999202385950) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697964) (lf 8265105198911463276568) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315726437) (lf 990890336124108848) (lf 7315726437) (lf 7315726437)) (node (lf 8658083905) (lf 9445579730438756728864) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 8707863105269526151228) (lf 84122371432583)) (node (lf 368653) (lf 1008913531397734458) (lf 368653) (lf 368653)) (node (lf 13490503816) (lf 9150539910550412492830) (lf 13490503816) (lf 13490503816)) (node (lf 1135037413930401964) (lf 8117261021547782684680) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 1135032459752079460) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 9298276008120105762874) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 1071941381091704844) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214846491) (lf 878287699444989976) (lf 2214846491) (lf 2214846491)) (node (lf 1126003273486450842) (lf 837768496401563700) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 103366105989132) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 8707583863400931000346) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8265006124671624773776) (lf 783718703467708456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 8486258964412544385052) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 999902479355985980) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 8781641058972081029152) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7379454317793767399556) (lf 3473729) (lf 8707854103567829532742) (lf 7379454317793767399556)) (node (lf 12617908397) (lf 1116999922857476160) (lf 12617908397) (lf 12617908397)) (node (lf 1695883) (lf 1035937876733116456) (lf 1695883) (lf 1695883)) (node (lf 1144045712428351662) (lf 7305703361494888349704) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805780617) (lf 3391869) (lf 10805780617) (lf 10805780617)) (node (lf 516135) (lf 711654512695427100) (lf 516135) (lf 516135)) (node (lf 8255152219) (lf 8265105231896812109908) (lf 8255152219) (lf 8255152219)) (node (lf 16443547861) (lf 999895880608120844) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326807) (lf 1026927927625547800) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221912093) (lf 1144019868133081152) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329681) (lf 130853897093132) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513899808129212) (lf 891797393983979546) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6912598055) (lf 1144021519011135528) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 7822203199355556839452) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498665) (lf 135805256138832) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 8560136023695180660784) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 8781641067768174051376) (lf 1335431)) (node (lf 97318121824393) (lf 1135014320024813612) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695649) (lf 1117002669220626460) (lf 141300197695649) (lf 141300197695649)) (node (lf 1049465172316979368) (lf 1112519964743286878) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96767761850504) (lf 3178833) (lf 1071984262045827152) (lf 96767761850504)) (node (lf 130854635823270) (lf 1026937272601968724) (lf 130854635823270) (lf 130854635823270)) (node (lf 14966972615) (lf 1008916279237279788) (lf 14966972615) (lf 14966972615)) (node (lf 7047094321) (lf 990866690986868744) (lf 7047094321) (lf 7047094321))) (node (node (lf 8043492070650799079562) (lf 107213927612460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 109961767157790) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 135805658841139) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 120952453726220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53330676293657) (lf 1008892087766876188) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 1117019161089736806) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668512) (lf 990890335050367008) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881521099733975230) (lf 8191147090228696973344) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 319495) (lf 3457321) (lf 990895278289190972) (lf 319495)) (node (lf 7181131823) (lf 1035935128759353396) (lf 7181131823) (lf 7181131823)) (node (lf 1468220762757849094) (lf 9298194926834138529820) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8389501035) (lf 891787497707765768) (lf 8389501035) (lf 8389501035))) (node (node (lf 14295441541) (lf 3318163) (lf 8781713150650979549278) (lf 14295441541)) (node (lf 106114751783081) (lf 1026943869671735392) (lf 106114751783081) (lf 106114751783081)) (node (lf 958549) (lf 9150539919346505515054) (lf 958549) (lf 958549)) (node (lf 2023651) (lf 8781713103371979554824) (lf 2023651) (lf 2023651))) (node (node (lf 10805813403) (lf 123158389719136) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 109962706681900) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 1062947927477813256) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 1071984262045827084) (lf 2072701) (lf 2072701))) (node (node (lf 106113677893785) (lf 963857191004717086) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 6862900449926877265948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 958565) (lf 1062947930162167856) (lf 958565) (lf 958565)) (node (lf 70926889590849) (lf 8707755003485306273824) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110510650499205) (lf 3522871) (lf 9445777904215524180028) (lf 110510650499205)) (node (lf 7315234829) (lf 1116999922454822970) (lf 7315234829) (lf 7315234829)) (node (lf 745551) (lf 9372080983420424912926) (lf 745551) (lf 745551)) (node (lf 8523735147) (lf 8781343808202534502408) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429642899) (lf 3424627) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 1117019164512288870) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 9298276011418640646208) (lf 8120885333) (lf 8120885333)) (node (lf 8389566549) (lf 891800691847462924) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375612447) (lf 774702708119928856) (lf 6375612447) (lf 6375612447)) (node (lf 35738222026797) (lf 1116991673299042356) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 12013142028) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719069) (lf 792718202181648410) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 124256760676515) (lf 109964250382376) (lf 124256760676515) (lf 124256760676515)) (node (lf 12819325103) (lf 6420241642551826022428) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 1153057306910392380) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224555201) (lf 8781650066171335786528) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 17985536013) (lf 3195205) (lf 8781650087062056714310) (lf 17985536013)) (node (lf 129754989985965) (lf 1144021520621748288) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794187) (lf 9298113868637915480104) (lf 1794187) (lf 1794187)) (node (lf 7449976913) (lf 8707655911099364409352) (lf 7449976913) (lf 7449976913))) (node (node (lf 828750302635278472) (lf 3539325) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 810733704497758236) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 9298185950421209350228) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 1153018270220419084) (lf 1040503) (lf 1040503))) (node (node (lf 855771900802187414) (lf 1135014318682636312) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570810925) (lf 125357748519012) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838173) (lf 140754065293324) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 1044919782925271066) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503532199) (lf 878300894926897196) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268019740704) (lf 8486285986010308657180) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032805) (lf 130849870561360) (lf 8121032805) (lf 8121032805)) (node (lf 3211529) (lf 891809488611885104) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597579) (lf 3326235) (lf 8781650074967428808752) (lf 1597579)) (node (lf 128105521225897) (lf 1026916381881040942) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545760) (lf 9298113862040845713436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1153049059969204328) (lf 1925227) (lf 1925227))) (node (node (lf 1237139) (lf 3342673) (lf 1153052355081388112) (lf 1237139)) (node (lf 3288719405) (lf 1117009268907638868) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 8412670155297269645356) (lf 5839167571) (lf 5839167571)) (node (lf 13577380159482652917808) (lf 1071931485487497224) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1286173) (lf 107214464483380) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1026907586123563038) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928845) (lf 806229004821676040) (lf 123709890928845) (lf 123709890928845)) (node (lf 8389615675) (lf 130849266335756) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516209176) (lf 1134992877333479452) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 1144052853481914492) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 1112518861070893088) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 9445525687243228184608) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 1071960072789819452) (lf 13355786375)) (node (lf 163834346553388) (lf 864793392365174842) (lf 163834346553388) (lf 163834346553388)) (node (lf 127008023060679) (lf 9372080982320913285148) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 1044909887320064008) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954848893111255172) (lf 3424615) (lf 9445795942803289505896) (lf 954848893111255172)) (node (lf 97318390276241) (lf 1135030260728823904) (lf 97318390276241) (lf 97318390276241)) (node (lf 134155184283858) (lf 1008916279774150708) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 792718200033984524) (lf 2056403) (lf 2056403))) (node (node (lf 14832345243) (lf 126456924602470) (lf 14832345243) (lf 14832345243)) (node (lf 8254873627) (lf 1026915282704957484) (lf 8254873627) (lf 8254873627)) (node (lf 69825498701855) (lf 1153019920025387016) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419804) (lf 1153052355081388044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123708011454621) (lf 1026927928028200990) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592287) (lf 8412426952121298173980) (lf 4362592287) (lf 4362592287)) (node (lf 129757943210210) (lf 1112519961656279088) (lf 129757943210210) (lf 129757943210210)) (node (lf 8658034785) (lf 999887084515360800) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 110511187435657) (lf 3522875) (lf 990900775847329862) (lf 110511187435657)) (node (lf 33538393350157) (lf 109964250579008) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 7822203205952626606120) (lf 1695949) (lf 1695949)) (node (lf 8523735119) (lf 720650712538939400) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1144050654123114616) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 1135023667752697940) (lf 8120885273) (lf 8120885273)) (node (lf 7852433461) (lf 1044923081459761164) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375596059) (lf 864774700667502616) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504349) (lf 1026922979286351930) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 122057803939852) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 8781442897289941483546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6778429485) (lf 1008898684836642856) (lf 6778429485) (lf 6778429485)) (node (lf 17114325167) (lf 900814493943431196) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 999907980940656710) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124213952) (lf 9445777888822361391136) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 5301985311) (lf 3342661) (lf 9445795924111591833670) (lf 5301985311)) (node (lf 3288719399) (lf 123158725681248) (lf 3288719399) (lf 3288719399)) (node (lf 15839494349) (lf 9150611973642008690728) (lf 15839494349) (lf 15839494349)) (node (lf 7449944113) (lf 8117414143935113560072) (lf 7449944113) (lf 7449944113))) (node (node (lf 50029859676187) (lf 3441023) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466535) (lf 954848892573876252) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 9372062998708729348180) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 999902477677985804) (lf 2089207) (lf 2089207))) (node (node (lf 999903581619609750) (lf 756690508633669660) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 95509714830349899919687724) (lf 1026937272937513044) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010313249) (lf 98416626106394) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711701987074490430) (lf 8191345245313766752282) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503581351) (lf 878307491996762156) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744829) (lf 900818891990007836) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835916005) (lf 1062970465587003443) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195149) (lf 8707755012281399296048) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 1106053) (lf 3162383) (lf 1044931877553176624) (lf 1106053)) (node (lf 3825606697) (lf 1008913530458210348) (lf 3825606697) (lf 3825606697)) (node (lf 106115557171361) (lf 9297996768450533867548) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608430249) (lf 1044957166320730163) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1216014783430770694) (lf 3342663) (lf 1071977664975962192) (lf 1216014783430770694)) (node (lf 131403519221927) (lf 136352865214584) (lf 131403519221927) (lf 131403519221927)) (node (lf 663631) (lf 7084360466799689891884) (lf 663631) (lf 663631)) (node (lf 7315726417) (lf 9445579717244617195528) (lf 7315726417) (lf 7315726417))) (node (node (lf 50031738707987) (lf 85771571781660) (lf 50031738707987) (lf 50031738707987)) (node (lf 1368215) (lf 1144000076923781148) (lf 1368215) (lf 1368215)) (node (lf 53332555817045) (lf 9298185957018279116896) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943288) (lf 108857020432396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53328528793629) (lf 864776899690758172) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187757) (lf 1144031962760986710) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490653) (lf 1071955127940530202) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 8707908122574102265882) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1122437) (lf 3277089) (lf 9445795912016963928112) (lf 1122437)) (node (lf 1044931881915957384) (lf 878304193998700596) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1153052355081388083) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537345171) (lf 3277149) (lf 8707908158857985982556) (lf 10537345171)) (node (lf 3288703017) (lf 1026938372113596502) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 9298167914032467279916) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8781641045777941495816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 13422952587) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 837761899331797032) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 98415418146824) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 1071977664975962124) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357598865) (lf 878300893987373086) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971869) (lf 7896161310237346398232) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 891811144321777712) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 8560136014899087638560) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 145138219294726) (lf 3391797) (lf 8781641074365243818044) (lf 145138219294726)) (node (lf 3288702989) (lf 954870335869190202) (lf 3288702989) (lf 3288702989)) (node (lf 8486466157489704943750) (lf 900822190659158046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598604) (lf 6493947543058389352456) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 3375473) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544912) (lf 1035953271707844708) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 9150539925943575281722) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 999883785980035084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607389) (lf 139647641542782) (lf 14832607389) (lf 14832607389)) (node (lf 855787295844221082) (lf 864786795630952494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 135800423710732) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 8117288053041151606810) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7084274890716363292816) (lf 1144021518340046878) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228243487) (lf 900812294920142876) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 103366106153020) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 8191345248612301635616) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7379454313395251101828) (lf 3375425) (lf 1153030364848586822) (lf 7379454313395251101828)) (node (lf 7315234829) (lf 1026926277485690944) (lf 7315234829) (lf 7315234829)) (node (lf 1695939) (lf 963880282695057448) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983726) (lf 8781370829800298774536) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675520925874) (lf 864774701003046936) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 1035953272043389028) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 891809487940616204) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 1008889888743620632) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977645) (lf 1026926277821235264) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338129) (lf 129754385448972) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131228) (lf 8707709964190497603610) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 1116985075893731368) (lf 1368103) (lf 1368103)) (node (lf 35738221944865) (lf 9150359765465805717532) (lf 35738221944865) (lf 35738221944865)) (node (lf 1908841) (lf 1153057307581481030) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 846773492338098224) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 8191345257408394657840) (lf 1597573)) (node (lf 7046766601) (lf 1116987274916986924) (lf 7046766601) (lf 7046766601)) (node (lf 141300197728417) (lf 954873082634993692) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835670185) (lf 1062971565098647603) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11812348040) (lf 3260747) (lf 1071978764487606352) (lf 11812348040)) (node (lf 130853696299174) (lf 963886881576763476) (lf 130853696299174) (lf 130853696299174)) (node (lf 7449862223) (lf 8265006130714777223212) (lf 7449862223) (lf 7449862223)) (node (lf 7315529777) (lf 8707754990291166740488) (lf 7315529777) (lf 7315529777))) (node (node (lf 10404369013426501148690) (lf 92368641548328) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 810734804009386014) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9150621013826612281444) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 1062958370958917644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342732825) (lf 954870333855924252) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 1144037460319125600) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668572) (lf 98417028759584) (lf 140752589668572) (lf 140752589668572)) (node (lf 140203773386943) (lf 7305703374689027883040) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617319431) (lf 3375401) (lf 8191246184813662093372) (lf 2617319431)) (node (lf 3959808045) (lf 1008913530995081268) (lf 3959808045) (lf 3959808045)) (node (lf 2654308) (lf 9298185919634883772444) (lf 2654308) (lf 2654308)) (node (lf 16846282987) (lf 720650709317550088) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147990681) (lf 3211615) (lf 9445804943405474496604) (lf 12147990681)) (node (lf 97318524526761) (lf 1117010368419266646) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241820755) (lf 7084387489496965791790) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 8781650052977196253192) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 117657408987222) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 810742500590780460) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 1044933528968298504) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 1071978764487606284) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954577) (lf 109961767116830) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 9150548914451132366872) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 860261) (lf 999897535378866224) (lf 860261) (lf 860261)) (node (lf 70927023611969) (lf 891800692518862880) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110510650499207) (lf 3359031) (lf 8781650081564498575420) (lf 110510650499207)) (node (lf 892973) (lf 1026922978950807610) (lf 892973) (lf 892973)) (node (lf 127556839325832) (lf 9298113863140357341214) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298226494919463764140) (lf 8191047997842755108872) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3539313) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 1135032463510175844) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 9372080998813587701818) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 1153006175592333324) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 711652313336627224) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 864790094165835828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 108863664209932) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180221) (lf 8781370839695903424538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8265006124671624741008) (lf 878300894658461736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 9150341751067296202780) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 1112516663926652988) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358772929) (lf 9445723845626832846880) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1269899) (lf 3522881) (lf 8781641079862801956934) (lf 1269899)) (node (lf 15839133869) (lf 1135012668542779456) (lf 15839133869) (lf 15839133869)) (node (lf 1794243) (lf 1117002670025932840) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 792708306576998408) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416458905) (lf 3416479) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 756690508969213980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 9150548947436481200212) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 1044931877552914444) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 1035935126880305176) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 116561655496788) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332689952801) (lf 130849870561292) (lf 53332689952801) (lf 53332689952801)) (node (lf 9335178535360133824700) (lf 8117459189826991996954) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766243) (lf 783720902490964012) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241712) (lf 7895990175650529263644) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121032807) (lf 129754385449040) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 8707709976285125509168) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 9445723854422925869104) (lf 1597575)) (node (lf 128104984289447) (lf 1144021519279570988) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197630113) (lf 1135017067730141212) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150634525732254580904) (lf 1062977067421630568) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3211601) (lf 1153049056546455632) (lf 1204243)) (node (lf 1450033) (lf 1026937276360065108) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1026930677746794540) (lf 16040714439) (lf 16040714439)) (node (lf 8657707057) (lf 999873890375827464) (lf 8657707057) (lf 8657707057))) (node (node (lf 8043618172539944263818) (lf 95667176431662) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 954849992085504030) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 98415417589768) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315186360) (lf 122052099571724) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10625756950164884652056) (lf 1026906486276390940) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 1135033559599251558) (lf 106115557138605) (lf 106115557138605)) (node (lf 140752589652128) (lf 999897534305124384) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445881518900173848766) (lf 8560081971703559094304) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 581639) (lf 3162411) (lf 999902477678149692) (lf 581639)) (node (lf 163831125229612) (lf 1116999922052169780) (lf 163831125229612) (lf 163831125229612)) (node (lf 1468229558850871302) (lf 9371981903129110954012) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 8389501029) (lf 74772159496200) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295670937) (lf 3342687) (lf 9445795937305731367006) (lf 14295670937)) (node (lf 97318524493969) (lf 1026943873429831776) (lf 97318524493969) (lf 97318524493969)) (node (lf 7852499029) (lf 9298194936729743179822) (lf 7852499029) (lf 7852499029)) (node (lf 2023635) (lf 9445795890026731372552) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638235) (lf 125353990381668) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 954857688666898476) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1062924286836965384) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 1153049056546455564) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863938201) (lf 963877533244899358) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564735) (lf 900806797361922076) (lf 1564735) (lf 1564735)) (node (lf 130307766132963) (lf 1112518862144634928) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658067553) (lf 8781541979780278698016) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 8781713131959281877052) (lf 92919001325701)) (node (lf 4094042157) (lf 1135009370007896122) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 900814494748737576) (lf 876623) (lf 876623)) (node (lf 7449960495) (lf 9445426594857286320136) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546503) (lf 3539315) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 1135033563021803622) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 9372062987713613070400) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 87966299193356) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080595991) (lf 878296495538143256) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026781) (lf 864793392700719162) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 7986610188) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719037) (lf 8117360110635189665818) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3557138473) (lf 954855489308098600) (lf 3557138473) (lf 3557138473)) (node (lf 12819325087) (lf 6641602571436743295004) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 108857020432435) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956119745) (lf 9445732852826087604256) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 147337511141389) (lf 3227973) (lf 8781695123058330501190) (lf 147337511141389)) (node (lf 1433647) (lf 116561655914580) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 9371900844932887904296) (lf 1925259) (lf 1925259)) (node (lf 7449976881) (lf 8781442887394336833544) (lf 7449976881) (lf 7449976881))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 837755302262030364) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 9150621005030519259220) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 891816085010481164) (lf 974951) (lf 974951))) (node (node (lf 999887088878043286) (lf 1144021517937393688) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570810909) (lf 126457260146790) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321697) (lf 806232304564568090) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634747998) (lf 1062934181703188506) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745419427) (lf 837764098019508268) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228420168508112928) (lf 9150368772665060474908) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7047258153) (lf 135805658841168) (lf 7047258153) (lf 7047258153)) (node (lf 3227913) (lf 8117459201921619902512) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335443) (lf 3522845) (lf 9445732861622180626480) (lf 1335443)) (node (lf 128104984289417) (lf 1026927929101942830) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595480224) (lf 8265105201110486532124) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449976939) (lf 1153057309863182440) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269907) (lf 3342675) (lf 8560289170271767347292) (lf 1269907)) (node (lf 35737416622121) (lf 1135023663659057236) (lf 35737416622121) (lf 35737416622121)) (node (lf 12470404365078758055954) (lf 8486457131592242069548) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 974965) (lf 1152996279988125704) (lf 974965) (lf 974965))) (node (node (lf 18143888236557) (lf 102264246198330) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 1116979578671136798) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 1112473779482869768) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 140746078945292) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357631641) (lf 1144000076588236828) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472877) (lf 9150287705672744402968) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789603) (lf 1071944679626792992) (lf 15369789603) (lf 15369789603)) (node (lf 8658083965) (lf 7305757417884556427296) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 1153024867290447932) (lf 13355901063)) (node (lf 163834346553390) (lf 878307492936286266) (lf 163834346553390) (lf 163834346553390)) (node (lf 127007083520135) (lf 7822176178857304195102) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788191944845590572) (lf 1062924286097981448) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087519273106) (lf 3539303) (lf 9445804952201567518828) (lf 954862087519273106)) (node (lf 106114751766673) (lf 1135030264486920288) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 900825491073138746) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 846761396367736844) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730843) (lf 136349106659448) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550665754) (lf 1035922481959714860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 1153057303420731400) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 6493974574551758274586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677861009) (lf 1116979578335592478) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523358271) (lf 9371657643955939688476) (lf 8523358271) (lf 8523358271)) (node (lf 134155989721314) (lf 1153018270220443696) (lf 134155989721314) (lf 134155989721314)) (node (lf 8658034753) (lf 1044923081460154400) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 110512261177481) (lf 3178813) (lf 999907975236288582) (lf 110512261177481)) (node (lf 59927477755949) (lf 954870336271843392) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 9297942731852075089960) (lf 1679555) (lf 1679555)) (node (lf 8523735087) (lf 8117288043145546956808) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 3424633) (lf 2214797335) (lf 2214797335)) (node (lf 11363716799950966136882) (lf 1144050657881211000) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967253) (lf 1008923977697722454) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 1062937480237678604) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030431771) (lf 878307490654584856) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570860085) (lf 1116994971833925690) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 135804584968204) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 9445525683944693301274) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 160532187676712) (lf 1008913530189774888) (lf 160532187676712) (lf 160532187676712)) (node (lf 17114325151) (lf 7822194192156302082076) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 1044943977214443590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564758855778496) (lf 8781713116566119088160) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 148437157003270) (lf 3162439) (lf 9445804931310846591046) (lf 148437157003270)) (node (lf 7449485359) (lf 125357748478052) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9150620980841263448104) (lf 1695823) (lf 1695823)) (node (lf 8657952849) (lf 8191201120230085984264) (lf 8657952849) (lf 8657952849))) (node (node (lf 32437539397651) (lf 3473791) (lf 32437539397651) (lf 32437539397651)) (node (lf 1466519) (lf 1008892088102420508) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 9372081013107238862932) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 1044938474622779404) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552459926) (lf 878294296783290396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 95509714830349899919622172) (lf 1035944472192270420) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838161) (lf 990890334647713818) (lf 8657838161) (lf 8657838161)) (node (lf 115457101795695841518534718) (lf 8560280126788628873242) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503515783) (lf 109964250415148) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 900822190524940316) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 1062970470351863900) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244301) (lf 8781541988576371720240) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1138821) (lf 3211535) (lf 1062946276331094064) (lf 1138821)) (node (lf 3288670217) (lf 1026915282369413164) (lf 3288670217) (lf 3288670217)) (node (lf 141300197728441) (lf 9371783744745506291740) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899593) (lf 1044957171353976926) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97317584773257) (lf 3162443) (lf 1153042459476590672) (lf 97317584773257)) (node (lf 131404458762415) (lf 138551888011388) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 7084387488397454164012) (lf 6375989319) (lf 6375989319)) (node (lf 7315726385) (lf 891787498379329544) (lf 7315726385) (lf 7315726385))) (node (node (lf 10404224882845128286226) (lf 107212853870620) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023591) (lf 756691608480841758) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 9298194964217533874272) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 990900775847247884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 35736342749209) (lf 109961632899100) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 1026943870007279712) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212065) (lf 806241101060374560) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887615) (lf 9445777885523826507802) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3326241) (lf 9445804919216218685488) (lf 1105927)) (node (lf 1044936279962468488) (lf 878307492533633076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1859779) (lf 9298167905236374257692) (lf 1859779) (lf 1859779)) (node (lf 15906726115) (lf 1153052358504087662) (lf 15906726115) (lf 15906726115))) (node (node (lf 12147957907) (lf 3293533) (lf 8781695135152958406748) (lf 12147957907)) (node (lf 4362477613) (lf 1026938375871692886) (lf 4362477613) (lf 4362477613)) (node (lf 8043744303020015894674) (lf 9371954890327439704108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 9445723832432693313544) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569883) (lf 13423370384) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 864783497096069160) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 135798813491208) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 1153042459476590604) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910169) (lf 837756401438113822) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 8265096191712208519192) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693667) (lf 98418102501424) (lf 7315693667) (lf 7315693667)) (node (lf 70927023808577) (lf 8707709967489032486944) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1188972293469052934) (lf 3424565) (lf 9445723861019995635772) (lf 1188972293469052934)) (node (lf 7315267629) (lf 963877535123947578) (lf 7315267629) (lf 7315267629)) (node (lf 128106595147913) (lf 9297996769550045495326) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 6936669400828223897608) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838675991) (lf 3441009) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912512144) (lf 1117018061242564708) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1108007568553951430) (lf 9298113878533520130106) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1044919782924828684) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853224602) (lf 139651064135806) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1126004373065261234) (lf 109962840899630) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025162911) (lf 98418102239244) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768221) (lf 8191075029336124031002) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8264866511433774596240) (lf 774711504212951080) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341871) (lf 7822176177757792567324) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 135802303152188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 8560280130087163756576) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7379454317793297612932) (lf 3408193) (lf 8191345269503022563398) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 1026927930309902400) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 1008916278968844328) (lf 1794255) (lf 1794255)) (node (lf 1076488969238724782) (lf 9445453616455050592264) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268893321) (lf 3219847) (lf 10268893321) (lf 10268893321)) (node (lf 516153) (lf 109961364504600) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 1117018065336205412) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 96762392346636) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282395) (lf 1008913529116033048) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977629) (lf 1116998270368809024) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 135805524606988) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131196) (lf 8781496940485470027802) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154452519) (lf 1116999921246863400) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 9297933718055750565916) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047274597) (lf 135804584968272) (lf 7047274597) (lf 7047274597)) (node (lf 3252619) (lf 8117414165925346115632) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 8560280138883256778800) (lf 1138823)) (node (lf 57727649128457) (lf 1116999921515298860) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115288670369) (lf 1008916278163537948) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117020816129425608) (lf 1062971569863491678) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11812470929) (lf 3293515) (lf 1153043558988234832) (lf 11812470929)) (node (lf 130854635831471) (lf 1008922874092453972) (lf 130854635831471) (lf 130854635831471)) (node (lf 778319) (lf 9298023798844391161900) (lf 778319) (lf 778319)) (node (lf 8657903697) (lf 8781541966586139164680) (lf 8657903697) (lf 8657903697))) (node (node (lf 102815008792731) (lf 107213659177000) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 837756401773658142) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 9298276032309361573990) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 1071965570347876364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528777241) (lf 963856091493089308) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399599773) (lf 1117018061578109028) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709958095008) (lf 87968916832288) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445881521099734106334) (lf 792721500716531744) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3408169) (lf 8707755018878469062716) (lf 4764803079)) (node (lf 7181033517) (lf 1026919680415924276) (lf 7181033517) (lf 7181033517)) (node (lf 21744091220) (lf 9371972895929856196636) (lf 21744091220) (lf 21744091220)) (node (lf 1941613) (lf 792708304429219848) (lf 1941613) (lf 1941613))) (node (node (lf 14295474329) (lf 3244383) (lf 8707908159957497610334) (lf 14295474329)) (node (lf 106114751783085) (lf 1135024766928781398) (lf 106114751783085) (lf 106114751783085)) (node (lf 761941) (lf 8264979110216524578862) (lf 761941) (lf 761941)) (node (lf 2007219) (lf 9445732839631948070920) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569869) (lf 117660831580246) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416524441) (lf 837764098355052588) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 1112516660436992008) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 1153043558988234764) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454623) (lf 109964250300446) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 9150593950447406153752) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852630117) (lf 1044933531652653104) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 8117459193125526880288) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 9445732868219250393148) (lf 92919001325703)) (node (lf 4094009357) (lf 1026927929907249210) (lf 4094009357) (lf 4094009357)) (node (lf 127556839325832) (lf 9371954882630858309662) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135037413527748780) (lf 8559982879317617229832) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429659287) (lf 3359091) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 1144039659006836836) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 792721498568917004) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214846487) (lf 878288798956634136) (lf 2214846487) (lf 2214846487)) (node (lf 1548349) (lf 954862086713409588) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 135802974158860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067049149) (lf 9445453626350655242266) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8265006124671490523280) (lf 878304193193394216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575583) (lf 9297915703657241051164) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643239) (lf 1071960072789655603) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304224751841) (lf 8560289137286418513952) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 147337511141389) (lf 3547567) (lf 9445723866517553774662) (lf 147337511141389)) (node (lf 129754989985965) (lf 1135014321366990912) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925315) (lf 8486457129393218813992) (lf 1925315) (lf 1925315)) (node (lf 7449976937) (lf 8117360100739585015816) (lf 7449976937) (lf 7449976937))) (node (node (lf 12416393353) (lf 3441021) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 774704907478728732) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 8412724220483030745172) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 1062946276330831884) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 1116999920173121560) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311901) (lf 117661167124566) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329633) (lf 135805658841100) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872510601273245884) (lf 990876586591518746) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745435815) (lf 878297596391964716) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241696) (lf 8264925057125391384604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274537) (lf 130849266335795) (lf 7047274537) (lf 7047274537)) (node (lf 3383707) (lf 8781496952580097933360) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3244315) (lf 8560289146082511536176) (lf 1204363)) (node (lf 128104447402121) (lf 878300895061114926) (lf 128104447402121) (lf 128104447402121)) (node (lf 7121298999747529801888) (lf 8412670146501176623132) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117020816129196200) (lf 1071984262045827123) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1812127763) (lf 3244369) (lf 1071986461069115472) (lf 1812127763)) (node (lf 26941189365801) (lf 1035944475614822484) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040845519) (lf 1135017068803883052) (lf 16040845519) (lf 16040845519)) (node (lf 13577380159482921549904) (lf 1044909887320621064) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 8043618171440365453450) (lf 107214061830190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 963857191340261406) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 74774776741896) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056315) (lf 127550328799244) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225564) (lf 1116978478823964700) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 1135043455203901560) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 1112511164489383968) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 8707655924293503942688) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 1044938474622943292) (lf 10134560903)) (node (lf 163834346455084) (lf 1135014320561684532) (lf 163834346455084) (lf 163834346455084)) (node (lf 12027736550504854511622) (lf 9298275991627431346204) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315693613) (lf 990866690986311688) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295670941) (lf 3359079) (lf 9445804944504986124382) (lf 14295670941)) (node (lf 106114751783057) (lf 1117015862219309152) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 9298276001523035996206) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 9445804897225986129928) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682651) (lf 125357412974692) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228358203) (lf 963864887921655852) (lf 4228358203) (lf 4228358203)) (node (lf 53332690001951) (lf 1071931485487259656) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889361469) (lf 1071986461069115404) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677893777) (lf 1008893187278503966) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592315) (lf 7895918118056491204636) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 1071953475719815216) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067521) (lf 9445624766435030515744) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110512261111941) (lf 3391803) (lf 9445795918614033694780) (lf 110512261111941)) (node (lf 3288702989) (lf 1135014320964337722) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 7822194198753371848744) (lf 876635) (lf 876635)) (node (lf 8523735143) (lf 6493974564656153624584) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 1144040762276560998) (lf 1466531) (lf 1466531)) (node (lf 8120967255) (lf 9372081002112122585152) (lf 8120967255) (lf 8120967255)) (node (lf 7852564565) (lf 990879885126008844) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915351) (lf 878300893584719896) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311931) (lf 954865385248292922) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 16576544780) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653533) (lf 8191147086930162090010) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6778363945) (lf 954870334661230632) (lf 6778363945) (lf 6778363945)) (node (lf 17114325179) (lf 6862963500321660567580) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 108859637760070) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410592) (lf 8707908125872637149216) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 147337511141389) (lf 3260741) (lf 9445777909713082318918) (lf 147337511141389)) (node (lf 401455) (lf 117661167542358) (lf 401455) (lf 401455)) (node (lf 8634058124478226382986) (lf 9298167911833444024360) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657952873) (lf 7305757404690416893960) (lf 8657952873) (lf 8657952873))) (node (node (lf 17044376608787) (lf 3383707) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023609) (lf 864776900026302492) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 9298194957620464107604) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 103359462211596) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 711654512359882780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 136352864796792) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313297) (lf 806241100657721370) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747966) (lf 1071941381092147226) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503515811) (lf 878304193461829676) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 9297942725255005323292) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738601) (lf 1044956071842349148) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 8191246178216592326704) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597587) (lf 3440927) (lf 8707908134668730171440) (lf 1597587)) (node (lf 128105521160329) (lf 1116999921649516590) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933327044768) (lf 9150548916650155622428) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 893035) (lf 1071986461069115443) (lf 893035) (lf 893035))) (node (node (lf 1728659) (lf 3178845) (lf 8707863122861712195676) (lf 1728659)) (node (lf 3288719401) (lf 1135023667417153620) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 9150539918246993887276) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 8191345235418162102280) (lf 1007733) (lf 1007733))) (node (node (lf 33537319477275) (lf 107214867136570) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 1144001176435408926) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 806241099449761800) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255266875) (lf 999920069864292364) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357631633) (lf 878294296917508126) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472861) (lf 963880281621315608) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 1153019921635999776) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 846764696245076000) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 8191345264005464424508) (lf 13356032135)) (node (lf 1417261) (lf 109963646165050) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 6862963501421172195358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639725) (lf 1071931485486940168) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087250788484) (lf 3244397) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751733905) (lf 1144037459983581280) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376054855) (lf 954873084648259642) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 891797393312530444) (lf 1859795) (lf 1859795))) (node (node (lf 12684894365) (lf 136352529252472) (lf 12684894365) (lf 12684894365)) (node (lf 105016045559963) (lf 1116987275252531244) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 98416625664012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 6936696432321592819738) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863905425) (lf 1116999920575774750) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341807) (lf 6346436651858344083484) (lf 4228341807) (lf 4228341807)) (node (lf 134156258156770) (lf 1153019922709741616) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926620958785) (lf 1062937480238071840) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261243017) (lf 3277117) (lf 1044943972181082182) (lf 110512261243017)) (node (lf 59926672416781) (lf 963877535526600768) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 9297969753449839362088) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 8191075019440519381000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214797321) (lf 3449251) (lf 2214797321) (lf 2214797321)) (node (lf 12685090997) (lf 1144052853146370172) (lf 12685090997) (lf 12685090997)) (node (lf 6510256153) (lf 1117010368754810966) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 1071944679626637324) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375596055) (lf 109964250251288) (lf 6375596055) (lf 6375596055)) (node (lf 33539064438813) (lf 1135009370343440442) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051153) (lf 127550328561676) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527037) (lf 846761397710192666) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 160535408902184) (lf 1026913083346157608) (lf 160535408902184) (lf 160535408902184)) (node (lf 9371810785588751483038) (lf 8264916049926136627228) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076843046387410583718) (lf 1112516664597741638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157563659344150720) (lf 9445795903220870905888) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 148439304486918) (lf 3211591) (lf 999920069864292432) (lf 148439304486918)) (node (lf 385063) (lf 125357748936804) (lf 385063) (lf 385063)) (node (lf 5436465223) (lf 9298194933431208296488) (lf 5436465223) (lf 5436465223)) (node (lf 8657952817) (lf 8560136001704948105224) (lf 8657952817) (lf 8657952817))) (node (node (lf 50031738724379) (lf 3539327) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564839) (lf 1026906486611935260) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 9150593984532266614870) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 1062952873400696844) (lf 2023639) (lf 2023639))) (node (node (lf 1318945) (lf 774704907143184412) (lf 1318945) (lf 1318945)) (node (lf 95509714816837451367415836) (lf 1135023663994601556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510223393) (lf 1112516661644951578) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985967) (lf 8707854079378573721626) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8486285992611741450374) (lf 954857688331354156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 7822257242551085383708) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659625) (lf 1071977664975962163) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260685) (lf 9445624775231123537968) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p35605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ca19dc06f230e06747cd890500da05d42988dc11eba11cc235917f128a153c1de80d702e60f541ec891d122a0cec19c8283045a1dd47f8891111ea0e8447b891910ca43020cec06f231a067403791871de624c448084df2327263c0384baf8c1a2eba8c8c4e31201463e06b918aa31b461c482518b893e132a8c3c06d1eba3bcc23984630236048c09291871fe240543b18527204a12a4129918980e6263e21589539006218c43d406f80da3d747798dc3000e005c037898f0236048c08e81251fe23e6c80a87630ec2069405c902507460b7c1298711140628342718952931f05246e08dbd011e05fc0d5819f034a25244c28317131e239c403918f21cf01fc04180330062439a4c7cef30ff601c2409c3d905120c140b945399102235c404406fa31a461c4098dc108e6118c4ce852b1326266c38c9015131e035c29c853100de12443ba88f511ee15d44328f9b035606944c28949077a0c5c1f9406fa30e204c4ce898f01ae14e4298806d1eba118c239852b202a13b4779899b0e3205246e08dbf00de1164310877511ea23dc43291891306042c1ea8819068a05cc461834f02fe06ac405898501060ee41f85189a30e3bcc23184730a5640540368f5d09da01bc22c83350466462c86d80828a7301b47ae846308e614ac80a84ed1de6461c4c98149203a05f429c83d507b201bc4c19189046611624c7c993133a11cc235854f131e14d480e518780da3d74779847308c6046c8c348139026463e242900a9027052440988e50ff2463a409c06d1eba11cc2318805102601fc0008109020e13b419c90151fe214ac0a1808ea31f3bcc0368f5d029201bc425918b231b067c047406f910e222444688e511ce230c3fc88071032020c03f800100de08b4083518b80da3d74779847308c614ac80a812509da01d44c1823108b146260368f5d1de611cc2318981230f14ac8c2c1252029460e1299181891600d403a90db00fd21b6436886f11e545fe0bf806d00360064003800f08d645f40ba854d07ba05cc0658931032624028bec909031624c28bdc909030e2402423c8df108d215647b8854a2f3062c4a65177830e064c4db49719576064c4b8517583de0a241788222a2e70f6414451718a42456e482915b121145be036838d224545b60928e42a2d7248449e87a7128945a60f985dea2cb0f348b251678b6a1b120bcc17905b944d637c8331226945960f782b30511458e34a868b0cfe425a8b0c6f922692b6e56d87a9156d457e0f78288975b0f6c3334a6994d21ef43dd8a608f7f1efc5d651518f7645428a6c0b50a4d1efe8a687be94e3264c3d8899a90970f5c53847ed8fda212a16ec2cd05b9457637d87210f1d456e0c18920a26714840dd806d2265456647b88d89197452c1084833919620ca8abc41f05e60a2255fc06d0a9605d2538c06d05aa1cb41a647bf94e21efc55f515590d2237646f88dca2a7005c00387210ed21b9c37480bea2a31e8c55f514f831226aa8a6c7a50f4e2982894c06d05aa44a28a5c833119623820bcc84511b505d60ba830102f145260ca91478ff6239c41148cf87ba233a8a2c6e90ed1450e3f6886ca2830f4420f513f9efa3c8408e8fc6a2530f2c1a248cf80da035c894470f8df21b8c193870e8fdf1fbc46786a4a27b166c2ef513b90ce21164768844a2731cb43c9484d8fde2134176513790d220c646f8830916f23dc45b51358dba1c3a464c8cb119144ce1cf8146a2631c84362512f8ba60c2a896c285061544ae390876504d21da2534ca690f822ada894c54d02f9449e16a86fb0e5a1b124f8c9f103ae075451749f1940e07644f842e585a60b92892c24b049a3bba147c7210f210a3614682ff051d1dbe27b81128d63059c0b2811705aa0d1c358830a8ed71dbc354876aa2470b54393834aa2431be436f8ba893cb0b541a249db8dce1db24eac9db13ca13744ea50e787722eae1f985c185da439c43245bb8df22eaa210c5bb0d56170220ec42105e21072871d0e3110d447e17882ff044d44763e683d10f2508a61978228a2370cac0d380f2882310441ff830a917f22fc43ac8d710e9446619687148883108c22051178df22ebe1988714975b2b6c55b87ad14d108ae35486bb0975089611282f304552ea6198871281970334065855108e6008a5d3cba717522eb42688baea22b0ccc38a4bab86661c4a5d3cba51756134c5d34ba589ae13745d251138dbe1c32888c0d70a9a0f7426486bb0f25443e4728834a21b01cc3f3c7fd0fce21d4216510b8642106a884c7ff220f230c45251058b6210b2881c20d00891fae3f5883ca20303ac05c50ff885a078487ec879105722cc41550fb89f21b1241bc8e7106d43e613e8080a1ef0204869d0d3106d43d627e8476a1a3434403950f3840e43c60178044a1df1b7438850ed841243ae2d681de8027004c005821d00c943a6195841e90fb239443e50e791ee2132872c83521c723943fc50e1806a020286fc08121bb115411b50db8ff243664728804a1af03a418550d591ca204a869c8e7100d43460ef87fd1053235c41440ab8a0e1b4c39f40a5814a02ac01150cf892e19aa866c6fd03e60c2a865c32b037a03ca864c6fb0cc2431e0fd85e298fb179c2fa8c7ca18b07cc2ee50c3819e1322680c21b042a0c2a37bc6f50dee3402860c30f06a20fb285fc5970b8d) (ReplayFast.packedGroup 6 0x24143dfc17f011d0676239846b0aaa256c2a74089820605fc409819d011225c23dcd15911e906763dc817f033a26b440987bf011e05fc036847302ea11ac2a780d702e60f541da8531126224844a2891d0322064c379871d120a24043bc88ff228626ca3dfc79911ee1efa409c17f011e040c4a08813033a01b40bf81750a8e26b43dc898500de1f3c49e90e7120126163cc916b11ef1be487748138f7225140ce817f00da03340b983d5123a1c74379810312820ed418181750a62204c03787790b0a23d44a988f7120a21944d948138f3225948b547ad80da204a0cec7b9020606743d6898514c229b24c2c06f020605fc239846b135605642ac898502fe1e9c04786ff22f624f44b28940935705fc4e189c10f4e26f437c8965150d1eb60ce806f0f7211cc235855502b226dc4d587ad138506763dc847308d606742aa81b4833b05fc4d8914f0f32040c0bf806d011e06d40ce915b128216141dd814707261f3c05780ad069e247449e892912320c6436690c1227744ec16e514f82fe2a1e047917a92e325c453647b9820605fc3dc8abf011e25043e28a60811325040448a868f7305fc04787b894c305fc04791710b29259619990ee8113016c044495b80da0f3c06b8172929b264c3cf899c925b24b4530917712c924b6496917912b524b60c9914e8f7345fc4904103820605fc04789310f7225344968900929b455c057894c836b05fc0368175036924b60bf808f00da06240ce83cf02e6035c26c892ca2af05fc04781030e6611cc23189051b7b14ac4a940cb80360064003800f08d6033c065494d820605fc04789310e6611cc23185251252141c2bf90008f73040c0bf808f126224843dc917f22fa064c0c88901129a2412081c17f020636f44d84ff18c8a09b26dec4731fe205fc6de841f07a20c0c037873308c6455c08d89530a5a12e40478711127a1e6c4a251579fe205fc20e859522a7051404789049b7b3fc4037832d065605fc6de8159011e24f4480879b128a1514873c4db125936f66de819ca1c70f348ab4ff1820605fc7f889b092a701b44a98ebb02563d527f8c7d50f9a1e646de817f00da023c0ce8945127a054c0ac86f307921c6436485850ef223d447c88f711da23a442b8ff1028e44a4482891d06c60cf616780f906793fc61a7873f0e7a18e4488839b070a241448e81211b830b3c19e4dbd820605fc03681750a8e36f4047892d12420f3c3ea8173127a033426d89009b7b05fc081833b1363023c49049ad80da1dd617a82f102e50cee0368774820705fc081806f0f420cec55f8985811e251219dc33b033926061db83bd134e212c4e141038f320cec081817f00da023c0ce8abf02ea14c44a286f30e3226041de8779120223d40c6831711ee24144328147069e0fb24c0c9450e321bcc036817f02ea14c40668173076a0f5448e894d0ef20b3c1ab890511f223b442b833d12a704740908ee8929b01b40668173076a05d4298894513661bcc38c8779107b2194408c8f711e90cee08183e102fe01b40a483bb06761e64047917b22b6051c1a780ad015e2464494830f0db60b7489d83ec8677040c0bf85948207040c2c287b700dd040e08181b582b206760bf819c82b301b40a9814b1ead040e0bf806d157e05d42c2808f00de1e844a240fb89de056c08440e38602107a03dc1b7083901be071833b02b20504071815908e601b47ae81b51de6118c295806f01f2048c07d8ff10ec64094129861f00e6200440188b310c620f4448823900f61162037cdc301c611cc037846b00da3d740da815b203a154423181590a4e127c6df85550a561c8437386c50e66212c7798475003600644c18071067220047f888b30ec6230481282530c3e18f408185a5051a19842d1415981c601b47ae8ef3202a04940ac91871325056680a80e300de11ac239806d1eba06d40ad901d0aaa212c0ac833b036206dc09f8ff122a60ce452a8a491476141c1b48a43016e288a0dac0e3135a05620d1c95300e5038e0ac8dc100da3d747798dbd000e005c0719015034606d408d811d1f3606b40df81c3017625344c089aa836b01b47ae80e3202a068c0ac808f035a06e44bb41a38296056c7cd85872039038e0ac806d1eba3bcc09281a302fe06b40df81c3037225244c28977018a0c5c1dd83f310d2237c04688110082038a0d1c08f02b311d42358159121201bc0da89150506409c4d8890503462afc33449b380da0334056817312320f541e7891d218224824d8c159121201bc6e0806d1eba3bcc6de8007002e046c08e8f9b035206bc05d890112422606254900b062e12148738873885609fe403823391ce21ca0dac159121201bc0368f5d1de60f64144830502e605f40d18587230a24120acc06d1eba056c80e814b1f3605540ac8dc11de636f41198587202a049448281b503762404490831707e621a443288df11ee214447a82ed03ca09fc48a828d051219441ed877b128908ce0368f5d02b640740a58f9b029211cc235918d0aaa212c48e8339027e3fc2081c981130601ec119822d020611648718074935b01bc4db89ad011a370c02d900b129a15c427184d909be40544de89b313621b8438884b70e1a0bd422384caa30f15c480549ad80de26b219dc06f00da3d747cd814b033b023c484406f80da01bc0ce833b12421dd61e7841f05ea)) (q (ReplayFast.packedGroup 6 0x1c3637c870c8f2b1bec3ca45df8dfa177a863c6fd218d178e37e85e28bb71bf42ed50c58dfa43122eec6fd0bb9178637e85e08887108c221443f884610fa2d1c4270b45074e16b81d2a1871bfc86144c78dfe131a267c6ff099d132637f84c8899b1bfc266498187762602890c60922411bde37886f6918712a429348b1918622c28f9c2330fe547c62e686c48ff7010c3fd87f2a3df125423b51c789ea471a8f6c7fb100d47ae25f845908662224473887ea3d3116c2338526a3cb162c20a91e4a3cf087413882c8a3cb021c8f1c14101d6073a3fdc8e70ff5474607591d0a3c3103c8e951df84ca16c488647fb8ff647628eec7f3100e010c03f91db81b605240e351d3806e474a8ecc25300e5475e1fe8287058d47562e18612a3a700e418551d1a39a02ea8e7c49709e2161c2a851cd802201823fbc8630fed01ae10e806980d2001403551cb805e46ba8e4c6e50ed9471e27986c4a2f345e424384892119471610f830aa33b4714094919ca38b3b540918f4290a70bb44378852902b239c40a51c38c32185c2cd85e2a3831c1c3ef51bf8896184a8dec6dd0ecd46ee79f8ed11d7a048477c4f3f9e7e04740958f609e7f3e840928f3ea3731fcc8dbc8e70ff546d6212847694db01b453648a5914a230c43b5191828213c42934f7b9ef63c7c0938ec49ef7048c0978f7a8e571cac3c94835a32220d28d9c02500c1469e1e791a702f545ee1f2917a86930b541ea8348a3631fec47387f3235f037c02151ada35a04a408f812d1d8546b68d6812f024e3ae28d6ced702463d128d5c9c913f60a744f751a985aa0d228d3c2f5082d4696362917d084e11da45dc8df1175468e10790f091a3234435251a1819a0f640b9519f86723de28cec11f1d81466e2d5910ca33315d428848a1914222523fac8d70fea01228cbc4af232546561808416a237033488d518f8dfe463a8c8c8e510e146360f7828a868f0b541a3491589e224528c5c89b104f218c4135187a2fa11da8c2c6ff231545fe4f28730a2fb18b431586c4a2f709bc5985179a0e6418c246905ca0e7120c2409072a2ef050429347558b121d528b8c78d0aa945ae13b8b2aa2b71e1433451598e4e0d1a8abc4270d89453e1958416a2731584289513381d6018a42fc8c310bd43be12e825b1e19200e4318802a1cf048c03a4f578efe19a2412c8c31049228647388a089971bfc2654dbda20e144a543c4f10f0a2a1a5d7c4f1150f16142aa4a7180da02743b74a6d813a13f40894a618dfe1bec2ac4a498dfe1bec2a749c388c2116c4e0c5d10ccd1c2638486c49033230c40c47558f0a15523a4c7490eaa1b124dec46108b6174433149b78802104c18549b385b20b5c01149ab840e07724cec5711e3d21064598840930b26144ce85650ae2428a4cec985210e157484749858ace15f42b9907e894b108c866830b0882110c0f6846b0926008c25284c89307087c0778066918307a485f4557916623022a9c55708ce154a4bfc6fb07ae44e23c9c6fb0f2525c6393876692a71c64379879d0cba1dda0acc06d05aa05624a6c0eb0119252603f89458086201640288e50fe124562c3852a912300a403987fb11ce1fcc02147bf9006187c431871191221162202c49908560dde1198894868b01cc24c81b59006218c44d41a1864e02e20acc3d50689040e2398463020605640e181b70a5606840da8377080a049c0928ee2880b3ba40918fe686ef01b41bb41b5834244a40818159035606f40db81c3132625244c181b500de10143e584e3132d10164bb899308e601b42358555133a14ec7f483391ead06d64cd87990f7e253419683d1083106860818159038606dc0de8007002e1034202806f034229c44cb81af0dc202ea0d7c6f90e2106860d08103081a01bc2318159038611cc0db852b035606f40d7857300da001c00b8ee91eaa02e41ca824b13ea03e44d041af80da001c00b89b7149203e475d80b9072a092c50141a1820605640db81bd122905660818941034206ec0e081af02b22424482806d000e005c48a891d01f23aec05c8395036924560038017122906864a081a100de1ed44984915870602e2480c6f9175d23d646b87f48f7f29c44cb47158df21c521bbcf511d7604bc7aa433b8676260c1b0897e86770d8c1bb89f48343040c2069129128224740ac87bf03420cec1b0881384d6244219dc909081a0564239806d08d63d4419d815b127a3fa43e585548f7f24c44a0847308c614ac482850b06c63f9a19dc40d02b224c4894891d01f224140d9919082b344a448e806d037606bc482890906c603e47a8410388ea11ac0ac808f0676040c14683cd0f5b0a240fd86628207022423a846b0cd2040a19dc84b157e0cec4844159811e02240368f3d02b2056c7c9819d10960cee044806d1e7a3b3c48e833901f23e2c482839b036b092c4884159811201b4484817506761eb40ce8785020724541418f988113040c3df894102b202240bf839f036a10720acc1590f7e02240bf8901102606d647a808902fe1f1c0ce81b4920323d4081847308c636f44cd48f58f7e040c4a081590f7e02240bf87d310270cec48441598f7e0224081817f000e005c0ac88f5102606144a989411262161428e841d0732030247ac1590f7e022408188f502fe06744a0839f0f8e107247ac7bf0112040c89989409027) (ReplayFast.packedGroup 6 0x40ec81a827d25a102f692f80bca5b309dc11a52d78eae23da96aca6d250e48140358fe5254e3bda969ca6d250e48140358fe51dee497c12b80730ffa21d40128067002202ec05c84a90dde10bc17285a5064e186294ec6e325394b360b3889ca41f4854870406b810e01aa902cef714da4a1c9078fe501d64812907c447254e40a2902d28714da111c814848b24be37146e38087043a00940308011017202ec25486ef08560b9443882f1081e43649028149241d4a1e53680eb1dee40dc94392cca5a3123c0ad8082a58302e437780baa50f40dc53692c1010e01a42d692871ded4b3e2c5852aa5833bdc81b92c1259b3f94965c257259316b488652c78c52189c36252a784ee4a9c87052c5817202ec961c6ef05c94b0653680871dee40dc224803b004a03ac03085ad250f10b443c882b04964a1a95fd2b720754af621a82750b86199a95dc88111454ae625f8432a56f092c919c62124654ad68e386c50c5211da959c5a508594ac642888aca55f188442852ad83ae0112955c20100894aa631289c0a54713c427b90351ebe4a3e247928ea53b0c9c0d75251813e129a904d1a313061fc2061c4350a72438205ec1dd05b600260618009017929b677b8e7924be494481984af232e10ac092887110f63d7c86c880300e64824536921b206a1394247880f045e47da928cef724a24a8c94e51b984ae081c03991b900894a9e40391b7254b091403952a3a41639e4014925f1b8a371c951824b00e61fe43fe90d911ea21d4021842b01b612a43f080950176001c00591f92076189424a85d10b464a52951c5a5254310b443d88032531486611f8648a41305240b4921924114a7e106926523e6011294ed0371dee39e4014820d008a1fcc94dd1b72533092c039529789fe1b1294ac4790c8a4a4e3ae91b58e96471c8da86c4a5230f4c44e528d8c42203a93fd1b900e1494677b920b2052122c73c802f251a40ec312824b00e61fe486c887d21c210cc13a84bf24a249fa947c15b00fd4a3673c824b00e61fe486c91f8a4f32e94030525f9dee497c08d80770ffa21d493c528b8ea21b12944c4790eae191293cc42b095e49e2943c201043a077c2d69036a50b23b440391b700e94a0e3f092818ff201da93fc48b1cf200bc33385c3086949f63ef87dd0e421e5a1ebc3d70e5a1e5a8b3c5b722cd49ee938842ca4f305048195277a1ba47da8fcc49123f149d622d84690c9143968728236a4e7127c26452718b4a1922937c6250c91435e273851081e303c486b526d898a0362935c80300e149a6215926790fa21c2932c5ad0859498e0eb842ca4c303ac030525f84963bda441c53f1162220a92ec875245d26f63c289bca47b1d543c2923ca4b71e142a740d18616034406a8022a4b3436403f52579032202c03f520ba4163bda92ac08524a7434c11b524d8052493287ac49721e9494624b9034a49b096413b924d249f201c040524d906e187c13b8236a49747cc2165249864a0b92923c4e72483490411b5245a3a60182921c8710855490641f8710a47f04948cb523d88e2198a91dc5f5008948e6099921aa46f12bc2175235810e08741635233850608da918c66d0aa610de2e184bd086d48be257842aa45b13b4085522b90b623fa914c4a90175489e0999178a44b13f43aa52238f0a1f6a074c0e917494886276880e8b8b171421a521f8052010a536c12514da3d7a90ecf5f2437027408951e187fa47828d9c0eb236548662479034a42f12a42155215900e484e8db8072a42312fc543520fa4120874163806904ea111c04280352051482e90591d92071483613f8084a41740e43fe88752209270624a89c0a41339e4903c02900fd481604381c523c20182901c25f00e5480607280ed061547fe24a843ea3fb174c30851fb94e23d7a8fcc029050602028fbc029010145e604e80baa2e3174c0ff51598aaa430639683d7068d42fe13e90e081f7056c07d9073800201fa7abc5d108812e96109821906152a1e01a843293074364476c27721c123ae25e843291cf00a4472c27701011ac603686b091bf18b47ab48d7804a260a3aac4970ea9235624b917091831bd446048d384824492468c4e3174922ce37a90be8b931bd42e445c78dea171a382c6f10e091de637987788ef71bcc3bd477d8de61df23bbc6f30eed22ae1db90c0913b0b548ac4889a2f211fc839486f892e2a1a42dc86f10b52076437881c90c7237c44442ed91be0bb241fc863107d206e431881a901b218c406485191ce2142001c8e70005223e47688d0813323b404c488d91da23aa42bc8ed10ad218645988608fcb235c3f2488191ae2202407c8e5101d1f8647287e09117239445546a591aa1a92444c8d30d49127644e849c88b3223422c488791161162428c88908b1213e4478458901f221c22c42ed90a20bb23f1c84f05d90266407809880071f8c00147e98fd2000a3f2c7e500051f863f08002a3eb01b40ba50e1891643824b2c6f912c9254e1e38952a2d31bf48b4428f8df60a3a89ec6fd2279447637d911c8edf01b43b751118df6444288ac6f92229444e37c9112a2331be488c4ba98df22ea208ac06d022904460368110822f01b408b411980da0462222c42308891e3e37d878e869b0b541a6434b85aa0d2a3cbc6fb0f2d1e4637d8790822701b408944a7884a129a389c6f90e25))) (q (q (ReplayFast.packedGroup 6 0x31a42fa85f919cd31a663685f318d14ede44a933ea76b05242a853b3a21214429d8c4af0a1d4ebe273848110a14eb63fe91b710ea225421584990952156c294452f806a10d2294c52908be14ba9d5c571093136f66de8458a7531dcc2a053a788120b129d2c1370edd4e8e27e81690aa120fe078927884730ce4388883f04714e86076840f039d4e7e21588a50a214e76075802507fa102420792c523a6026c93c539b81de0b7c05c5399890a12629cbc565080949e60439278a72b200403953938c3e08ea9c8c02f08654e3e2b884af08092ea609280708e4b0c54392464f8c1a2ea2323c64708c2193a9c6c7210a8a44729c5c4fd022944de2a2911d0d76430a0fac023136607d41854725842244dc1f947238e461c9423b5389878e1dda9c3c27904713716223803b1b894e163ee87db0dba2ea29c1c71d1b814e0638c8776a6ff0da416e537d8f420ef41f7537b87760fba1a4c10f06914de6312864aa273139c89c537782b613bc98e807ea6eb13c424b8476a6e74d0c87050cf8f0a433a9b8c857105d1e5e1ee8796a6df129c989536d894e4b1a81cc625207211da976d2ed24354dae2388648a6d311c429353678e0a45541f653658b0a496a9b1d34309314d662bf848509324d6444b5361812a02fa9afd35726bb06d499f535b9cf201ca9acc8f5250d4d5e0958070a6ab472c99ed33d0931496e24b925aa4b349643f85353847e01ca9a8c49925374a6c44a534f826605a490d534d8df21842941c24b25054d2e3ab858b0a564d262388644a68f46dc9a3889509314d1e01787f90ffa21f447a804309b210ca9a2c41505914d06242934109314d0e406889aa683224c86c9206a67f15e424c533d8fee226a821d05520ae412c8218785092e13c42a7533b800602643f153398496434299bc7570a494cd644e8118a66720043fc882b10fa10d42f785e703bd4cc64408896a65f06d403848a191421452996c1b500e54cae2c2852aa30f108c8c353298baa0c2a993c49308814c9686c930aa64713f40bd5321846610aa98fc6250cd14c764068710a6371bb41725317a62e10b297bc4af25ed4c6639391a8a613203c9845317a1fa077a98ac5a524dd4abe24492aea6274b1c32453118b3a07d40e9530f8b6210ba986c4ed23314c2e01a848b00fd4c2644f9198a60f080416153058fe64c0e2d8823308594c064068fe4a5ff187c4285187892a461a97ec27d01054bee30f8236a5f3045c96e8112a5ef4bdc21550f9892243e297bc8a520654bd61898704a5e70a0c8704835906a10b2978c52b0a4e1b9c39186c4a5df0f8416352ed87aa045a87bc28321ee48ca975c88d0e794b861419254a5b708fc141923321a64382969c4d1086546662579198a57f07dc2d081d2a547035c26651c5842e4712905c48d101d46c63f38076a1af12dc963503b89aa0652819c56321ad40a609d809d022d1cbe23b81170e5e0d1a7cfd1b700e13bde04f84c1094d1fee31082368b8b12242e2406b9dee01ac7cf87fb20663d7e09591969cf300a48d84dc781de474a3fdc06b1f3e3bdc73c90290846482c23c87fb023a3d7c03684f71b8e02f4970903b05064adc81bd0d301051fee9058e7920521fec77b807110021fe43fe87eb21b221d46e392a3004e40da951c47908464a8c03f92e1001e40de81b842c817b108c05e50378b5a40dc6e292bea3f70654412880a9b8f01ac7cf814b1b8e47ea8bcc13b22f1487601f830a9fcb123c0a9807e9cf33bdc7f28e79091600d490e806b1f3e40d47af84f708f210ac254852d0e96486c04e811707aa0d1a90ed21d10e140e621392949fcb3bdc7f29038a06b00d4245814b023a3d5e03f90db00e139e60358f9f091600d47ab47fb80d63e7c77b87fb207211e481a842325a64b6c0148e79088e40dc973811d1ebe01b427b809d23f64b8490d811707aa22741a3852d0c5212a423b842b092a21c481d90d90506020a974c4790eba12e429652e780e21ff4972c87524c94b8e31290f580da43d28fdc06b1f3e05240a591faa5b74b4c21187fb207211e40358f9f25b601c408e8f5f00da13dc04e921b022e05241ea92e100fe201c119842b0952227429652e188fa124423b862520754b6e0358f9f0ffa23d443a842d0b5a40dc22391af1cf14b4e0358f9f023601c43fe88f510ea10b42d69037088e4b4a81acef70ff640e423c806b1f3e40a4245803525b640d440391b7046601c4215811d09523d7c96fc4f724360274296811725bb0f5444e5251a4a21b1296dd029006a122c77b806b1f3e3d5e08d8f56a1e3083487847fb9fca40a43fd80291cf2111c90290368ff701ac7f290291f3e481481b84471cf2037c3fd52d5864a03ca969ce79250f037c90f525f8b5647b63f380709fcb122c01a8fe523da40d290ed0d920694816129919aa06b01ac7cf92a300fe05240a5921c9eaf3d5c0384fe5823600d4245806b1f3e094c03a8f578ff2436403f814b1b8f04ec7af4dc5892a3d5a536c27721bd02f631291ee80d729b40758a6d00d600ec96a902880d73bdc5369287240a01ac7f2825700e61ff443a80bd245e40ca05eca6d004a3bdc9059287240a01ac7f292d304ae01cc3fc90d9100220ac10f820124be37146e3847925aa40a421180bd097212dc17292c70172005c04e809b1ebe40d421f847709e2132281ac4950926) (ReplayFast.packedGroup 6 0x23aa5bc3b729661e6449a94b7156652e45658357297609bc1d08a2f061e52f636a82dca9770a5415d83ed062a277aa5cc3a70a4252e2a5bc3e12966156c3ed83a704e1529e49a8799159e523c47f914311f2215c1f094b7132a06e455987db074e529aa5bc17f076e0d54a5b54b38f3224d423a846300da1914324875922461d5c52694b3158e52a43e187cf14ca2b3c55983b7297205fca53899506aa523c47c88ff10ae450ca5bd38307de03e418b89b9034a25a2a47c71d076e523c3bb8a1b0ca20ac414654a782fe01b48918a4d0e3a0edc49a81b1033e25a44dc83170a761de447f9143294e0fbaa59c06d08ea118c3228759224629343ab86490f3224d4a5b8a65297252ec4ca81b9036252caa5dd4b902fe0edc18c835507de21a4432884711ba2154a5d8dc10d3e0b743828a2f0bf2518c4ef54bb926a03e44dc81ad034a52caa5cc06d028e26541aa91baa96f11d423186450c9224d415e87d3011e2acc49a81bd296152d60e181bd29672acca58c4e312d152be436873ca95b0c84a55c6e905c952a63e8832d11ed529e1a88a2f28ce2b1c1a88355145e265405680b7294b25a42708a92a93f26b4a4f54a38a421652a50c369149a51fc565549f819a03caa4ec22d140d526e31c87b70e81526676882531f4d1c564348865108e20c440882dd042251cc36785e50f321c545635497849652561268edca34301b48d0549389ba2b1aa48c8112701523e32e87ab0e3a4e22a46c84705b9522e0368e2b067238c2a2fc06d28bd522638d8dc0a90f1c643bc5485a24a09b4503548382b6413aa40c16b02da49e2a3fc06d0722448a9bdc8110eed28ee41e937a944728ec511836914a951f647f808f22860a541f6547b8a6251caa3cc88d11b540de2489037246500c60188868a8ef161c0e4407980f21f82a3ac75b0a5551ce38e8778a2a301b41d2947295b7454456d54738a42051a93fc02924fe0112a38c799253a29a2a37c275058151b62d291ec80671b8ca344031806200cc176546b879e106a93bc7f921b220043f59276a8d30c9c3895467864e1b8c172546589164af2a31c47508c60c8c13882e50dda1ba4322546184ea0b1aa2cc75704dd2aee1c19128951f516455d850d151d517e1e989e4a8bb1d8c325545b848a09dc04180f904694a161229284a8b35164284850b153951664c585071335515e211842527f924c64998931004551563e188f6a8a71b842dd54518f1205b42aa48b5901a22d2a27c39b08395136543889291cf224c86c88e68ec31d84362540980565022a25c52b0a4e11dc3b0874f096e455a9ddc48f27755126362917d084e4dd29c3c621270d511e01d8064a88b224ca21d0d925e551062378022a87f052406d81c891d723ac2ac543d813a48e427f876f28774b0425d80baa87300ec22054378b36176aa1ac4ed0296042aa19c283168d50c609f81ce8213059c0e2407d8296065c4118821102a4364041807d08a60004084542f81420594089542d8136039c05f542ba21201d29b5c45f26d550a616783c110a52a1e2458a868e57189423c93750e5611da95ec03521b221f495e8080a84f187c1288339284b213ca11c7eb2725155e88288790fd6155c2d8824d0c3e43fc9c9863d05b60cd439983b0a603484401a93011109508627681210211507e2be8498950f21f486c8035150e01fc9dac4bd276950763fe88f5283700a426f8042a53f00a494f5419805e10d2a0bc2070089230e08d88c2914b10ac452850ea82b04ac935c51324d622a2451c8a3282721d421454118eb2191a99bc4f10b0a4cda9d9d3b300e9487601e921ca81f03ec3fc540d824603eaa05c57d26795026016884c8017007400580bea80f208c8db940584c201d20cac0710ffe20940a58194a65b126411f932ca3df108c8f75403805212144a45401823a01c29ffc32b08354ff606784caa7f70c0417880f2a7f3462c0cc438183ae07641c0533d8052121499e8042a7ef2c0426e8afca21f443c11a53f58afe10129f9c2bd08394fc623f93ef8afe12629f6c56d09314fae2458a86a7d31a0485e53e78ab64e623fac7f50ff94eee0ad9206a64f09840394c85828a00223b2c51d0dce1d92641c4cb264e13225eacc83190a2f541a88bd8990b320c1aa835b190931ae9dd8c6d0bda31aa92cc02924b201129f2c48127c7159424c4c878ba20a243334c8397ae320c1b38c86a7ab0b5416993d4a7974f8c87ed0fd27954f8e9f0825304a23b8a9f0d3cd1ddd4f7e74081231ca147063a991c0a7bb03340be524ba496010a9edc485010125162428029128a02029ecc14327af1d6c29453d5828610343ad83aca1fb097c9e640fba1aa436424780fa83c743f40f153d38b6a471a66ec565097e33729e8c5cb0ccd4f3e2eb8444a79b095c1308feca797096412a8efea79316c47984ce18ea61bac2944cdf805201f25d0c71927021cfc44688f8853b0ee414e81e70e492e7e5cf8cdf1742135c5d14cdf89b613646704b9f99ba2e7c2718cdea78f121404153c5806a122c04253c386ee10a29e0c25f23114bd636792f4a77f237446353bd90aa23a29ddc5f90bde33a29dcc47108ce33fe37e86fb0cc533c6014804499db09fc8704ceb8c021c4a5d3d0d921c123465d388d119d6136426a8cf099d733b426f8cfe91a3138446884db19d537868708de098d3)) (q (ReplayFast.packedGroup 6 0x1c84552876509a62a4a055c0cb012e4a740558acb11ee0cc40d640ab88c611d406586490156281c04b893508d618e414b83ef13be0afc15a860314ca286c56186670f6e196485e43ef8196025c94e89f0852f032c04b929d222e06b2055c0cb08ea118c32480ab158e0fbc53280cb140e025c49a829715762934a5a90e328d10a5e0558ac707de299404b8935052e286ca5a90e2852f032c50393cb07de299449a8297073e023c0038017037a02e214bc3ef14ca52140658a07052e277c1948a2f27960d3c0558ac7012e24d4036864f070e0f2c1a6841f0e2e070c423464f8196281c1168a4c81570fbc53280cb140e025c49a94a9065a4a7408181af0d524f2c055806d21c60f340db834d07610fbe0658a07054e5212065c0cb04da0fbc23a84630c890fbe3278a650d3a2b1c18c80cb012e24d4a3f8a4d07de09ac1d18a2f0f7a1b3c03782a1143607bc8ba82890bca0f6c3828acf11b22044a47469d8196025c0038017253a09ac34e8965074e02e234ec0cb08ea118c7f8464f8196025c23a84630e2a193c56394a9065a06bc370869d11ff1914137469d800e005c1cd80c08c9f1c54517864f019624d434e839d070a0e6c5658a4d0e36211c435c1c3011d211e4ca8acb0d9e0c4c55987b10a161fa639f948d11dd1a7604b869d12691c5604b8935253a0e54563869da96a4fca327c0cb012e24d41a7864f14ca4fcc03d9129038606f44ca8a4d156625a41ad8a2f253a51ea327c34f0196025c3278a2f253a518c56383ef87de277a327c35129410fbe15487bd00dd032e04b8935057a29940658acb28fe29341f7835106aa28bc4ca929d015a02dca528ac687df24d415e8a650562286c15d89df062a0a5432783ef158e17e43de869d0c5e09c21f7c64f01962b2c49a82bd14ca0aec4ef83150562286c14a80970dba1c342f282710c5e1a743d583ef159d1a761dc83ed10d60a0c46486988c9f032c5658935057a29941588a1b07720aec4ef8295012e001c00b83a3074e28bc2588ac712ca02e2258c3150bf21b3c3de936687df025c23a846b0dba23dc38682f1051e199c3008a7c819724d415e8a650562286c1dc82bb13be0c5414a80970f6e032c1f68869108e2374a5f8ac7253a1a72065c47508c61ccc32283ee812f24d43cc94b3012e29344258acf019651fc565826d057a0ac45328a1b077a254c47f914329760fbe1a78270853319d439e41599dc6094c7f640cb812e2934065912914ca281ca2f8a1b053201b48918acb06da05644c0884b159e1e641f78a2f061e0fb4432881112a50fbe04b8a4d00da032c1a586a913ca0bc417240cb940e025c526884b159e52cc3cc8935069e032c14a840b14ca0ef41f7916f159612c44ef831507da219440893810ca2193c1e982930cae07ec561464f87de24d4a5980cb0816281c16084b1812e29348b78acb10962b3ca59893508ea11ac15a8669143618e432e824b1e6d0fbe04b8a4d10962b3c49a94b30196102c53283bd052a0d3c3cc8a2f061e0fb44348865108e20440d682b5143619749c4869f05b906b64f889de8197281ca4280cb13be0a8c532819f881a023a065ca07290a0a9c532916501570a6c50d4097812e2994a59893501560af413640ab812e2994a598935140e02ac065840b011d032e50393cb293a0adc50d40ab882a10349e54097866a52cc49a806d07c2025c50383530156032c1f78969033e06e40d68995075226e407c824b1d79067e517830f140e0d4c1db8799033e061c4dc947d157d0fbe0658097015624d40df89f113be016404540cb812e281c1a980ab1566032c1db8a2f061e1e640bf83ef10d2211c16e86c70d9e27c456389df0c9e29f20d8c6e10c9d032e0558a2f012e281ca598799033e062c0c989b9019625a20cfd497140d032e1878353076e24d403691f5135a14c48d0949f019a286c020805902e60a644ef83dd1156079c38a8ace8157025c5038353076e0f8419a94b30f3224d403687e913be0c5415183ed10ca219c42a8811111a12c455980ab1372067c8fa853128e62b3c46783dd154a05cc26c80cb12d1067e1698475003206940cf896909c6137c26c8ac714fa2a4c55286f9064e1b8ca338ceb093e0ebc2d1874881572acc1a983b707c24544a048995036202ac4b4946728f7138c563540982922acc08d80f903924e0c6e08acf0e3602d45658a930f86524a8a8cab303160d4c03694990156265407c8eb904ca3d2a055cab306a61e641d28acb0e3602aca3d44b186a60edc3cc9409157e26e407c899503724544565871b0c72526c39e84b128f702dc5494abf835a2afc8fa947b159d50269c194091b811fa604b87e9140e24d404682b528d308b450d5409959e1c6c3e28aca8fd324d402e8a7c812f52cc13889352966529ca5894b710ca21541db8869108e2374a5c8acb0e363704433888d059e1e64136829505760ac44ef8a1b062a079ca5f8ac70f922acc0558a930dc2025c2f294690d3b52f451740979062211c11f821129821a7436a82ed2812078404b882b0fd1530639f850b132a0e8416e8a2ea97f1b242fc8704a9731e643e18ac704e20e8c51792f50bf2277c15d826ca9630d5c1a88355159628bc4ca87c50f8602b455994b1158d52de1db8799297609b2a53c3b70f3224d4567948f11f223fc4229143294e52dc4ca83552976) (q (ReplayFast.packedGroup 6 0x117c238864aa87b3ea40978fcaa877127c25d498f931e01daa1ac48308fe3a3aa16c409082a01e282cc40f04360b227eac26920b115de2af85771fa950762d69316a8131bf422253ef8892019295ac479256940ce0959032a7db11e432284710a49455e22d9156a7b3413c75e53cf89de203a905c4e70c42482a2e2c02f0b894f2e27684e71ee14ede277814d02154e6e16982d507614e0e16c82d5022d428e2b6858321454df62579188a6ef140494b536789024e3a9a9c483271d4d3e2288440a69b1aa435c85bca697164c29553158dfe035c18553078dfa4d32980c24f00f14b7e08e91eca59b11e43b181431229497637285bc8987497441c40d381a6130a084c087021103a604380e892d31e844b452b9826650f24c0d15d130112c615484b0a06f0a0c81b52ad89164c02948c47f267d49b623c934aa47b125c91e5227824250d2547c11b151d48962c49450a4331ebca5f521189164842873c26721cd0b46012939a807b00f4936409985a20262335c3cf0cd51c562f38714a4270094a16452f891614ba8fac3c328e5477624a93cea377162c9ec51a187864e0a460c169244917ae2f588c0a3230e64a5651758f9e25928b7c0cf2309455e234864aa2671d8c23c82690c9541663b1864697372e645b587b31735415e23c945ca0a7021c20482c8a09f0ddc21649df8506277a823c4470bc64a74308503d819a05ea7cfc22f25a13c0e242857d0809389627b81370a55387e44a8e178afe4e626ffc7631f3d373e3fc888b0a8136de12592408987033c261943a9b3b04cc0b389b9079607226c1c871245d0426012897101d604cc07491e1021134de01280eb244d2eb65d686629a27059c1fe81ca85970b2c6f74a718b3617fc86248c38b0e149a1bcc485271d0b2e165824b1ad10b2e6b49213112a0b2c70f91df1ad10b2e6b482cf0596186c1bc823a8597121416588c30c9612642b8857d1bfe1d5c71248c388f24e3c6ff437b8856230c03842cb859634dc0148d69047e01cc16887e10ff10b3609d8a70859735a411f9395207a36dc6c18e1f059637fc23c8d691a26373c11f82cf059a20ac3f5886103c208ec11a85a50c3609d41bd85ad1c2d0dee16782cd0c8a1ccc1bd837f07c204a491a8d9c9b0708fc1668d83100220ac2d881e09b074d4c6b44d13a07a36dc6b4823f059e09a470f939306f31fac9ca42cba07a36dc6b48d1305960de408d812f025604946e78d9d1b06021c20480eb004a02740e2939b1e0605945d2924486f340f46db8d69047e0b3c1668077100246dc41587eb10c222540ee8201208e387c1348dcf06f208ec11a83e108aa09d416380871bde4cfc6ce50478fd608fc167939293570b344d5503d847e40f43f58801254a35a281ec2cf25b140c601780429f5711fca0c4f9f89ee04f42964f03826a0cfc0b3811081d33c0c03180e900c93c0e01c803701e22e940344e8582d213f409a811292e30094899407980f240f2199c333035d01e678192990ffa21d421584a912e23eac7cf8895090a12642ad807920b219cc82b85710aca411c8278479232101e67cf8895090a12643fe8875085a10ac03c8e8510fe16b48298dc5206200d49695151912a3da2894c26b24dd3e7e8db92991e053da624293aa92e325c48238f9f1ed222527cfc971145e411a7b4cf0302563e7a4b8c0791d0a0094781912920ae121403c8e850d0a19cc82990591b8a40c481a82531ed201cc8c484f70276027425493ad022e03043748970a2533c0c23c9129112a46dc11980710856046c08e84a925be3da2894d12920b2120c9f75129890a4fbc23c8f03112a08cc8db8073085a08fc98a51178d0201aa871c49308ed374e24293b680f301e47814a9389324bfc44a407980f240f250dc02923b918c6053802280f301e444a8233085a46dc039889711ea00a49564079805201e45498f69090a126491f855b208e18c482784f114361ff447a88750086374626f842a943716946e98dd100e201cc08d823f0c6e415c23c92e90a4e12dc98946318b4a14c49bb8a1b0c3618c44039057236e11e490c8072a17b49743fe4a93952601e27f8c4810abe1262549c09d15263eac09985a5090a12647f8823f0c6e415c323936b24364b3408b4ff180e650748c44ab38952462203cc07927ca413a03cc42d10f6200c5498fab00f22acc8234079885a47b44388a931f5613c49a78f6921b212148fb807f01ee01e275ec48127d933ae0148fe4959f097c8cd4acb884a455a563c68d00d52b0e370870c957f09d49834abb8cce19941ee862d0a961e4a559cf0300e204947b48aa589fa4d3a549d35900d529f6276812527652996438887b21b21fdc040829f008927c61038241005227c2526c09d023128be242933e9437413ca418a07891e01fa4f8c0450fe243643f9883714d9277e0a990368cd7069c9ff439187224a42332c66b08d219924dcc09d0221265624392b893031e544bf83d1075d25a638c94af26f924d638d873e908f1b4438d86350e791b6636c82dc8f5b01b43b2d1ad23751c560f5865911651a76239846b033a069c2aa464f8d9617dc1f7c31d0e090a5e1ec8292835b11d423580cb8f5a0a32055c0d702f9025e0658a07012e11d423180ab0c92092c1268f388157032c23a84630c9202ac56380970f7a1ebc3dd87a314ca2b2c5598acf271a) (ReplayFast.packedGroup 6 0xe8caa051bd8ffa21d421691b7112a23d43fc91df023616946788201095221f486c802909be13549cc93eb20c21f84b00807f19be57a42488275081210548de9096ac03052407b9600ac0b2254a0f4e799cf201c2358c6b12435580e39b8514ac030b347ba55ff99fe577aa36c11b28d957f604e95fb826602e2afcc5bd24dd4dbe9b5936eabef12bc84055f5823a56b403855f3888e10faaf8c011007200dc1ec82d106150dde1bb9398abdf01848f082c8929321ec3fb91ae830b06140c78948abdb19f403c4abf90e221ec86c87f7157d57ae90f8485273201fc06d855b2a9d19363b184790c992afe6788abf23ed558e24293990106156cab146b58d6a12ea8b6d16d1cb957a60148cdf008a579e13a82010581579686c95e39126507a9d4c49109de056c9d455c1a1b257026e3c02500ca371c03455e1895e416aaecc2532bb1577e18595bb058e57761e88668abb74bbc7a155d98c3a55c2aebc30b082213043c486c52bab1d1c3ed55d389a24faaae8c2710585573e245849725795736a338610ab770a14add55cb89161262ae4c1392435571e37e86f90c2d571620582c8ab87039c92255c1859a052498555bf885a56f643a88971c2d56ee143830aab7328bc0dac1b526ad56de87086590a5d56d62578e5cab6708340ef55b1982a18d4608548f91ee06bc370852ca5bb0b3481492dd291d54861699520ab3f567c4034e619cc256be03995ada36e387a0c4c189273156ae2578e88ab53094cacb55a788164a72ad2c3392725568e3e7929cab43102c160559f84664acaacec48504a62244acdd1892b33137c1a24181890a22544498897236e436447a8071240e060490f55978afe0d12acad1af1f81564e20a9234ab2304bc0918f6eab1f482c09792809a43346c8878d20ab1b482c6c1558b8e660eaaa30c5b10c7934be3f5882b0b625182696cd2f1a5a0c2aac4d21d098a11124a4c0291291473637d8664881f03ac01281cf081e0ae48e692c4ab0f12bc7495585859a3dda8dec4950ba2270c308866708e218b48de852caabf557c84251d182824742977c12325dd560e039848525a700d43fc8345231221f49695461a97251840ef52ef80ee2004430910f067209d4977837ca0b34b141389058ab031694886557f8df21bec3ee556d882a55b2abed57d039d55eeabd8528a25b475c896555180e600a43fc87fd21b223d4021804501b60804aa8557d819a072aabdd4530fbd55e61b48b2caaeb021caba5577aa2e48d2abac447007625c2ab9c87d242155c614190e5a1ca01caab7d37702314bee03988010fd64beaab6c58b23c555ae404956991024842ab3c89d21821f6aab2c6130b8614baab1c1490395511e2239446aac34df4749555f895e5576097898eaab71e5c0e45559aaa61b9430c5557895e4212aaac2870f0e1992aa9c6190c2e166c2df5551839a0b1c0a4827519bd553e0a481c8a21f0ce4091910f25010dee8db823306f551861009460aa9b07e40fa5493823a0534a49554b895e3a9aaa4c5250a5612a408d898eaa8f13dc09e852aa91f04eca4755458a3a0eb2aa1c5a50fcd55062c3952e8feb081c3fa92a4aa7f1f9c952503b89a240eaa9ec5b11f7d520e3ad9482aa7712042b29539848a0d12a9bc4812a6b15941a24fa7824604747d353d7828a4f5a08ac137022954ce2068135039154c61e58389113954be0a08528aa5b0c84598552b853e2caaa94c6e50b7d549e3dc8776aa4b3ebc2c1906eaa470ce4091810aaa430c84185551f813e12ea46ac58709e223529c3c339270d54764db81ceaa37132c2ac55198d0242caa8bc275297554563429016932b4cc44ca55138dfe1bec2a9551184f21884920550f912a3fc2a86c5ad04824c5a147c7c7051d542e3ad87deaa1307bc11148bfa956002231ec42d117e18f2a83cf752a0b052416655038dd612eaa80c5b104b2081c98b479587a21e52a7fc673203553f63398ffca8931d1c3a99448a9f74e3c7fa54f9a332114c9c754f7829a53d62778540a6ab15fc23f9354a9e7176422254f1823e4ede19c93b6a9df2254119842b112e23d4449887d08fe4e4426a9030a9db08cc91754eb88fe4e3a995c4f1265553a62e88444a9cf12bc75154e58d023c3a447c88f117217aa990c89509524c82a71c6870cea424aa70d49910f1537e33a8f1aa9b73714a6d54dda20e4c32a6dc6871e2d5366882949b10f1535e1e7839b082d53563c285850fb9534e16c82d3017d534680f86792045533e01280e7013602ea642c0ef05be3212a66c37724c9532e9c78f22a9930b3476454c780b64b02a62c2752971530e09c8116a983033418554bf81ce026c06c54bba20a21e43f594b98c3e093411b54b78d0a3bb46e294a6a96b1a143399020a96713b4a1354b18d021a4c85c54ad895e3f1a994c44711ae4ca422054a78ce63bc2a52c6851dd9527ea4f94a18d023cda1e9c3d30515527e3468dc5293b1a4c798549b8b62526612c861f0fd620ac0ef829f046d525e27681210a211dbe06680a10edd524e1f5856f032d523e27b852ca91b0534277853e822b13dc08a4a4d89fa2932a42d2f108ed520e09e8528a8ff0f3c20b547d8252065a814c4f7205151ee2bd947387d2065a8d6d383022e028c9634f3fa35a3cfaa34c129025e3ee2a2fca4d028d1136211844d124d517620483b2a8a3))))) (q (q (q (ReplayFast.packedGroup 6 0x46749db440f9f5a54dc7d843df88f21894322874b0eae1d74a6984f1092e199c81c86690b86172c00b801b0a5e10fc36280bf0a42129ca3888cf125a3eda10dc0730ff221f48c484a90ffa06a401a852f0b861844a3380bf012a1f920d4cd9920c656bc7da40ed9faa11e410e864724ea1924937847508de189c07686130c32431ca5482c081db1d5c3ae9307004a016ca6992b5013e02fca5582f3208d029623c821d004a108c223803b0c26186403388d70b9a17548c481d309524b5c9f6864501da11d405241a5810e103a076d1d122ea3f22072c2f105250016018824b03520014076956101da462403987fd10ea10b42d288f519e208043fc887d21b200a40d291f901ca5652076c485068a46241bf857f2b6900160d48031049600148c480ed2b0d085601491f700fe079c1e2884c81db462403987f90ffa23d443a842d0b4a33c4100887d01da069622595652bc103b603987f921b247e4aab80e58c4a270413a9276800b06a4018824b2b060dfc21c800500e61ff443a842d0b4a191c24283450ab646dc44a87f921b24624ad583df082a55fc3ef87db0e161c1c86081a50c8a03b413a82b1055a020cab181490266073428c8d2101ca44b20d2c4710c4a146409991ac81db117c4e18519013a04cc08b40058872001403987fd10ea10b42d29189090a0d142ad91b7112a1fe486c95ab07be1054abf80ed043618fc0d28519013a04cc68986292ac655f42728275101e0b1c32a8d391a0106962e8849527be198c385945481db105422f8643117e0b12002c43900e61ff443a842d0b4a462424283450ab608541ef87510e8a1054abf84a92b56086c31f82b11382146404e8aa5026618a423384ff000a47446ce927c800b04cc552809d01da069486182e50222030416a80050d8a1734222421ba6d649bc28c809d026618a210ac64308be56ac1ef8415117e0b044e182150436146404e81330d6114661bc851905063a9245fc0730ff2436424282750106052491c83790a33392c8878e7a887301cc3fe8875085a16948c48485068a46f41efc57d2a9506a6018824b0352022cac0954329ce0f7c035919d00e620043fc87fd0fd6436486a88f50872392472d81078672052cab89073020d10e623c889119e210e4322862501be47e47e0443984022244035873301be576a1efc485068a46242ad84a927da1d5c242834506fe15fc2be8e668353092cac08141049600c4aa1847929ce575c03580730ff21ff486c8875085612a421c8215043634d45ea82ad05720f7c29688bf01b622446928d2703510f7e03987f921aa11e423884e50c8a1464aa881cb1c920524a9141a988f2550c03987fd10ea10ac25488c30ff2222c0a085270a5a156c89188bf01b648040d4889107be3a547248771091e056ca7a4bd5a9ce11e40a0936b0c8e149c89188bf295607045ea4439a60e05048ea86110c32112c2e685d1087610e4af4925108e611c494a525188f24ba4296874b24a157a669291f91be14dbe989809f26dd575e018814124da092c23c91890952230caccc485068a4624a9b84df0afa2244757557188aa08eaaa1c0732a863f52aa7c025299e030416c830aaa7b08741349052881f050401280eb043a018400880b905a6307c25b84b908f24c1c7ea95ef258e103c28e8644a857120cacb48c389e205044615139825e50ac89c5507827e10240e751398e6e44e2a73c47920520b341ea94e68c53044c08b81670c51539e7ea8629868e22743148644a7bf174424a8667055a18429a3c47f268d47560a0926d08f2474407689652692523a8e8c00928ce4a748dec26928213f263228d9b88e214b269ac1411faa11e415d936b0c8e149ca5581bf001110fea6980bb002e027c94a92b508e24ba2018c24b006210fc8ef9091087e477c24283792a6e56bc1a29189214a42bc7eb855b09be13742549541010e03ac57494a923c534c62d291d4887f34d421f8d3523be56bc03987f921b234c48308dc5212e366631095709a6b00948c4821d23be12bc8418073090a56bc3fc83451f9221f4268808727d6511c835443f887e4622698d0352a0e4c2a21fc21d0952307c01291df1b323efc6cd8073090a1fe43fe9537068a21f443a8fd10ab615f4268842d1fbe4fac2d28fb3088e00ec24984410c32019c46b843f0b9a175438380e72bad307e012808723a100c612591df00623ac4848837fa312224424295988063092c8ef803106fe3a64ad78e6286ff224403987fd236e462443a8895085a037c26f93992a7900c68ef8c1f1d324624a738073028212149d68733231212a41a2855b23d20a548ef91bd0ffa21d421687f921b22004430882b1a6a34c40bf857d2a6e3ad4755841523761d1c55284f11d0248948d4803103ba0b6c1388bd4806307641c0837f053a0edc18a83f3006202028dec485068a46242848ea3095215f4a9b8eb51d5646ec55293de983f477c44880730ffa46dc8c488f510ea225467891bd2a9e1ff443a842d0b4a080425491b7112a1fe443e80db0282002425484e109be13549cc93eb20c2307ca3391bb2539307e30886190876307a8dec0730ffa21d44489189236e22548ef91bd2a9f48bc26f9399210546f625480db023600248db88950ff2436401491df237a57a42429399275a01fc2ad91912a9d57a686c87e12c0201fc247908b04e2) (ReplayFast.packedGroup 6 0x35de6bb80529b0f4a7c0024d778d62350a5a9c23f16a301cc3fe887515d349940024ae58ec64e6a4d9c4790179066ea6e87fe80a7066c6d6848100a62d442ad8d871a8e0d140ed93d88337361c0cd8dab090a4d7c6a346b7884600eca34419b96a20be417782d305b2161420f8dbf1366066c06d80251c4602e20cdcb510ab6361c16a90291aee1adc6d083e9023e351c0cd8823236e474235bc2fb05f20bbc35b82d505a60514aa2954e93670bbc5a885850d5e06bc6df82f9083e361c17e8d1f01e6037c0498ae50f7a2ba2029c0531b7e0be4177841f05a6023c4d94b4f827a51c2586c47f09324c9444949b3969a0b4c35782ef035e1ef45a94053811e2c32026c04d00a626ca586cb510d5e1b0c1698b0d1b5612ec2578b4e961b0b542c290291b5a361c17c82fd05a635dc0bb814d16192d466c3808f16a215fc17c82ef082e351c6c39459073653d2a2ccafd025604746d594711aed2d466c38d47011e51646d094ad298636ac2bc812b15fa2d445c583a729eb092c59c4b5185a62d4418782d516b253d43db88aaa9eb1b5489d54c39b0e023ca2c8da105aa0b4c2bf94c30e6605141d654c397161d6c3b18dbf0d1236caa56c57f16c551666c3808f05aa0b4c1a794ad16aa2d345b1835906ba160c2bc8b3116d236fca2c8daaa95b361c047857f05aa0b4c5ac835116a12bce16a82d315ea2bcc1a88af6a8e313dc9c15469804a26ca69ccd1f0d0234e2a10c24f2b1d4fb623c93130eba191a9efc4110fb90d0604e8341298548ee096923aa7a71f7c3ed870b0f120c2a201c403035d4ede208858523821b143c095d4a6e31bb43625361a10e158c8475109a80a442428a52bd90e219f421692bd1dc14d263398e3ca5e716dc9e952ef849208da96bc4670a5946fe2d285c3237d4af62d291bca56b1d5c9f652838816542a730c4791cc149f62d293eca4eb1d5c3235251866a0462923c09d298548ee39c8514a3ab19e476d4543a5364f92244c4890ee6159c25f8542a3a3048ca024db78c4236da8d6c9f303b22822266c0cf099945de12895a4a2db21c49324d419a8234fc185512d884e1174237864b24ba1922851c2491de920d61248d4a8ff720d43fd50738c42491a823c48309023cb2819c68f1e753f2677e811f1db53ed632586470c4e16f20f1d2650b5a078a711c51f017d38867108e2306153e9e20a858b039d103e119840e9f3b12bc8194f65a63652ac323476189e211e42c287609e7f09a4ae241b5836a4a42005c5bd0dda1bac0054e678232044c09a83469cc31d8caa347618eae5522264c54709911d3e3a787609b3b15e48514d358af641fa693d371042134861278e58813f12dc04f80ba9a2745b4095811d1c952fee23c917697ab201c404823311ea48ec21649658dd612ec35f85bc8217042c22b823a925b0fa42c08196917f3e9c7b281291e951ac6002865584964b22321c42b0c7f12a460f4629a646045a28cc68f00f113fe0b3833f022910fe0a5907328410dde1bb9264881f10b42d2864685931214a0f41a983ea07e418541a58eae162c9f641078582039617980e481db11e4323945128da14aa052c24f00d500c6014887110f621d486c87f7112e57aa002c24b00620014052958101da462408395f7231256bca56410781da3f54a73807310021fe43f590d921aa06947de806b1ee604a408341a5a31212a424283450ab64fb43ab848500e646dc44a95af283e3f6a076c0ed231257dc0758025090a560c1a283790ab6021c834857d0aca366401d90a9213a429c03084150f0a4e12076cab302823f5423c80eb183e002410c82e529564d2497440a584965604002824b014a01cc3fe887501da12141bf83450ae23a82076d22f21010296002824b006202940768e9726b63ef2076c37f1cc102968c484a902823f5423c88c300e61fe4a73926d2b324224035940d1ee50016002803104960294ac080ed03520b2421f840f00d651a403b87f9043a069443e852f0b86184486c848b21c209d416394a925e6557c31292bd08b6191221fc2c9035203b410e802500e646243fc84a910fa103caf0852f0b86184c308805b23a2051c04e8439a8ce02fa207d58306f256bc7d742c9835203b410e8269237a191c03991890ff2436443e82c92bc2438429782750b860b04a548610859301cc8db88952b064e641bc9524835303b410e80250846111c01d86130c32019c2e685d50352103c03682c8881f01cc3fe8875085a3cfc0a38bc528ce07645fd43df86d22fea164c025013a074c01141a984d246f44b2864681db087498380ec834b5784aae905a81db021c10e802501d60184013944700e646243fc84a921b2534c8f0923504ea438404084852bc1029612595810062001410e84790496029407681a529ce3f5403987f921b206a431286450e660b2424580352b064af403584972bb64bbc7f28f7085930b24ad7806b25de3daa164cf9d25de3d020d4c0730ff243640d4958325e63f0481a8f768437191c324926f05920b0c31394a9218e1842076c24b0062001405281a529ce3f5423c821d004a01cc8c487f9095221f407682bd0562086c077805b0c2618642e192d70a5e191431281a88437462403987f910fa12a4983821b07be103c01a95830a5e01ac2e1919d0c224a0ca339360881f01cc3fc90d5081e56bc0358f6b20ba)) (q (ReplayFast.packedGroup 6 0x13416a82d306722d2c5ad81d9164a0ae45aa836715e601f60a0807c94d301345a6938f1ab1206616a82d910311af611f804d010e0ac415e8d15090a00a435e90f71ad51af624286bd05f2189403e8479251235c453487931ab61994334856b0b8612549cc8d4d112621f42974a699ae2013435782ef09e2161c0d7941f14d253bc8f78d4c913f125c8ad445388a635ac937847900f9114e33e8d71237a20d4919883910ea013421584a9034a48bc6ac419785ae114c36086af05f60bbc1108c3f032e310462c889f0b7a11443898c691b5d227e44f8db898b30134241867d271e36fc6d584790eae162c62c8dad02824caa62cd38f1b560134622c56509324c84a974c4193e230fa0cbc2ef05f6088436086af0d860bf422584cb032e16f43898c691b5e3774103847f29de319463684d70931065e6208d4705de0bec110819721e61fcc3f8823310fa10b46988faa832f0bbc17d822105f2065c144827718b1310636182fd09960bbc17d822104964a648c487f90ffa21f443a842d0b4a184c2e18fab032e36943fa84d518c930fe68f8d390d2a1a4c69d8c3f1a4611fc02686c305fa112c265938f1a5211e40a087570b16245466e8d2a987f0bbc17e82f905f6227c6964bb5841254325b2d34311c92d3e1228d98913f1254312889e88a700942294b4d826e51c2585c62508f24dd2517c0eb29a527ee09291ec88a7013435786c305a60b6407580b929a6050425d42d79aca1ac424282fb05f20bbc17e8db304ee114c03987f90d26436470a82d71b323882229c4531b6526c6242802904ee020440488f51343081c678405385aa0b640294979918a507c34c497785aa0b4c1349468832f065c6d2481982d20462029c13502210136026827700a50b5e6f091f71b8a34ca029c053009a0b5c1238453848a359216bc04d052a023c17d82f90512014c1368b2a80a727ec4bb845300a6013414a82f905de1a54340869305ae107c7138e1b0c4a27046f1847f1032380c9ae8a2e90330b5416984790ec626c216bc04d12ee114c58582d70c4a140c349869512f227044d042d788a62c2c5a7804d0d0227ec16b80531b0a047403a91b7112a2062585c04d0d0227ec0298a2f0ffe441c5858e01025653e2585c04d0d2625dc3128b0b08fa120423f86690f0a381c4e08dda961728bc8db889500a64cfc5854b0f80aa013c0114b0b96161894026869313f625dc6fb89c1250a3762585c9fb00a6046c095811d264635f2517c9fb254a01324fdc97700a6013434a86810d2635c46b58d610c4a27046a689a11ab24a444c1c983112526c6322946d0759268622987590c4a0b5c029804d052a0bbc23c90570c8a16944d0847f13524f646ad878510de161499594d70fb526a68f6807302364eb24d0c04d2a7e35324bcc6c10d5e386c6fb875908f216f43224977809a0bec14a82f90511227e17d82f9190d206675e87611c21114e026829504d6013416b829505f60be4047828922d50b5e120804c8463114c9cf4053809a350c12280531a8654dc8c48d95095212bc6c98479028a1d8c117c4f10a59014e6a1804d1b12096c02983e71b3e4624a9b84af1b2a1d846c94053809a0a541188053004a024a029c2311a863624026825b052a0be4177841705f60b4c1178b310c822d94012822100a508c6026829505f20bbc20b89b105ae0b6440c80231a86362411882d5025e048c6c990291ae908c6026829505f20bbc20b82fb113e362c01d8093051208c244fcd43250a013240ccd43009a362412d829505f20bbc20b826b13f5144e1f2892288b319042df443f87ca27ea1d8c2a1122d0eae86994b8846309dc5a2422f85aa0b4c5a68b5506ba2da20cbc2071a45014e59381d9169901366bb8053009a57d4117804d2b5a065c03a811b264508be125804c832f47646c040ffa6062252026c04d05aa34fc814807d86f23562026c485009a356421f8893145d013617c82fd01ea05cc0a582d51aca01346a5822f0672022c587404d85f20bf407a81730296121416a804d00fa022c68a8b0f240e03fc97f880680fb052c242857f273226a444a80ff25fd01360a282f905fa03d40b9814b12ee2bac4bc808b009a2ed2029cd7700a60be417e82d505a64e6c07a81732bea12140a58b0b00fa11e411782690ec60ec41d5811b07c2102c6b88583032e208486c9382845f352c19c89a880fb052c24280f505aa35642bc812109da311403e822f0672352c13489a113463102117cc3f176609a40a3407d89da052c41a807d244e20644058459045e020a03ec23f09da048416a82d3046208b4910807d113e0f84ac58512988b0b544848b0f15d6051c35b82691a9a2c24985823126392c2eafa814b090a0be417e82fb01ea05cc16a808b1a2a2c3c9038339101a352c1348b09046208b458582930c4a415c6ac84ed0e2126a616a89a7161e31144d4804c988301346204ae5828a2b9221fd0d921aa10fa9cdc053273635da9c1c6c10d5e020c903930b050634546a68d6b1b8a57e2991c2f905fa0b5416c811126464e0aa34c759075551661278d98a7374e6c16a9029090a0be417d82fd05de35041259596a7374d6416a84852736345469f8d5900da28bc35b88931a9a436401a8fe500fe356c0a48a4ca737121400295b91a5235f403686b71bb200d4992c24b266601ca711c4d90931) (q (ReplayFast.packedGroup 6 0x124c23b8d1509f2230c7cd900b1de636fc6e18485204a456c96392e92b2e05149805025a2a2407468a88c31f3613c48058ef300de26ccad490249a2b454480e84f1201636fc0378dc3095212dc25c842b10e234548128673204e125c8c3917d28ca3ffa68ac4a9085608cc25c84b722a240742788dbf00de370c96391f708ee4dd424990271a2a3ffa8fbc4b91b8636fc25b92c722a24074278900b1de6108c5658fff0e9611fc325823f2b2e55242c38f9aa3df046c8c9518fa17a3bcc0389151203a04ac7cd8125154a3d728add025204e19cc80548998ae214448838899273145468059151202a3bcc94c91b72a1d45468ab8ef322a2402a8abcef323be40928a8d3e52a6e225411f840f0ec64c028a4c5652681445e08e80fb0ff25002880c14d023a4524a0050f7a55e2252871ca8720ab11c4a3250518b9a189a251ce030ff1128625184a1022d41363f9823324c9231e45d88c690db1edc1ab83ed10da211a825c71b0e7a2eae9de8dc08e870c8ca5547418e821a7c3a143f58dea0c540f48baa87e30b4c191830a85cf0fd417383f093db070c20b41798d9e05e497a49cb87da455497a49c7938e0a9414d89ca938f271c14f89eca0930934282504385e60c1407941598a0a09640ac503fa1b240e64498ebca05f3af49a18fe49a5b11e4696502d8d1a538a7f6c68d29613fa634694b48aef15e42bb4ef7813a4bb24bbc40b12ed13e627c8ef691ab05b446a4fa3806e52fa77fc31d2431365606b8d949b1b01346c64ded806237b277dc14528953a0624b92308e5f01b43974e7d88f240e2252d21d0949389e23892f09c4315d470ac4af1c2313b49cf45058a0a01aa703d29b27552d965b293aa9c03224c9f14de182b613bc2b288828a0b14147408e011bc1380e43e95d29c031ac477f498382924e92282c9831dfe1ac48178fed0d02141482a49839dfe1ac47f6898320a23714340905493073bfc35886931fd914167f684850a0a260c24c4df78a6e0622282c505090a1a5403c85330aca0622299c0350f0a125c061c6690cc609d42e180c28a0b156c01a8651090a186c4728807101208cc4288881085614149f584bd0a661a548214de19fda26c40354b65805212145b24d39890a34e26eec487005e26562b289949bb700ec9944dc9a36e454255fd0e104ea564a0c4c06b031237248268efb0d0a1a3c82580790c4a121455f903f0eae4a2451785a51bb308fc4d44abf86f201aa0c4cefb1b9241340c4806b20923714816847f000a3fa455f8345231201cc886868d0d2a156c25491b70b4a412c03c92b5112a376a6e4c06b1df6445c7f48bd58cf2001255fc2451df50b265178078842b175c3134189957e412c0c48e7d00d600a45ea8efb042a08fc158807310021ff43f588f52466440c82690490c4a27046ec42159df64a6c0358e7d03122f5477d808b157e412c6e48215090a0b2403c8dcb1bb74eac81f4dcb8eae51446964dc9890a046c0db807124fe1fe410090d928de47da164c2c900d52f566ed8fe88313062410a904b157f477c77d421580d6121423c938f207d06266e490491cfa376c7f48189042a08fc035848500522f548fc904d24de2afc9594dc99bb63fa42f280051df534be47a887524c633c210ac1891bb639f477d806b00e646dc44a87fd11ea1fe486c88010fd618bc6e48dcb090a00a403f8cf1243e4e64062831b042a231488192b70afa1a620c4ce7d1bb63fa4825806b0d1201e4882887910e221ec43a90d90fee225c0c4824d1a5d062603584151f461214014807f0312487a6edc9f11cf937669a3902c9b732eb41444dafa9da201a6d6c3eb00f136ae23486449b4b124497e4d9f84a622426cac54724e51cd639a873900f1364e41a80be9b172d0431a8b3a9b1303ac09f81c481d300940744d858a724faa6c0c45f08b64f149da93ea9aef052491c4d7584ca4f326b2c3d927b907361e683d9039935863de8d6099a71e8c3d5879d19a50a461ec82909ac31edc6884d4d8b5a4f226a1c025257134fe25491928a0313dc09d8526868314041a04995932a126269cc56509324cc49084d2d8eae4b3a695c4970ccd34a612f827725f5348e27e806d0846438a68fc89321b230fa68ac80710fe56da66ec5892445333e2118c878892249a4a4d22f00522522636c3cd051131960a2852a98b311e499b4c4183ee16842ef4c3f82964c2a5b4c2412a21220e24784bf11064faa5afc32d0dbe1f540d7488f8dea165c4474b5ba2ae19a235ac6a70d692d3636186af09752d2e5a58b4d199e1eac6844b4d8f521f0466a4b4b8f7a1eec3d18cd0964f26145c18b8909a62de2592c79b16d1189e31385a295e713c492d918f10dd29a615183ec945f11e43ab9378940f00a450348358dc206ba40ccb2705422c8a35ec02505a60b6407595fa88a712148fb43a9804a12ec51742d7804a44020cbc24b26f900c616b819700620ea42d6800487530b5c0cb92a1006101f62f280048063013416a82d308a601f4018840904d20ea2018c5a50d7a34fc03e80310b4a0b546a58835067243fc5978af50c820dd45af4031809a0b540438d15090a00a42168871006243643f08409057a01fc080883501ee2f5a03ec07d00991af640c804c88a7013417d82f905de0bf422986bd1a82206640c8d5b090229a240cc4fd10311af635e82691a96) (ReplayFast.packedGroup 6 0x29c371822718420ffc0de82bf057a18647f38bcd133626e27f3cbc51822075c5ed43ffa4921bb405686e30d4e089c61080db05a60ffc1fe81a7273a10544dc8feb1fce2be27f5cd010c313f9e7f383792152502c7504fe780d642040938f7287ff02b492486a718420c941698fe707fe3f8c0794fe7a7fe2dd457c4fe3974a371a5c1cb8d170614f458c4fc9857a2be27c5c5590b253d8e0d794a90faa14a2686cd0d1f923b1a686cd0d1ec604a47a44d0d824604747d24c798df21bec3eb4c27986e1e8c61d4c0f981e1ed43ce8c28981f30dc3dd8c26981b303460a8507181d2f365e68fa51ec604848204bcd979a3d240938fc697670ce40a58bb2979b04b408f8f7c94ab29542fc85ed179529565e685ef18612846325945126d9266e1e78c7886770cec5088a5506be266a683c05115b533a62968594894f129c39886c499cf1bec1e8952098fb0f3437e81fb2a412e4e2f78b9298f304440b94b75879e0ff44dc876495b707040794ab78bce17cc6744aab80b6432a4eac5a50be631e24bdcec9023e3b72314cbc50bee304a235c0eb08a1089e192931b28ce18a460e8629016a46441138463015a11cc29683252636025c23a846b05ca1aa4a338c21057e0acc15c866712f627540e084150bce1e4456d869d00f2261419d8d0693ab1eb4482497b857e179488f805f16e918a605a9191044e118c05684730a5a0c9498d809708ea11ac17286ab0d5a519c2f282d30c520acc86695dd218918a605680b50c521eb40e089d50bee2adc54c8a8309a23b8c5554629932e17dc4bd4227864a0b94355946726361794314822718f931ee3cd8078844f0c9417286ab28ce4c6c2f282bf044e31ec02f8b7519cb339c2f68ce496eb179c5ba4c7b864a089c02785df084631ea63ecc1d0bbe108c634843d18f74afc318462981620c9498d9467014e0b4c610919105ca1a9c63d8da3177a3072088c62902212ef60fb8bbc98f70bfc63d90cd174a108c2f2844f14fe179c5404c7b983a07ec237845d0c8a574415e8c790be6293c5048acd06c2412263cc9e70bea2b22610c32507963e2c1724c1d98f231f463d8d0c977b07f431849918a1a142c5bc498d93222634269899897730f2c1a34bb7976e2ee460e853d18512ee629d853718412ede5dc8bb70a6a2ef27cfc0a7016202d431889311256515c268892e9f171aa41a34f519e062bf42838afa9e072c0c5bf850917153b8e21d84ca84cf3b8c12d826720313b8e775825d1e552f765ef8be70a0e2f72734c32505a60c2c0f881ed0c6302c43184da383e248621bdc71b07864e0447c824725d50a460f7829080870dec0c480431fce4d9c0354ba982b64d02021cee3008602f68ef850480872ea40218fe300d6498c7c584791b463d4403684f7026e02f47cf4da3975239a4035837b031212049318f8b02b64d04622928486f701ac24292671e06498c7c58ba9090a39a42c384f102823b8c50d837f06f611e46ba4ba980d62ea47f592631f16368c94d85890a314a6e6d184851dc64a6c282938f1fce13c48f7847900f20decb02529b97521a147f54ba9a4c63e2c6d18ee32536111c0358fe3090a4e3c5d48fe6a53701ac9318f8b1b463b8c781848525364e3c7f3858723de2dc42be8078a5373c0c1398159166549fe99893ea9b4701ac0c48ee30902498c6d18f8aa4f753349f24d4381d6350a931c06b090a15fc9a88ee2a293054c2b184e711053c0e0358f0306f23f9a781cf031dc53fbe0ad91489e07023403584851e0531162c5875718893e7e69695ed1fdd3c0e047814123be141423c8da3031213c44618d2d09523c0c03c4da38aca54dc24c8405112612a486c8d371ea23e7c9e74ba9954a161c5d48d752b052ea603584851ea22ea4254842b2326462443a811b024a08fc44b8fe708f2372ca0f807897533d446d18fe7024a2ea26d1c48508f20504a9791f711861d5c0c480790ad6572c1a28895047e08cc93d4da1a42a3f92457c48b27d614cc25e847124b512262449569115d010e9318e691dc601aca77806b08fe12642ad927f1b46368402187f30fe246dc119887d00e610ac2169391047e12a42d28637097a54bc28284790eba4dba021c06b08fe1264017804309b2137c9349390a50b15ac03c527f80d611fc933d38f1fcd498e7348f8b26aa01aa918c0051df9030e01a848b01851c3638691130dba1912913c1531b49488e242887110ea436443e889726164fac29b849880d31124034521983da008a3dcc59d00451dee36585f30e090f1e32e87a3078e1c143dc877a8e531ca43c74231895e08c49c751ef88f213c43ab8c590a5612a48f751f9825e46c2450c57911424cfa8fbc46126d1463e36792f522b74bac46d5157a422499c8825151a1a608d2813c62125c14096211844ea03b16740e94c538a8e4a8a451c4af11461452621cc430cba314a80ac6bf0d5612ea63dc5ef18f53e060a9814b1f0131e62fc85ed0be631e2805c60322d13e6e32b8f9a9fff19448634f9b8eee1a6c7c3c8c911f93d7602080f29de701e419c8f869b870bfc17882209b7f08346784d15841a50725d4cba90947464c8db84a31b7d01be037918f202901be037847922ad01be68a806f1ffd34568058ef322a2407468a88c31f3640d47ae82cd0a0205242ad8b0c9b7f2254ae5406f80de108c8a8901d09e2)))) (q (q (ReplayFast.packedGroup 6 0x39ea378c0b5148a290c5de8cc28daf06f43cc850b0d920fbc46d888d16ae18a61b189348bbb30f463083c101f20d8c38d8bab12691006a33822707fe0c9417f8417037a06cc0e080b508022bf2235c65d0cb230d21ffc3ff0bca00cc1ff80ad08d6089c192862926361772314c5e5064a088a2fbc9871312008a2eec6290bee016c049c1bd012510f632e938887ff0c94a5583fe8803264457d43ffa8ce339c1ff8227080203ac3eb841c880302b405a846b087a0c9407990cb08022ada1ffc32526362634056846b087a0f3c1da83ff19ce089c61080b5038210743cc87d5171a1bc45f58bb117f22fd45f886d715e22f041f788d91022521c9c085310a7a194432b8bed17e6430c26686bf087618642ee4af19b86016457846f1864a02d41da931b171a2c146008bbb185e305c6158b1f02a22f246e1805f1821054616786f103ce0c741f788d910222134a43938102a2055c13c8f3c960b0c9405a83b526362e345828c070e322e62582c6d1016a0c9438d8b9918722c145e881e7063a0fbc14f88e110663d741084b059b8601645824b998c6a1b4432e895311f223f444688c90e761a6414f84af178e2e0c57d4b8d980a30ec5fb8c1b185a30dc38e86d70cba1ddc47d88dd07de2f3c079805f18292e1631a8f870d312e0e02c80f296eb181c0194b1f8d9a1b4c61b4b17902247d2580c5f907dd2ade57d929d27ed264626e8b008bef2bfc58085f715d92636056898c8c5318a4608498d984210f41e789b888d710f41e78c21023626e42354769956e3392235c325016a089c67383ff08d6070420e87d302361d94363898b0cd21da498d92889317116c96b47698ed2262c4c689910cea3aec0948f3c93233b2c0948f4c931b047c0918ecf0cea3b7a4c5c0430cea3d9c7d4811d1e0122fe23184730a4d1da645f85048e471c8c284850d19c51c8e66c850b19b51aee35d85090a1633ca35dccef0a1a3412235cd8b044e11ac20e8ce728ce1f5a356cac70a091a9e08d89911e051a767258e37024639ea235cc2119ce10f41e781bd08021a9c94e80eb023626e405a846b0d3a154ca2b86ad0ed2262c4c68b17228a1aec391849309952c5e5bf899789ba2e5a4c6c98d06c62d5c26e8b5c931b142c03c8f610f6203e45ae4769a53a2d645c48b8d0ed2155427d914517160d8c63d47698926112c5b846ad88b6117c2aa446b823626e4355846b21861ab435d8769131a2d645bc8b19171603e428683631ec126364c5853b173213745c0498b962a25ee26e8b1c88d72e0c2358b1f0a6a2c5a355cf7b03111a9e08d80b5064a3f22235c5370a762e1221ec32512f654821ffc22718d90cee127910e82ef069c1e78176845f0f340fc9520844f08bc22e846307fe0c94113805101e60ff419d897b1cd10cee1ff8227064a01440798415253a0ff4169931b05ca1a9ca90921d03fa1aaa113c32505ca1b8c353822f08c61174318832526360ffc11380f307fa39a4a9081f70c221142113cc21015a10f40538325045e0ffc58186e308c61174318931b0676089c02f80eb257e11aa4bdc6a705c911ae308846a8cd7262c4cb422f864a0b9435686a7016a4c6c8c89467014e02c4056843d06760ffc1138c2105a608bc20a8411155603cc02f8051133611aca23861127fa31f40fb898d2ba218c423a864488d700144bd9230807f00fc24a94f2845f19ac19282e50d5a02d48c89467016202b419d83ff044e2aac5ba846b1766309c1fe93fb00be35fca2393fd179a164c11785949aff001479a4c27867602b4a33919116ea0ffc2358bb30cd60c9417286ad0d4e4c6c05380b1044e4ffca9081c101d62f34a2b8ee321861a742288da30c212f365db8553000a3cba235c32505ca1aa4353931b28ce0ffc16983d119ce1e449ff846b1a0247f25d9c7af184d2dd61ff8aab28ce02b419d8b0093272ef4673498b931613744c9497b97663b6a355c611089d10f661080a7015a2f1219dcd9b0d5610f419d83ff044e34341fe81bd0162029c075902512f637346bf81231ac525ee19295211cd2553416147ad9d8e3bf40938f208d571eb4192931b0d5522fe45f897a8f5b046c61080b5064a0b4c3a1821d05ca2b6c353852916ea3402355d5cd087a0ffc63e8aab058510f619282b9087a4c6c1fe83ff064a0b94a3380eb0d4e11aca9086110baa112a21ec11b18421eb422f843d014e045a21ec7ad08c2117422d82b9057a0cec1ff8227064a0b4c7f38bcd26360b94a3393070d5618445de92bf2bbe18c421e85e29fcf1eb423c82709f9352ac29447ad823602d46c58d9b0eca14b42368d8b1b360ae419d811b044e02d419282d30a5213c4686931b260e519c2c987ad0c21366e08d8c21014e2f123d6cbbd08210cee19294ab08c602d419d832507fe1eb4a318475055e0c9498d86452ba10cee239846300da046c1138c21016a362c296833b0eca070454780051df1362e19294aa8f5b11cc231811b037a016c3d68adb0a4d304e59f835f16b92ece5d98ec6978b26e4581c1a713351b1e2308d9a87ff089c61080b5064a492436386e90dc61bb405683ff205241246c58bc5057e0ae45778af506c22c0a5e2c503178a304c5fe8c152b623bfc3d7871b28f21cea6c5cfc90c8e14147f382bf1b1618dc57f50498a5207046868619043a03ca7f5d19d00d50ffe92486ed015a) (ReplayFast.packedGroup 6 0x6f42d08151072a0e5c1c1832505a61e7c1fb879b18d204442008bda8f3f1bc40de808e8de306b4098839504962cca2d0c1ad0b42155e86585568b43168435dd5a70261168637181ad02620c9401981af0aae0fec3e5805900960b8c30945578dc61be4098832505a600cc0d7840d07f603cca9082171b8d06b60a8855302620e541cb838307320d3c19281ad0dc606bc0198aab0f32102c3ea87cb0c02155c4c685a116762d045978b43167a1b441e186571741155e1ff85571e4518ee1268f2287832cdc5a08b2f16721e7c1e08b4311d214d458b41ad8c7606b4555815102620e543d884a68c771bc40d681510aa604c41cc89290d76261c02f893504963c9c7748f23081218ec76b858103ae31da4c3c1510aa604c419280f3081240441298ee8926b2aac0d6892900be26245c384dd16f524a60a887b18382165235dcaab02620e5c1cc83fe83db1aec0f646f1955605442a98131072a0e5c1cc86f103821ec22d0cbdd1252168465249298a1a142c64c47b1894e0ffc494479f8f621e7c65446f1835a2aac0a8855302620e541cb83990de224d4494c257125124d62ca83fe8de3165425341ad955605442a98131072a0e5c1cc8325081a102c079805f00a206b437884a7131a0ffc494c2591e451bc61ca9125094d173e9238341252d16862848ca0894f2ce459f84dd16690f065a08b2f167e1b2449a41ad82620e541cb840d014e0fec205815107061f3425382e3183a04441e04103820606b44e342e382620b8c05380b1072a0e0c1cc82d30dfa31f4a9081f70b4218543988acb0de1129e09882e3014e02c41ca838307320b4c308930718fa54842e781f70b42185425394570de32ef4353c9c70205185623a94408b4311cc236802282a304c41cb838307320c9416985f1016a1b1c378881d1252054423684f309ea13c4861911d0162029c1718f630c2a0fec3cd805f1a0e184498380230b421a9a3cdc619219a183a30ac5f1038226440a8c1310706491c09883990be2070405a83970a5a117440e86f11316261c2c280b1014e290c0a8804f00be368c5878ce71f16177495f86bf190505464cb813107320e5c2f881c1016a262c4c386f10b0a290c530929d0a5a117449485e5072a20740208383069e1e6c0a883f72a4207945de861500b62d045978b3f16122bbc590871b067a0c746934151a53a0e642f2839503820e0c19281508f374a741cc85e5072a07041c18325052a054620f808f076a0f441e68b2b16822cbc59f8b0916862c84364879b02a1265e2f881c1148609044cb4a43879e05ca4cbc1310be2261c2c2929d073202d41cb852d08ba24a440e898b0aa629843088131177a54841fb912493132ca40eb8b8e930f04c41cc85f1038202d41cb8929103a1bc44c586c70b261f341fd87d5099a1bf4983805f0c1d133609882e3014e02c41c18399064a0b4c4bd8ddb099a129a1dfca4516560efc5974929814e0c940988399072e17c40e080b5103a265c37f9457016224a41c19029006644dc1ca86f113161b1c2ad855301b6261c52184cd0b2600ec1fd81f5004619a4a9081f7183a26247988f170ce63cca521d1370382140c1a78585083e0ed41e6808f156e290c60e843b08912ade5229125131a09647984a4596562d0459f8b430cba1b243ce8ba0930f0c940988399072e02d440e89970dfe515c058892900660e542a983f72a422ef460e8986932f04c41cc83970be202d44c58383132e1bec576845f156e29145818558956f0c942f881c10df20c1c18186fd083e161455b4aed864a04c41cc85f1016a0e5c4cb86f9060e1bf429684f1148a2ade1118c1d1b62382c6f5953b1ac529160e0840b0b25265e09885f10382265c1e883970de20c943e6841f253a0b4c5d28ce7072a0e6405a881d1316154c522805b18d2261e0028986948b0c9416991d31b8e11242118bbd0889265e09882e3132d290e20f82ff044631a24cbc13107320e5c2f881c1016a2074378898b0d8e0e0c19282d30d4e02c44bd83cf07f63e2c4c8c4f10b25263612291249313477c7c290af22023f5a4c3c5571e6125ee21382d32a42474c0e880229253368ca9083f70445207623184730a591bc62f886d783824b52353d1c7094d17c60988397073202d429445dd83a618c21e0c3c1080344fc2008ec702563d22200c401227d154e09883950732191a200c121024a3b6a1ffc6a71ea10f065768aff03ae2bba113c2411dd107c62a98b2683db30b460b8507184504c6113832507fe0bfc20b81c1037a04c405a81ed03e202c405394670782008c498893d09ba24a21e0c01b1f3d04c619294ab0261083e48b829f121d069e26e893e8263519c1078131064a089c1ff82ff082e06f46108b5d064a089c1ff82ff082e06f40e08c2109ba2d62098c20f064a089c1ff82ff082e070420084190f32069c0de85dd0a1a1b4c1b1862911e62074098433d87820cf2098c17f026203e44bd8b188bbb0c9411383ff05fe105c0de81c11716083c113832507fe0bfc20b81bd132d083e192822707fe0bfc20b81bd016a2dfc192822707fe0bfc20b81b3038202d429481bd16f21004192822707fe0bfc20b81b3034e308405a850b041e312c66280f906c626e47b0420f8802142c192822707fe0bfc20c8799082e069c61080b50d92177436b85f10de20d8c021820f01d6)) (q (ReplayFast.packedGroup 6 0x491a286c103038202d40a886ed02620e541cb8399064a143456d80510aa6165440e85bf084e16743184553a8a233a423c859485c71bf435995c718d60b8c2dc450d82620e541cc839702a21bb413c81c1016a143408185948a1b1b1c82b83c3aaa610821dfc63b04965254090824d1d910dee22e864b0b7d0b8ea28924708020a66363905682ef0f3415b841e8207070405a827902620e541c1879908161f341df8723020614340bb82990dfa0b8c62b8ca3193e322464e8eff0786195ca4888d885c714341ca838307320d3c31c837b1b6a154ca2892471af10a660bb83bf0e46040c28687cd02620fec2058799038202d413c839507060d3ca9081e50dae010414c863906f6154c1718c61198a3bfc18e85f911950b8e2ab86c919f60b8c8d08cf510ae31f447c89531965155e38d873d209623bc1e188dd19f63bfc63a455382420494767437b854a0a6c6388c7518c2316c3648c7d06f6195c637429998ae328c64f8c891dfe0c742fc87190d920f0c46c88e111b62044419888d0eee0a64108417783820c94079832502620fec16990cd077e1c8c081850d016a01645be8131072e0e5402c8151014e02c419284cd07f60b4c1df87230206143428187cd0f32070405a82790dda0e0c1cc834f02ee54848e2846b178a368c20085ed153105de2868177170232fc171c3c30cae4684915938082ef04840928d44820704c41fd840b016a0e641928103153a2a7c0bb8c730162029c6d1952104421acc02785dc82ef04c41a78399038202d43cc872302060e0c66387cd19fa154c416827919f20e5465083fb064a0a9418e85f901e6010410881e503d2548437e8cf682071f34098879904f20e541c18399064a040c6458ccb199a05dc35d8c6282ef04c41cc838302060c942668cc082071f3409883fb04f20e640818d1102ee548437f84d31a0505de183813107322b7c570839519560c9405880a7045e173a081c723077e1f3409883fb08161e640e0834f07861c740bb88d90aae1ddc47c88572342048409282e31a8a548408181ef0f25040e0988399072a1f341fd840b02060c1c09880a701621f340e080b502a21bb41ca8399064a0b4c235822f0f27199476f42e38f9a04c41fd840b064a0b4c37e90cd05c5155e13c81310732197432b87930aae32dc63e8d0e8f2704c41cc83250f2632d463f81ef044201645ca479385a631f48668c5c82ef215440881768e470c94098834f07320e0c1cb839504f202d43cc87cd0f261c8c5f28be717d21b2438d83c30f362364408877712a6195c5e98c7d17c51e6e5f28b01177e13345ed47238e460c94098834f07320e0c1cb839504f202d43cc87cd0f261e6c61d87b111b223a45e784cd18291ec638e83c3102208b43bb8bf70cae31f4619479b8e3618e439e8b1f0d923062391c32502620d3c1cc8383072e0e5413c80b50f321f343c988ef11e22374464872304021e6c4748eff045a2fd463e8a550f6123a60988799016a09e41cb8399186e155c60d47b1854a3bfc31c8c311872195c34c479b97ca3bfc5f3472391d22044169832502620d3c1cc8383072e0e5413c80b50f320fec3e687930f361c8c5f48bbf07864e04866865717c51e6e5e78c3b219a0f0c38e87770cae30ca391c8e910220c94098834f07320e0c1cb839504f202d43cc87cd0f261e6c5e8872307864e0463e865717951e6e1928131072e070426680f300b22be23c9cbd7180a301c5ff8c030c721c6458f873d11de237477f8bc3099a2ff2391c22d17810b8ea9081fd05c51aee15285f9063a155c470883311921aec6588c7d199207a4108804115b51aee2fc82a50cba093434c45cf845a32e20bbc13107320d3c1e1871d067a46848fa877701ea14c40bb8c4318fa195c62845578d9a2c022a9c71d10aa204419e91a123ea154c62644cd80be2b6a1dfc3bf0262102c26682268aa703d42988176877f0efc266c1310f9a0fec0e080b502a21bb41ca839707320c94363858501e6415c26686b30b7d13360988399072e20744c586c7014e02c40a886ed064a0b4c4bd91c7099a16e21dfc131014e02c43e683fb0816070405a827902a21bb41ca838307320d3c19280f3077e016c02c804b02060b8c30b8c6b1bf225ec2de43bf92220efc4898b3f166a08bc26986ff166d11aea2b855284f309e43ea929c84f304c405380b5016205445ba86ed0df20e541cb838307320c9416985290aae00cc94e912101d617ec20583fb0f96040c4bd85cf035a089c13c86bb04ea199462a829f1f223d54809811d08d509e677486bb04ea09e43328f248d7727f41178c80844f092c113463b849618ea2d0c3d10f2508be1e6822f03e9154e213845d142216fa12cc3d10f96107a0f6c62516b5054605a8150835b1c8c606415192521ec40d681310b4205442a98395072e0e6419282d30f3e1aec0f6893503da102c1fd87d518d21e6c7768f3104b2325c64d850d17c124d60de85948d77154c2d08d4d064a24a43cf81bd035a023c35d8618925304c41cb87b10b42154c1cc8929126a261c0e083fe930f16c476e493582620e0c1cb8553035a16843d88929014e2f1457c81210b623b22494c7b1095e2dea3d8c5a102a2154c79187b1026206b41ca824d19291ec62d081510aa61bc62d88f228b431bc419285a10f3f06f45c145a1835a04c4053824b0de2) (q (ReplayFast.packedGroup 6 0x271e0f48210800f005c00380b8936b0c44a5e494f936a26fc26d894e932f06f487440c5818a50a24c9c321072a10624c8c77528fd07ee33181fb0cd1263662085df084e008a4c4c6250cc515ee2bd96028c7712dc25c91a488e711cc72444f5a17a480a1ffc1ef07fd0a663b1829888e7046c239850d1a2604a472384f51ca21a343588e4489eb1214045850d0ec613d431d84a927e918ee23c850d0a5a13c40ba8e4d02a62c4a27ac763090a11449d685e500e6001412b8e448533415c31d829888e713d42398e4a89eb046c4c68e4f09ea1a1472844f59c9e1a4c7228d1d1a3611e44c88e550b1610546968dcb24da33843ab846708e213c427a91c70b3655ec4c486670562073a4c8c68f1c9d263668e8d1b023626344bd8e5500fa1a54722498da3be39424c5c58b28e925ee4bd8d2c9313162c3ed957b2ab51ece5c58b890f662d8a4c3c40d19b925ee979926c926b19f403743a989520ea2494d1c7290923c644a88e9847e103a465d43f00fd215e17a82f102f52136278858515e61492416c68f00091ec63a6864a8f3f1d143a88aca8f3711bc22e864a8e9b1d343af8aca8b9f081c2e747938ec6415c322823f2b01197e0f5865f11651c8e1e7817a8daf13f408946c3892e21c482a863c8d8304ec27b82cd1dee05ea35fc03b088e019a35dc029090a299235cc31514d11ace3e587908d4f1c6c19e466b865207bc110463d90e221d454388970ab6572a31dc47125d2435a30ac40f112917762c291ee8b7300a4697880927b514362dc850d1e7a091475c45b99e86143479e85b90d263d222dccf430a1a3cf475c92a50ffa23d42ee8f4d0b723d046e289a11c8516e62868f3d1d724a948db88950b723d2c2ee8f4d0c4a11fc1a2941f0ae23d3c8868f450be3169494445dd8a1a3cf43408f428b9f00a4678880521f116e62868f3d0d1a3d0a286ceb9000a3d0c242926510ea225c34293ab27ca507c9cc8f4b1e8a3d1c7a7855b23de3ae2266c6252265129e0928e1088e71214703446b865a1f5441a40d187b203421ffc3d929810fee370833287ef1f1c1cc841887870b4c0098395060a0c24900914e87830e643e8841887270e4c98c43bf8e524574325427f885a09fc9ed43ab88ae15749d843a98b4a040a1bdc51d097507b60f6803103e203cc6928d871aa50c9617d82f905de0bf46a081211ab10b8e095811d1af90b6613f930e83db0b640f642d784a20b5a16cd1df0ce635ac079804d23be187c2d8824d220a0b5c31e88751a961a243998897081235c466e93d51ab63fc46ac42d78b62187c882946121fe21e41ae94228587092c6cc4279850652ea117c24b283907c60f8803101e6354c12586c10d5e0bec177807d1bd216f438985ad262e025c1008c1d0d6e177a0f8c1f1009a07b20f8c6af0d8605440a083a883db477c6a941ada1b6281a0d1c851249d05e66698d6119ad03ce0798178833b1a2403741799b66477c6a340f38c5e03ca0a8c2d305b20b5a098c2d505a610341d64111862605e2082d0d327b503ce0188da6816309dc1d588ec814f0f14062884c80a304149c9404f805212143f9887f112a487c7118432809700a492540138096432c025832501e604c4204804f002609e41ca8397073202d4058404f802617c2025c0eb0262013c1fd840b002609e40a886ed072a0e5c1c18399069e0c9416980b527ae05dc0ce80a70072014402591d319ce1bfc0d68110833b19ac547822713fe280c26e8a0c82ef109c237837a8223089c1e040a7814e02d40098131009e4f5c2058279072a0e5c1cc80b187fe089c25340a782a20c9405380b10046167402786ed0f3e016c2de801304f204c41cc87d71326185a081c1a3085d01563988aca809f0c940a880a7016202d4027801304f21bb40988395072e0e0c1cc82d300aa0fdc08181110c2e571ca90846b23a607dc011861508c6192c1e1411182620e0c169832507320e5c1ca81510dda09e4009804f016a02c405380551606014402d82c302ee185408885bf06f6192c231802282ef14a400c8021045e1bfca898b26820704c41c18397064a054405382d307320e5437682790026013c05a80b100aa2c0c081805100b60b0c98886ed0c2a16f4088c38307ee0e5c08883990a520e5416986b30d7225ecadd879108c619ac0ce864b077e2614501410387ee1bb41698103060e00e47f181770b7a166c2ce81fe82071bb41ca839707060e6467395210dfe1bf4a8982e3176e31ac70540558a52107c18182ff079e0f441e6846b13721a9c02a810300a2012c01d913d18d6100460783ff2151040e17f863a80ab0bfc181805500a218c202ac6170b3616fc0f691c3011e511a027c1510dda04c41ca8399064a0b4c02a805900be013c2ee80b5014e040c23985ff043a107c0f885bf0c96407430a41f1879e04c41cb8399002602d42948ce704f21afc64181f088e73ed421041038bba013c02a846308ba008c31d859d083e08742de401382a21bb40988395072e0e6419282d3038202d4081850d099a02c405385cf08e61b5c02c804f0bba33a4231863b08ba008c20f859d002616e231dc30308d618c680e80228bbb0bfc109841e88e7173c0a8850d014e02c4376813108e611b46d185bf0d661674a908b0f07ee370a2e7c13107320e5c1ca81c1016a040c14c85948aaf0bfc111455389fa) (ReplayFast.packedGroup 6 0x2e668ef85b1085a21ec3fb879b156e390418d91cb1dc11e6e2118f11094611bc22e879b00e61ff443a91df085a49c483d479b88463c443cd825320f51e6e2118de51e22378c3cd874d26012ade2118ab71e222e6403792a510022e84a4d907a9743108c55b8f1106363edc5cc806f164237946f184a308ba1d349bc907d0d0241923cdc4a30f352e662118ab70d623c425cac83722ed2e3619c810a96432a6421fc06f09460c6c21f8078956f2e3455b8b2100dd2ade55b84a3001a007c12289fd1226462402d84a912aa02fc270929d141d2e3655b84a308fe2e34037824513fa244cacd805b12a92e363588ab6887f107421f4b89950a135c53b4b5b92be138c5424afb884a108c49f84e309ae240c9fe892e956f2adc5c68ecc956f0c6c7708ab71e3a15fc78e950516192ade18d8ee11e4e15d42368465255a3cbc78e8595156d128e5ad8afb1e4e0c6c7708575095e108c78884a3004200342128015003e3c742ca8b8926aa24c45488a7b1d9a390425d8139298d2bee251814516b62bec76684231e222e3618d8b899dc23c7468f93f095f7128c213842516b635cc6b8874f08da1174295855b08463c4457d8149161a3c725adc4a3047e11b422e8427084a108c5ad8de31bca41942428b8920de1d3c1a2855b2a912e262118b5b20ca2e2411f8073236e374a5adc6b1171208fc03987f921b2128c0379035261642fc0a48afb16b63e2257dc46d15f52e2611f831b17123f0a5c3c0351b412e0e2f685ef13cd2c9e36f85bc95d307cc2f1463d9276195c4a344a380f208fc18d842315d201345c484a31e2204a4adc91ed23be16945c344a395d208fc5c48b8300de01e411f831b171211bc23284a30c7a3ce43398f3b28ca224c59393988c7b18f46b9831b009a08fc23784270036119421685a5252a3c9c9488895112620dca3292331e75128e09484a297130c6c2118ee12b063eda5c3c46f084e006c23284231bca41ec94a906e95d308fc78e807906363f0c09480770ffa21d45c18ae900dd2e0e03c831b052a0f9420e808f12452e06a218870947b289c1ae8a3c96ff27842fc8ac893e70d4c1a889f286b30d644f98a3706c228921acc35913ee0dcc52b435986b20d745094b7994d6257426d8a5e92e30dd487f494d92360d4448f485d88de11945bc45098d263c7218dc31b00de2534236801b08ca142442e8d711ae63cec31e868d085a3ce42d28e7d119b0de4793485d929a3c72284c31b00de25343408f1c86372534237845d08463c74788863d085a169418d86731e724b6c324431b929a3c7431e831b220a3ce218dc94d12e2021c720842308ba3c74788863d085a4a7c79a8f3b08ca11bca3287f119e240c418d88932b96217406185a5085612a46b9829503da05fc317926f16fe2e0432286991e4e01e48608733225623340ec850907021ba48a18a25076e0fca5bec24f170201e24a6c6b116fa01bc4a6842b231221c414d8ba6929b2df45c184a302362534006801f2451128e251807097072e0c08d8141232e421a5c1c94d00de003400f80bb0952095c8c4494d929a25c25bec42320ca01bc12b8de51bc611bc213801b08ca1a34886907b0b4a4a541bc906e96b711bc232946492e325c45be8f3516b649924b8c9710d6201ba5adc63d16b52e06237845d04d21ec25bfc4231e2235cc237846d08ba109c00d8465252a16942db842d236a21c4292887d0b0e4fac25f8f2e96fb25c4037800d002a2df45ba463d88463c442368465244618f47974b7d843a49825adc42316b62dee2f28c8696b73c744b8800500dd25c65ad8f1d16b62d745bd8ccf08de109c00684250036005423284231ae635c472080eb12e201843058b7d1e5e131c2b284bf15461a342c692951e712df65ad8b5d1c82005466780eb12e20034030860d16f611b4232863d120624fc270842a96f7108c7884b5d884601045ae4b7999fe38a25adcb5b16eb108c5aec44b124d2d6e667800d002a249c07580611206183449f825709c246225abc91b03b224da5a1c42308912cfe5378a3706a2295a59eca7b09a2137c53b945712bd2a6e5488a9b1677109421184e309ae25849fe8a8c834f069c4984b3796562ab426a896e9657134c270896296531e745374b27964215fc3588ee096431ac478e40e385ea038a587c03b2be523ae2ad85891e2612145878f1f0ce63c946e284970f0a3c1c01a8b0d2b960524061889308e221f44754b0f961e3c943398f12963f436458bc283278d2c3e76b8dc5255a3c1a582c35106d23012581c06d09ee26ca57fc58723c52bf643a88972b952bee00f8113071e0462578c13502d24e2a576c525016e14aa56fc0092a3e02e256dc6951e692adea26939895571a3c0374a9d8466013a54cc07904b601ba3dcd52b1641178621387b88b3f177c2f0859f0f1a125c33447758eea51aa1ffc32f07fd0ba62cb88bb10c60ba44594a438f6a290a547c3cd056e29a60de914e94cb0f84154881894ab1c9c3b64a4584823e5a41fc2f105e60bbc17b82f5107d221ea0988868cd70c741898c5e85670acc33543338faa0cca521c5070e8128463db82a907d9132606b84c8918f179c4634a0da56215021c9c6412391043e08783d507251d0e1d1874285730ca415c8416940f0ee41f649ff86420e5420b477b86320fcc8aa877a918f196438a88c70d35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbae0338799084e108c17581e703d21e4448b893b128e431c32893808f630a54226879b96ea243c006801500ca181c49b81d703b2244c48d9467072a0e2c491891f062a0edc4364791884e108c0f381e9122e432449d46db80ce1e645428a4114520d7408846bd863a1af2359c36906ae2892353c3150d4e21a42d086b314a61af6108914b1dfd168618a85a08d670c5417581e914220d5c52846a791ba20c477f821103d22b4a2d0c3b706ae28422cec5e500ce1e642138423218e17ec3288a7f170a1dda299c3b706ae0fb2279c427164d0fee0a8939c855f0bf4157405587a201521fcc55b179d0fde26e8b3a87830d9c582424384864e1a1cbc14313150c9636d82dc85c70b8c192436387a20fda1b0c32707810d363d58d60867b0d8c3534291856a0a42147c3d1051d019e3998066866f55fc9e9432b891614ca186c4f326950abe17a958884b3118471341d588f2372a0d9c1211c4106be2c28af2801716740054113825a51ea084c6bd0211033621384232015019e18d80670f620c6c3d781bb0636113c03380cd07a206cc0ea8a6f0226107c1798329055e06bc12c42af884e108c2f28b830bbe2b4a0d7c06703660abc18d411380ce24fc18d806703aa29bc22780cd037611bc22e82bd1776192c31c81af02262ada0eac0670376075415b893e855f0104048833683ab019c0dd831b089e03341e881b3083e0c8451a832917320cac4b7841d069e038c00f81d5177a513c1c2899914a61c6c4da884310aa0cf44cd89be84b3019c0dd831b089e03341e881b3083e0c8451a832b12de0ca45cc830d083a0d3c14f81e7042220bc42289b482270f44396834d070e044a0d7d0c10a0a0d8452940cd8f5e2b72033c1bb065a06cc227846f08ca019c5a189010c02181c94e81af0d5203341e882590d66199c1578333976e27844e681db139103364f58ad103b228e2033c44f151606cc0dd80cd065a09641cb8067124e06cc0454067801a0054033806506664a7415e86df07f227f40eb89d287f3278450481d514610e5e15f8926819b0c6c3cd81b303760cb418d844f1786096414a81ed07a21be4237846d084a1194211839722324ff40d786010d5216843c885510cce0334add439783760cb441a81b30636113c5e183d10836003400f83f907f60e5c05d43fb8f6a28b21fcc2db176506ee5ed83fb0376289c52d8b431202181c3f341bf82b614320ddd29d17b506ce1fd81b3063606ec3da8a62837706cc1fd8b290342113c5398b7d14be06fc52e84d512b906ce59481b30376068400f800d038202ea0d9cb29089e11b42128465084606cc18082f907a20f3c1e5805507f22b0452c89c50aaa1b8c2678a3915620d746fb41b38366264c18d8bc508de117432588d2978b1ed4502499383662ca419684190736264c5e24bc38f6a2b020d9c40916520cb4a338be103662f0a5f0c4091652519c5e24b2996521ebc18d4bcd83d6245a5e5c3cb06420e0c20c4b2987f629ac18d8bcb0f61113e18d844f16512f2e0e1893e979313844b9405588de11b418183cb00a92d7e0e1841e96531e8c3ce8ad8889f0c6c2278b29253a2f2c5af8bc915112f2e3ce831a9793240418d879d159a2f2c51b4b298f3a1ea455e444f87f62ca418d43fb87c20c6c2278bcd07f62a243038b4287f72f345668a89120227a494e81d9146d0686006801f07f620d40d0851f884a147c5e44bcf97ae2f3a089c46d003e045c5bf8112837f06fc4914bdd8dce1d9e21284ba871b1ba4393838d0ecd2f6e227831a97af1f043d58ac097a71f0421f4bd189c225725e7c7a914e52df6212842316f92f363db831a8b7f1bb42df4bcb83b227a25e4c6e109752f1e21386df0b7d2f1618d800d003e02e406081c107f61ec21ccc39922152f0e006801f1b252f0631a8a08977f07645664bbd94262eee3d78a0e96ff152c4bf49d593aa2dfa226c00d002a108c9f7844c976f46b40ea81d714612ece006801f017d2ec62698aa286f71b9c1bd4bab88de11743048644974f0f348af4ba189b625425ccc9e90f5e279a5bec545098d17ce56985f315892c8637d872115952ade1168a5294df287c3d78a2094171eec535485d950a17e44e947e793a2076453347b18f622ae43d78abc8f631ed43dd8ad88f3729ec3da8a888b8b156c1a244a389461eac3de8adc894729cc3d18a6a889f113c53787af14d5113e3de87b715b110fe3de8ab8866f24fc3d7894286372adc5cc83370f360c6c2e24337894611bc22e86490b4a1f9c19b843f254a01ba21fc33700fa113a19bc44f0bca2e643cd84a3063611bc22e8427084a006c2328ee11ae235cc79c86490c9616948b3874d25261c5c393872100f23c9c216824910ea10fc4fe89f7142a225c14a85fd066e4a447cd8a0a889f113c5cc8f39094644b2284c5091e69113e2278b9909460c6c237845d10ba3f6c70d8e1d21761ec4590485d956e113c037879b094611bc22e885d0c92192c2d2842d10f6200c3fb807323462a6469e8d3b0e99217655b844f00de2e643cd92091d69113e55b8b990f360c6c22785c5a1323ad49aa8fde889f0a540f68b7d089e2adc25189fd0f3611bc22e86490b4a10b4438887d10ba171433c8e9c96fb2e643cd84a3063611bc22e84270036119484a8fdb1c3a42ec0da864b252642a2227c423156e113a42ec85d16f9) (ReplayFast.packedGroup 6 0x241c236842508ca108c18083cf1dee546c0e3890b099e14740bb892e82b30bac03181a712561b9c3cd89070a761174006846f084e008400d801508ca007c48d87670a3a24c41c4860506060be41e59293123e09bc1ad8159122518161758063034e24ac373853b06361064177832d164224fc3d2894685d7018c0d3892b0dce14ec1ce89130ece1d8c46942e380c6069c49586e70f36241c29d8427084a0bac1ce891305c60e24302841f06061b143a7822a8c0b0bdc3a688d28713018c0068021002a007c3c842e38f36007c23680630712045c29d82ef05f2107c3ad82e31b190bae2138425083a240430286c505de0baa302c2f70606105a29dc00d0f36069c031846f08da109c0108425002a119400f82950c0a1f1c3e98415081607b44958931128e241c37380cb12021b1437e8cff149214ea480c46d003e1c9c3a381170ec9181614a806303da24043738b210c09250e3d487a315710dee212837a924f1be449f4901834e24aa47fc6e716411e6e03181a7084a24ac37385230975183621384251202275437e828f0dca44c22edc7a30f762b02147c4270846178c2ed41a7851e018c2138021001a109400a801f034e0c6c30686fb0e420f4447f89310f361eec36286dd127d23fe031860d271a24bc1e881a70e421bec1478427084a1e6c36286dd10ab134c49f479b80c60bbc0f68295054a10641ce89128c1b069c302c31b00c6251c3d194a9127d069e0318021001a005400f87d30fa2069a29dc63d1c25032e065853a851f018c010800d002a007c4878605051e251c30687918fa61f4442a460d80c60c6c3d1893f226a18344934605921e11bc21384650846459433391690c0a249a2f5c5eb200a40b484845eb9fda3fa480f42eb85f2105a065c5310a6a2714497406380c60baa032c8b70cae17aa031c0650066032c031879b12850bae06582ea889b109437784ba872b18d454f420f95922a9c2a584d3016a2a52065c063121e019403185df06421e44237845d054a244c1ca931b11fd01964a180670f32019422685e5127e246c088896700c6177c10783cd1236250c3c8846f08ca0d3c1ae891f2182032a4b3c06505d7018c48782eb12851136031844c92032e0c4f185f915a50ace1598b3e8f6318d44f4453b8a76242a2f1c46f001a006c00a8465003e108c0fd898d0cc5177e48782a912450196031800d002a108c5ba80650892181c2dfcb57121d03668b484f280c7018c06c8791174d018e03189430bc6060c3d843c3884e16fa031c0d91286019c031846f08ba0f0c32281830bbd1ace213842505a64dc21e1c79112021e4413642b38d6628f2031c0d903de1e4419482230bca0acc1e6894300ce1e64237845d001a00544b386450c962eac305893f00c60f0c48d826b069e0e148c7871b123d259e13689008c13141412a93e08be71be437d87d88bc7250c03380d90bbf07bc3c887d907b60a222a5cac912d6136c55344f38be6179c2f68ac887e71c740e0d52725e905de29e86aa81b3119423780d90cd207cc3c88943128e245c49d80670f3a254c47d88bb11ba1c5449b81830fb21f5c49f86c90bda1c1497a831f1236240c16986ed038205dc02a89fe8307182427940d981b20f440dd878907e61f244a1818312450fce37d80d905f2109c21283d103761e0c36287871286259c48b40d99286019c06c87cd0f96264a0f9c42708462ba206cc94300ce1e442378021001a0054232801f1246245c15083f301b2060c06687c90cce24ec4988659201215b480d4183922e0a841dc80670f3211bc2138465084624fc36483190306199c0f985df0bca18142ff8705277e178a0c1c3190d92019c3cc83d7123e0d5c43683ed126e21a453888dd127617b438240d98f22248c15080f300ce1bec213800d084a00543c287810d8a259c3e4854b0a8a24fc485892f01b22dd40c18063120e02bc269892a87e71e4448b8923054203cc4a1806707e60364493496792460a84033879108da1174010800d002a007c3ef8931019a1b8449d852512561964283901287e7245c49182a10772019c23280150f2211bc236845d0042003400f896707e61f7c49880cd0cce24ec1eb8659123e402480d83570abe010c1cb901287e7019c3cc84230f9224fc364831907e621a446e8b7b0e09259e3c88f931f1e108c69c8f8c81b31bec00a801f084611242258967238a017c2a5854501b1259e21187df0c1a11221fbca9b07ee138426f8ab887ef259c1fb896e933328b44b1899912c128b6516899909b22a42516caa309be2a32513ca251337289c4cd8aa309c62ab2513c96712de135c4b14a2588da10942328423098e132c06b8554938b109421180d7099d26fe36a86c91469266e26d84d91571266626a84d112cd262e010800d002a007c4c549938042003400a801f10a9262e49189310326240a480c8d31225215657d8930908716c4803444f80ce113c5704835906a2f0450948358c7218dc566482f8cb242e23c8c791105e08745ba45e38bca019c3cc8427084624dc30786350bc6194434c482f8846109c3c89169127620bc2f685e7127e13cc49b482f8f22108c2139169128611bc22e882f055a244c3258639000a3cc2417c93b08de119448b86670cb21f9e0028f328f6318d449b4791852a243c4a187b105d724fc77f85f911b220441758b5d0d79)) (q (ReplayFast.packedGroup 6 0x286432b859d150106864e980d91512019454280670faa296c3e48a8b077a0684514834f28cd068618a86d506d244ec50840d980ca2a14006801f22ea1f3c0d095a3017d01964e9804d0e02036430c8a7f034e2a24032831b0f7a1e8c52d8a8b03860f441cc82eb83b228a2032c7990f8a193c545828f11b2019454041a794fe17e4237845d0e66019c77f86350c8a238c8a181a70f9a296c0ec81d70b4228a44fe8a41071643020d3ca8b051e178c54086572171036606c804d0636019c3de87a31512296c54586e503860f4459082ef03da0a5420f40d993a6036452d87d30f9a2a245458eff11b220444a981a714310b8e1e4853d290d069e02682b710d503663cc89d3063a17e42138425055207b406c8a890dca1f1454583bd02b2238c8a183ed05c61e7c3628747034e0f0c51442e388de119437e8cff2b8e386432b8a80834f0d3c372835106ca29044fe864114a9056638286cd06f629d206cc3e1063a1c0421384250e663bfc2f987d911b6238c42291430b42290439691270d661bac5148a7506d20c92031c5e5084e108c35786e501b21832026c04d063605640318923034e1ef449f81c18dba2c841779454834f013418d815912461eac4a3404d809a018c21384250f321f3c3e28361034e170c171831903820b4c374835b07e6251c31e83bd07620fb41a7843f0f3e1b1438b877711f623741758388887f0bdca5543f38b86109c2f285bd09e50ec6432881110d223741b083bd05c60c640d387990e0a1a7c32b877686b707041b0806302b214ea0e0c04d00c61f144a382e3034e170c1b0804d00c61f143cc83bd06b610fc1d8871d123618f42f681c086b70b8c0d3879906b6246c1f988fb11ba17b497a43f386c20ef41718319034e170c02680630f8a1e6431e891f0bda1ddc97a89cb0d4623641b288b71226171c1c88bcc86b70d841de82e3034e170c02680630f9e1e6448d8319084e0d444e585e524ba13ca171c04d00c61f3c49f41a7809a018c3e781a7127d0ab616986e90d89069e17181a712761bf41ad82ad06c2013403187c5084e10944a3891b121e0ef4258894d05aa1c9c36286e50b7d0ab61ad83f30dfa013403187c508de109c212846503e617fc33481ed0e920ab448d893703b6244a156c36100c60e44156894d00850fce1b0804d00c61f143cc81590bbe10fc0f983b1128e246c32883b707e514ee2ef8743087d0d6e02680630f8a0d8437e86e9084e109416986c50e4e0fe438b879908460d6c46c8811128e10f43bb8fff122d148e05b80b512950d6e03186fd0dd2109c21282d30d8a1d1c1b083190f321c14366822b1255069e02680630f8a069a171c04d00c61f142f281a7851e24ea026c159124601340318021001a005400f893105c60c6c3ab804d00c60d6c291892b084e109418d87530e8e14ec48d81a706a2247c16a86c50dfe1be442a892e834f018c02687470ea61d6c0d3435b809a018c236845d120e149c373835b06361d6c3a387570a76246c1b381a7834e141456381ec8a77018c02687470ea6109c21282d30d8a1bfc37c899b08da1174056914c864f28945ee8998809b05640318427084a013414a892313261be436e835b06361f0c4a381ed077a1b143cf87490e2e1c9c48f810f12360c9c1724389878624da173c427084610f43bb8a170ca2195c8638a32819701ac06582e6821f0d44455806b01971414432867326f501360ac892302b20d6c18d957f0196018c1c483a7009a010c035868d0a0a00c43cf404d80c6032c1c4815906b60c6cabf804d02fe14ec2f4879f0762018c1d3891f0e4e043c52a839312161b7449b83bb0ef624fa1d8c063123e0e441d845e985aa247a29dc15906b60c6cabf806306a214ec3cf82d3123514ee03180cb07120e9c139438982b20d6c18d957f00c6109c212843f01e61d243cf853b0dd229541c4453b887e10940ac835b063655fc031842701e61d24021879f009a05fc06589f30a761b745e38a550c0a27da29dc43f084a056418d957f00c6109c0798749008627cc3cf87dd16421b9429d8605141217a41dd877a8c0b0d943048637146117a64fb810f134514ee51a8365141d144e52c835314290fe61de83b714b10d8e5e98a0b14c50136026835b85c624ca0bbc3f917ae298a026c0cb02b2018c2138425063601341d3957f0e9203cc21f8922809b0d6c0bb8063084e109402682d50e4e249c362404d809a0d8c1b08389087f0a9c48943898086244c1a9891e809b0564079804d1b1a144c035436382b20c6cabf80630f3e09ba1adc17702b2018c380835b06360d8c6c68b210fb90d6e38087bb06b50d8e0658159131602bc49984dd125505de03186e90dba1b9c006801f017e2a6ca2b817715721344556417789ba2ec2065c06302ee032c37386dd07ed032e1b1815902ee262c0e78d8d00c611b42328b211266241c4a38389019629246cb4389884e10943a489010d890d8e49982e306350d860ac892286b7056421f8a6285d71b2c2f4870485c705643e08922834f008400f800d002a24c4031846d084e10942328b210d8a251c52480cb031105de0318021001a005400f893128ae2f7449784d11255056629d81a700c624ac1758159016a0c841b1890302ee0d8420c893f0fa6136c512892e82ef14ec031815906420d8c4a382eb034e24ac05a82e30f36) (q (ReplayFast.packedGroup 6 0x840068015003e06440c985f7015a257a029c01300ca29ec52d87c1063655fc237845d084e00840068425002a007c0298a890fbe018c04980b50c5e19140c186df13a6449c362831514821c5c1ab853310ce223439e8a430e821b5453a850b145202dc2fb40b58026019453d8a5b0f820c6c02987df178e024c02980630026019453d8a5b0f820c6c3ef8a892afe109c212842314fe18d406789d3062a17d405a80d91502432450c83b910da290489386e305d5036653f89d30bea013423784650b86184c0eb89fd05622864333882e819f014c54486350126018c009806514f6296c3e0831b0fbe55fc02680cd1502179c05a82b514321c5432c88b7118a1a6205ac427084a108c803901f1ff61c1c3628d390f024062049c05300c6004c0328a7b14b61f0418d87df2afe109c212829505520a844e98a1907b646343bf86c50dc22cf453a40638026019453d8a5b0f820c6c3ef8a8908ba11bc0f682a913a6060c53f86450c6a37b2029c06303da0a5402940638026296c0328a7b0f820c6c3e18a852afe109c2128b210f3e1d2437480631452056497a88e322860d4435688aa80a7019453d801314b61f0418d87c3084e108c17782fb0d5e07b415482a1054e274c50c89fd2192088c22c860e8027019453d804d0042003400a801f002602d406783d10f8e0c6c04982d505de07b4520841f08321a540d581b700a635ec4d780f90bed033e54580b50026019453d804d0f520c6c3e88a85033e033c17c8a6909c6257a067c0131516019453d87a906361f44542846f08ca033c06c8a190cd2197414f829b13a627f40e081f30e862a0451481eb25ea236445b88110b8e1a8c21e40d9802602d40328a7b0f520c6c0cf87d101b1067e0cf804c819f004c545806514f602d406781a1034f109c21186510cae431c54041a18f520c6c3e8846f084e109423280d90e9233fc6dd40d9809a2a3c5ad40cf80262a2c0328a7b0f520c6c3e88465016a11bc2138a190cd219746dd90090f3e408c7f4955903e654a430740b58026013415b82bd143227f4a98822d1481024e3e38b2106361b743dd8a848027013454480d900260adc0d04013816a2a2403380d9084a108c0098785098d004e544806700ca29ec06c845d016a004c50c80930f962a14211842721922a042f683d10df611bc212828b060a0bec0f784cf0c2e1e042f586c50c8a192c37681a681272a2403387cb07a201345348b5a80272a2403380d90f96019453d8b5b016a2a2403380d90f962a14032845d14f611b421180db22de033c0498a750a4a004c4e9885d0a0e28a414f81e71fea076435e802f2495068650c8067009a0af420589fd045a05668608a40816b2a2403380d90f96019405a4093809a0afc02c809281b301942368465144a153c53b80d915022a2c53d8535009a11bc23286630cae423426c857f12be06f47e940d9951629ec5128a770a6a11b4232854f15120134237845d016a0a3c2fd8a7f0c8a18d484584d90afe257c0de8fd0816b2e2453d406580ca036454281a102b20c6418f831314b6257c51480b5002629d406784d314ed05665428a8b0f460c6c0e0804d02b2296c15f81c30fa60ca454486c90e321c1446c88db102222344a98a19079a105c1a7873d0c7227f44ff81a7870a1b6a0acca8515161e8c18d81c1084e10941f087d902b2236446d88e3116e21148a181a7069e08a452082d50e4e0aec51486e90d8a0c0c44e42bb84522904393834f151611bc010800d002a119400f836706ca17dc4fe852107220e4c3348a1914fe07cc32f8a8084530d441a98a290e8627f20d3c3bd0f460fb415389fd0e8628a436782dc8343019406c8a85038206843cc87c50f9a2a2452d86c906321c1446d88e3108a450c11481a706460cbc514895f06d226d2114c04d052a0aec15a89fd14320db450341c1884e108c2f285ed22d22a020d3c06501b22a140d087cd14b60134237842708ca108c0e08059034e45a41148a8103de17b43338a190542196481041a780ca01340e0805901b22a140d087cd14b60c643e28a890d921e6421384250bca1c144719143034e0c942db8221224e07bc5208a19054214ca192c06501b22a140d087c515121f3452d86c906321e642f2870511b621140d383c326fe28a20d3ca850d920c642f2870511c223240d341c181b22a1403281a10f9a296c18c87c515121b243cc81c114ea0c942f2870511c2232419881a794fe18d40d3433181b22a1403281a10f8a2a2436487cd14b60c643cc85e50e0a236c4468427084a1bac8938a410e360d5c39e862f07861b6a192ca890d92109c2119169150217b438288d9116e0c9453f86eb0b790c96211842722d22a0438a9509143107064af84e11509069e21384230bca183c86481f31432194415086988343013418d87bd14b60afc0e183292281036606c8a8b0f92019c0e08a8881b3019419880d915121f3c47b40d980ca033454086570ab6019c3ce871903061f5453f8a5b0c6a1b442f383bd270223e447e888d11921cf439d869706de08c2032c55b0846274c0328a8501b22a2403387990faa1f2452d8a8b05521c641de81a1051e178c54086570bde3e6c9c090752b9623f444a88c90466441434c41a180ca2a1406c8a8900ce1f5452d87c915160ef438c89d305520c543cc81a11422219440889530eee) (ReplayFast.packedGroup 6 0x64c033806300a60054026846f08da117421286f90dc21f2c02a84bb0a56051409d81b701ea45fc565419380c6014c00a819315b21b84196801303621c4c05b89e90c0e2efc51b4193802a018c55e84250846067c55793fd0325067e031801509ae2af20c9c4e312e5044621284230a9a131a05bc46d08ba02dc295844c80c7014c00a8425084611ac00981a700c611340888ad912e6136c5578b7d098e1614227411180a611ac0098063089a140c00a86ef08460134224844b00ba17940e180670f9a044456e89e7033e23e447d888d1176064c35086d1159217f4569865703d2171a0c9c0670f9a2b7438c879906420b4c0c9873f069e4c6a0cfc19f009904460298013084a108c031844d00ce1614263804d089601740d38111037b2e844ec41118d92014c2358013084a108c031844d00ce161426387cd0f32140c37782db05a6005402684490896010402e85e5034e070c18e8eff11b2238446d8811106622340c985a50bfa044426d852312ea25b431482e3138e25644a782950706469a088caa9138e0a9487f4063802a014c235801308460134225805d034e06f403389bf0f321f340318a3912ae273451a87191602136c46c8a2b1022365417383c91349018e00a805308d6004c211804d0892112c020805d037a019c3e685e500c60dcc0ed8295056e0af44f78a0f1392079c35e406380ce1e644df81a702222b744b78719136a1fb4479873d0e7e18d42818063159104460338799084611242f2811083b701340e1808f009906f6211804d0892112c02e85e5034e11ac0e1842515b225cc51b866b09b61b3c5578b7d0996131c2278ae105ea0c042988799078e288415b8111069e105a0cfc953143e0adc047419380aa0c842278799009a11bc236930715961c5c398873b070620d415e89ec82ef2abc56c84db12e503e63c09166812718d44b540538126014c00a80cd033e05dc03340cd834e004a049c053002a0134006801f0f96019c04982b7057a288450980cd253a03041c3822d14ad0336066819281271f2c0338a9f065a0f440268093132e03e20dac015033f067c56c419387a20cb43e5841a82ef1f341fb40f992e6137c55e40538846004c22480f9009a070c04781770bca03e40268015089e1f5400981a70386108c15b82bd00a6064c2c280051e323c340d0cd391e55014e029819f0c7228042708954833f2f2454f419388de119433481930bca108c0028f231e323c34a228f688327108c84b8fdd20f242ac0da8f3682ef03e402680150026069c0e1846f08ba003400f86450c9616dc15e805513fe02fa0b8c1c1002503e6009804d034203e41fb410f85ea465207cc015001a007c05f86f908de11b416986e315961cc41c1800d003e10e2066c04d001a007c0de81b70175032e4ab895503b625aa05ac2a907e9019653182a913b9016e3038012802b064c00a80b500b605dc18d405b802a064c009804d0382016c0328757064d019600a8193016a032c009804d03820174032822928ce09c41994065816a0054abf8065002601342138425074e1d643a482f905f607b46f6829504fa0a2402e8247235502d60268065036e0e7c05a8295083a1f4400a819300260244026805b144d02d600a8193016a0c6ca5480cc816b07b42328193002a11b405a87d1009a54c403281b7002a004c236801f0116016c07c8119138a266a07cc04d00b61f441cf81b7028e1d1c3a980f9159503d617781ed052a105a032c013001a007c07a81a7021e1be405c80650e8e4a72087c0150026069c0c98a2681f31bfc4cd40f580260134211819f002a064c193401581ea07cc00a82d301f20bdc08740f983e600541d194aa81eb07cc00995a3002a0dec0d38193009a003400f831b017606e414584a2802b007c00a8013034e00341bd80ba802b07cc00981a7016e00543e987cf051e00543e787d30f3207cc37480b70a4201340dc83a50026069c0c98423052229543b687170892112c2c785e500ba023c298804107f201340dc846d08460a54160814728be03d40b88c5301f223ec42c877914b2144c6e040f991ba20c41508315042207941e182930ca203e4327820e8543279c59589d685230b4c237845d0f3e192417b931a83e707cc2908013034e003400f8bdd017d0a3e52e8bd114d50a2e1ce93f2802b0054026427d811a0132114c4272a5107ce009800d003e075e0d380b88327004c211819311fe0bf41779185034e51545a6851d13350706211844a834f01340d0c423033d064e009804d0846064c0cfc05b0895064e37d872100ca2eca0c1cb43002505664ee89d90a6e267a087c427084a1e7c3a4827080ab0be402a40f995ba29ac5078a5307f20d4c3bb883d0d71036619485570571014e0298ad8819f09f490740cd9286176c56e40cb86c61f7418d40b5944a153a056c7b113c1024e0268b5f0375019621384250559018e212950280a718e450740218d920c648ad8704802b06e4a5140138026296c0328a7b009a11bc23287c10636014c3ed8a8b0fba0ef400a82a905420a9c4e98a1913fa03340d383910e86198c5208a2905221c74114830f135e1ddc0c58a3a802b019453d801314b61f0418d80530fb61f7436e8a8b077a55fc2138021001a109400a801f03da1e7c3a486c50e2e1c9c3a38a41021e28a403180cb06aa17dc056832680c7)))) (q (q (ReplayFast.packedGroup 6 0x109423284230ab61f2400f84a9097616142c580130c02198c44484050846016a00fc0cd002a014c0dd80670f9201940c1846f001a119400f895f12e625d44b589610c021c6436984ab0cc602bc4b6401f802a014c0dd80670f92156c032801f0126060c2f2845d08de0034322879908ca108c0568a9f004229745508719077a004c3008663152e195c7cd8b0d20f102b626a80b480cb007c211899f00ca314c4ec80ad13ae004c0d384d512a102b600a80530376019c03287c913d627a400689e10da2274404980cd0a3e25444be8317031a0dbc4b44065802a27a400689e10da2007c4cf805313a2024c0c181bb00ce1c1c22e846f0c8a1e642368427084a004c3ed8601224e04444f189cf13b21bd42cb82cf0e360d5c282884711de218c24d89d718ca12ea00fc0930306005402981bb00ce1c1c22e846f001a19142f9846d084e109400d84650846052400f80ad0fb6449c05f84c7018e01944f489cf02b2275c1ab8e0f09763bec28240c7818e02b40298a63019a13644ae4065818e02fc056801f01260054029845d08de003432280cb054601948c485371e55032e18a80c7019202fc213801500a606ec0c180670e0e109405687db224e004c30080930be61e640f68acb0e2e032c167810f06ae03d429986d1295d03d61dd800d002a014c0dd8799156a03d4562410f8776005402981bb0f322b5455e80f583160fd2065c3bb01921174237800d002a191402981bb0f32292c528818b0a6e38341fa40c78306005402981bb00ce109421180bf098e109c38380ad0fb6449c0068a5f155e27645538a4705520eec18a886c817f014c00a81bb015a1f6c0a4818300ce1c1c2f9846d084a119421185510f02132c17e8aca815b007c0498183002a014c0dd80670e0e179422e846f001a19142f98799084a108c3e480130c02069c0e08ded00822b2c05f8717079202b426385310b0a1de425d88fb13ae008452e8a9710620c544e340ad802a014c0dd80670f92060c06380130c02069c0e08041017e0f242f2879914be276455480ad12c5031e00a80530376019c3e4846d08ca052425e85590ab6024c0c1845d08de003432284230026070430081a70082198c05f853d20e242cc845865d26e6572a05fc1830bca005402981bb0f3229cc4f58ad712ea0eec056c2a903d2061c392401f815a007c05ac01500a606ec03387c90ab6024c22e846f001a19142128423095e02d4263858520d6420c93f95ca816b12cc25584af0126019c0c185e5001a005402981bb0f322abc5538ab10de61c64009873b0c0223bc554865705d1007e05684a90292024c0c1801500a606ec033870708ba11bc00686450be61e642368427084a007c21180130fb614943009127023212bc6fe8dfb1efe2b2c3c084c7213e297c4ec8aa902ae05340ae80b4815b12bc24d84a90292024c0c1801500a606ec033870708ba11bc00686450be6119405687c9002618040d386631bda2b2c38b84d5096625444b6897512d602be32b82cb111d02b625e8093002a1174237800d0c8a11b423284230a4a154483584bf213d024e06680ad001a005441a818300a606ec03387070bca17cc026846f08da109423284230126131c26582fd060a035c56587810fb62ebc39884bb0026070430080410cc602bc8ef88eb017e12bc1ca40bf801a005402981bb0f32299c4b58a1d1376061c14e40af85620f4a049c0af01260034029863514cd024e05780ad002a014c0dd818300ce1c1c0068427084a024c1de83b70c6a2b448938a4e815b003400a80ac8127003405780930552060c00a80530376019c38385e50be600343cc846f084a119421181ed15961c5c31a8aa709b213540098ab5152a10a430087c9097621d4562866315a2161444b8f9b11121262057c00d002a16c45664067801a005402981bb00261f7c3ec81a716fa152c03386350306003430885c3015e004c00a805303761f7c3ec8b7d034e2cdc934852e816f11fcae59331086902be009801500a606ec3ef87d916fa069c2ad845d08de0034322842320c24e6444a8233166e10aa033c01500a606ec3ec80130fbe2df40d3817680b73efc84592ad20c10036213800d0dd6109402d91270306179400a80530376108c00981a70896182c30385fd00821f7c5be8067016e02bc0de89e6816f014c5bc40af85521a9a033c01502ed016e0c1801500a606ec02d87d880430aa452e400d802a014c0dd85f30306109c21280130c16181c2fe87df0fb2069c5be86f700ce1bb435991270e2e1e040da800d14d6279c4b78aad14a62b4c18a80c7059e16841db81e90b8100361e1862f03060054009860b0bca014c0dd8799001a27444e783570041003636483c30c5e005400981a70306179402981bb0f320134006801f07de236c446873b0a0602ec0dc858e80cf007c00981a7001a02fa031c053002a0aca02acff12416224a029c01500c6004c029800d003e02dc0eb845d08de005402980af0dd6191403180b70326019c00980550fae0f4402680f5106a032c15f82b72b4214148608358819703d402681b7021e101c4698333141e281402e822109c6410c065410f809a108c534810f230a266a07ac04d057a0e6c13740af802a014c031819300ce01543eb83d10df60134236845d084a108c25d852b028a06dc05780f515961e04263899a80ab) (ReplayFast.packedGroup 6 0x564c79d432f957e3cba195c00500410c5616891d2854f05041fd8afe844f09a49d341bd8afa3ada07ad1210fbd03b6142870b26290086218802101da026407a94eb1dd103d607a810f88fe34e4775810f00de19f4a0f8ef11126189418c410f98b206e425481bd1de103d677791050572488c3618eea81db03d4010958304c2010c23f938f01da089a07ac8d32b05008695386810d2a008408780f51c7e39040dc81a59a7238e2087c68d08623cc471e810f054d008634a86810d1a10c4953809906660c547998f3503723ca4911842b085a12a42d281a51e42008469b8ec686534e3c79043158d2a11fc18a832f0c4a34e41ad832b06510d6e9c78f1e865f11fc19743158d2a1a34018847906a218941ad842d0b4a0c521adc6950d1a00c491186c31aba0d6619f8f2e86a335bc79d833f828225ea199c43101323cdc79c8331085610b469c8f2b004a03ac04f84af0de1027e082886f0282027c0b584ca8663488c3618f2a865f4e3c7924315a4de0c543224329a71e3c9a193c2b91ddd0c96469834486470504696431f8e8a1f6218ec1af18b10c6e31292888633125c01a90d910fa020498582750292199c21b91ce862b1d8c13543138c4a227a180cdc925490a2e01a90d910fa0204145930a85f723ec3be4045912a225c8db88f500e60a9402242f788fe265205bc0b7100d0bbe0a58339023e042a175c75718f225ea174c6951d6d0a9e15395ca85cf16ac91b42a78d760a9a169c49705a50b8e01a816285bb0f7498f42d58d123c9a169c4fb0c5a05da164c6731e490b06184830302e6298215fc6891c810ad6126939285270b3476541eb9c5e3f540b18e30829f0ad447640b7902a20dc085409981320a4c029409980a600d42bf8b0d2b9602dc0a5814f112a224c15d823321b210ac87084ab03d622cc45c80990fc10aee82793f085230a4403783e900850ae634694a6856f0de479142b5848209dc92942b38d1a403a0ffc09d1dee07fa156c49727722922154c62310a10a9e21590f31c061fc2151c89711ea00bc9558895112608cc43e842d1a6210d2150d4430fe10a762e58626852715fca2295ca821f225c47a802f2556043a148c3e51b5902be24b8cff21f605da029c053015e1ac476941b7867e26e2057c0531da63e341488053036e12147698f8d048a54dc1a28fb10afa02ba0dbc053036d0a466948fb2851f00d423f93248517052413a8e80801b0034318427d801a24a2068c00d01a106a600681a8845b00346d14229801a4b8a110c00d16150846006872a841f00349ba41f5801a07d20ffc00d0e5d07de00690f482ef003423b4023801a008a029c05323be014c33981771dbd03363398ede80a703343588052836b15dc7e64053819a11fc0298f97148a4b4c952405380a603340da80ed8ec611fc076823f23120d144d484a90ab649f2076c40f112a572c2ad80ec836b0de40fb8f90819b014c76e81b5019a09a423c876326f23b7ca2192bc836b07fc3128ecf019a11e43b190570c8a08fc2d281b483ff3b7c3408ece83fb09d419d41f7848a560a0f9c3791f95076e1249232816b1894ae7405380a61ac40ed80b51db9064e006821d0c4a00945858497001e006403080e701de56ec8b895fe816b00d476880b5017e3b7c0c9862508fe06e424b8ee103075194af140b5806a11e412480b51dbe060c93741db80a6076c06641e984c246c20edc0050cf216b493291ed10f650f440192230d864c9c0c440cda9d63b5a029c26b03b60334124808f03d213dc04e813b20523bdc57792f9068e014c5a086a9165a0dbca9682e483d3143419c8b2f0696448c4f283cb0d522d041788b3105ca55e2066c47f0086141434a82c90199076ea758ed7254e3e420ebc3350aa5070e24294b283831b0c88241bd970210aa0ddc68d0a0906e6312832a836f12149c78fae8043056c01041b5a62e10b414f8cec83633e643398f96834f495c916419f895e22620c9cd391db105de0bb9104831b00bc278886f0b0a063492d40c99126032443e86f51f5506360a484bd00fe14e49c8418b8dfa47320c3ca9d2209060e2d2842d02ef1b0c9118ed882e3149c8fb91e927a2471a0b1c249016905769d580c9805e11fc44a8893112e436443e88f521c24c2c7d59391008a07ac1e280c904160bb4429881f117a171c2cc8851275e13b40b14159a9da22520abc6851db504662ad806682234e3c76b410f80822254449823310fa10b48df8faa820b13c49b240f5a1e61fc443e88f5112e1fcc119847f0932574c21540cd8d2a1a0476f8fe100ce09142e240cba3aa3b7a063cb81085902fe11f80b58506041491940af8bba3eda056c7452515024e09989b880cf1d5c23c80ed047e55244d484710be1014630f910510f221c43f5880f00a21f82032c7990b25018e3d087a7172d01762628dda80b711e46ff92dc80a70dd41b88b40809b00340fb81fd0045007e00683db0351006e27391ea802b00e40ff4013881a1f7a006c00d009a05c402e8012801b033402980150376007c3ed80930306019c383845d08de003432285f3084a108c6f68acb0f02131c00d89988043157c586401b884e005402981bb0306019c3838425003e1f6c893809308ba11bc00686450be611b400d846509762bb477d80630a09007e0498183002a014c0dd80670e0e1174237800d0c8a)) (q (ReplayFast.packedGroup 6 0x1dc3fc90d906e1069e010806b016e3b04130862507060c641c840b781fa02dc0dc81a7073e008478980b5816a360a0d3c02100d601f478a8f13090e056c19c8127006a069a05bc62508f20e0c107849701fa33fc010806b073e0ce412483a3233a3b540a580b7187d0e8e21880c711aa112c4f28a3e873f00840358123014a01dc05a87f88633122c18c438380420e7c1c18ec11ee20294ab983918ff201ca1c1c021070600d4245802100d6048c052839121124ccc03b439f81fa00841cf807d1d810e7e07e85e5000a00841c1c3831e290e4607d9280870b049c76040fd81fa0e141c8814f804218940a784af085621c41cf83691da90e7e312836e829f00847608625095e0e0c2158f152b9e21c207ec39100423b9c1c880fd08f208a40108f15029e0e7601092ad1da9053e27b848b004204dc6968f1d097e159c12088ed029e09dc403880b08ae20dc458853f046a0e660a48335022903f61c880211d8200d42458479004218941c18f15092e51944108871048223b413b8807101220dc0018881085608d421984a9020203f481d88c31da906fe0a981be87234a9c1c84383806a0e0a1c9c23f04b60e4a17ac4790c8a0ea4292407b84d601ea0d5c5a5063501ee46a862508f207dc96689e500d6083c2c38a2f122227d48cf83e713f206ac03d8419239e22fc17a9184872b09ac517439180420e4401a848b072a3e3c23c86250f2601ac99387f910fa0c6421984bf20050e5631284790112083c80180351b4208fc1308393a0ae01aa1c8c3850c4a0084953922f232e21c4092812b1ea60dbc7c74389954a3d4a1c3c09d02664b121c2c0211e2600849539000815f0b4c0574383aad64a3a1bdcf130caa42021b8d5cf06e10dbe86c94652616119c6bb41b986de06e4002836f006a122c992437380d604bc973436f80420dbc78b4371806a00847f28c3f1ee10dbe01a862500420dbc76a926510e24364a32930b08ce125c0a48f1524724a3c760436f8c4a45b41b4c03500424364a328fe5092e3c520dcc02106d2401432a81b886db08041174369852a00841b49081259606e21b4c62500422ed4257842b10e221f490895cf2111024e0a4809286c301b404e80228373008478b8ee7004200d424588e5101222049088f1503720d821b3c44916650d966dc866686b317e45c9435186a20d6474b43639dce0d863488f1c86b30d441048e6c86a3081c1069004866719e43478eb68663072c0e783ff05890cbe73786951d4d0a2e238828a8533051414c4069810e03ac034432b8d26429204fc0eb013d0ca6127959685ef1a4c55542e3848a565a15dcf0129e23b2a154c4791bfd0a9e25c90d685470a1c14281730822559c81442a18292052ca64428f8d1e3c9a10dcaa51d9907ae46a84152afe041443794d502d61c2cadd93150ba6433a0e0c68f1c81069625793c2831b3c843498ee8821f12d4256888e81931a1471e404f809a2632010c021009e4134878404f8042013c2b8810e818713ac15440bf8d2638ba027c0c9009e02fc71f80350042499408782f710e2156c0618e38821f2bf493240c98192043c0278021017e3c943478f27037234e478f410f809e00842f2847f0862499434985ad089221c443a82bb10fa225c02993eb0932043c26b84d909a2021c5bb8ae728a62db20c3c33913e903260278021030e032433c8f371ed234e44498f2b21b221f498590e127d614bc0a48275097a170c0c6878503431a3c79c418d892e1564238866c830f013c01080c91e4619e43478f371e7206840aec86f020a052425e8d85261503263428020818f021c15340bf8cf2008204cd3852689013e14780208083162c730402188fe10c4195809902fe02fc0108d5f0082013c79093ab154a3b1c27690f70191013e0208021017e10c4195809908fe13c42c3804f1e66125c543818d1126507c79a404f89e20504339867d1e6234b479a4041804202fc1958ddd1e51008605f804108620cac04c817f08fe00840ae8187009e031c22586c3092e1894151842b28ca572c3f884df2061013e1958431013202fc010815d09e2161c0278233242e2fea0c3c04108fe10c4150903108960a8cae5944310e237420c1c4a917f5057623f815d030e532a0aec15d08fe161c0c38f37031a030caf18f3882bb11fca7784990542013c81882331ba1031e23f8d691ada057479240c3892e438a010c32b08fe34e41ad832b0862026405f8d3900420a540c38f2b03da11fc6ae94ef283e0d6205fc4310656026401080bf1a723ca423f8e3b010e0ca40638f3108f24b3491882e31e66189424b82210452030c425891d06723b1a063c67303823cca05fc4310656026401080bf08fe06940c18e3d052a031c9c78e36818f10c496680c71c7e189424b82210186522c425844b147d031e01a80c70b4a07aa0c1c1a50ce6070471f40bf88620cac04c802108fe0ccc197938f006a02fc791953d1df2058c79286250372125c0c18f268327579479340bf843a11fc1b0821d010e0cbc2c38333066202fc14a81ed06a20ab40c940bf88f200d421880c70b4a02fc10d43318c7e10ac438833128863cda197c47f1a720d6c10e8d3906663caca9e818908fe0b8c7968625065e0d86a0f88950466190a197cf2f065e567c94443338d12441443890d910ea225cae58565065e19cc87081c104ea) (q (ReplayFast.packedGroup 6 0x15c03d84950c4a0a540438269044e414c0f68cff058a0a145d280f1007a028203dcdc5092a18940dc8cff00f6026c0e9cdc503fa40146f490812112095c25784e70aba4ecc09281d31ee507f696580f32002400c257855d01fb129c0e98f5281373c5c5da8ee680f725dc043826920a601ec1628ba480af008c03580271b8a00ec02b809b01fa4204130937c81fb09842d692cb23f2400204dcf171dce082412a941c80af01ac043809b000a021c02b40d184ea0c4a04dcf17049203f2011c0270046371401d809b01a207a623c86250f250346266818701a2063626682f6830f1d8c0a192cd16060c6c2c5840d19c21f6c3ef85bd0b761e1c8ee80ab0391026e013802301360e542428b031b8a061c17b824b00e646dc44a9537031a08842c388d513ca09ac4fa8a030afa3bca0c6d41f2161061e17b80d195b63bb2057c22111aa061a04dc0270c5e00c400b8022805f06349644017892a189467f8087007600940758141236620fc10992c5002e007404d80d0804700bc011862f0062009c0578dc506f207a480782572a6e1a5484e81b9215107a6349926510ea0bdc44b81b927ca40320e9c135004a03ac95c95fd1a6e0274960816702ca0b7c35a943b007e0c2a057cdc5092a18940438269044e414c67f82c5050a03c45d2803d015d00be0118027005e074a0f1c12303d1074e6e2848506f2092c03987fd236e21d444a926520823df4a9b941f213a42a40fe831280af0db48d9402f804e008c2428dc50076015c0178379049601cc8db889505ee507c854418d84c2146202bcdc51182015c1bc824b031a54dc84e418d890a1a4c1a285652019015e317803116a6015a087c3791dd1008e01180271b8a0de40c640c386f23c82011c62f0062009c24a8625010e33fc0118269044e414c1628285174a03c401e80271b8a02be03d80a0807b12543128cff055e05ac26285d70cc200f42ac801708be51443af80ae8143021c2c695068047009c24a862519fe18bc0188dc50076043c0118dc5007602840f18087043246cc10080c3283a3bf2061c36f0ae2030c27681d31d8d086604384150b121e149c291b283c71aac18c41d38d1e086a087c4950c4a33fc31780311b8a00ec0f18023847e008c124822e8047021c1628625268a084c10c8ba51eca0094909809b12ca405432481d308c6008a050c03b005d015e0368087058a12543128cff1b8a00ec9a28213174a0594050810f269a40741a38e670046514402b87512872175cab7422f8a323bf20f1c087005e078c77e80fd81fa50720f1c087236608041b7855f09ce030e257819f114a1eb41ba81e280f709a4a088965027e533a017c02501d620fc1c340278006189401380c308f200bc782879300063c143128ff3072601ec117905c80f7000c03d8ff2845f01ac03987f9045e50347b5422f804a03ac5599178805f00bc0618003004e08bc23c8625032f1e4c125847900e61ff443a8196845f3b946a7862f006208bc0a1897b0d2a3c42117cee508f2189477a8255045e3c2411088d503ee3afc0c3c26b13ca061a117c4790aca4e6444a8233032f10b42d29128805f000c013802f0186000c013839f00064a643fe91b710ea225421685a5090a0c6ca0f83a28187009c06180031e0a3fcc12b937d20b503a619a92d88187000c01380690006030c1bc8ff504ae54dc34a9067037241ba061c0030c4a092c03991b7112a065c81584852a6e507c833906f1182227c0fe8f6c80d30de4783402f9fe63c14965905e804f000c01780690bca0e9c2f28005010e121410e8d4f01d6050460f91b307f607142548027246a0524061842a80d31894017913300061ac47858ef50b5a092498b820100d100be0438003005e03a437e86f91a9e377c1ac822e805f000c2f2802f074f0014782402f8bca0014a9e8f071dea00bc75f83a5824e0e0a017d53d010e00ba074c29503da000c22480e91e0a417c82d824b041e04940848f6a81d3021c1d28269058a03a21d2c3a5049601cc3fe887524ca0de483443a5810e3c2c77a85ad04924c5c10091d71b8d0e8e037869320ed0e7e78586931dc90da61068368872346c41c88fea858b0a1c1fe82c4873b0c6c51785a5047e46c21c1c4ed033d0dc6773822f20090b76773833b1ea50346075802507f6071406882dd24f10dbe77c8f2106d30924a0e4319933a3c7c70a8ec4841f16b48d841b98eb2261a0a7c5a529cd043e323936b266903f610091b2818709d490640b78b0e29e205ac0252b8500be04e8133043a00940758d3723ae4b0411584bb068e1282001c0b7004200bc76a80fd0c4a000c89983191e2500be07e8625000644cc01080b71e2602d401080b70c4a03f400191331e2600bc760836f1b0500be05b80211e2a189407e8003226606e4245953d1c6a00bc7898d510ca24a3c0ad8807101249641198881085a10aca0c80c3021d02de07e8625000644cc05b40038006083c010814f1e250c6625783692485083e0018370816f01f40dc4003816e01b4010862508f2083c18c8f15073a00840018f14812b15bca394003806a484443f88850006203404a898326150c6605b802101fa0c640528383072313dc08d94e720523bdc9a68346870701dc0d3d5c10ff102de01080b71d82069c1b8c1b9063301f407e41a7804201ac05b8ec104c218940d3919d0a1a) (ReplayFast.packedGroup 6 0xc03483791d12361c7fa40579a5e225a013c15b0abe4d0200fc0290abe3fc49a08895112e057c0b0823311ea10ac67884ad0416080c99d401781a6009c00f8b0308f201ec6e2801700ae046c7f584cd0ec6023c02f82212656022440e84a9158624f4052811d04ae3dcc2d68102814b3c5c3818f1c80bf2c0c7f584cd011e05d45818dc500be04747a992cb1ee5017e5818dc51e2e3b0478a8ee70b5a052c1048b1b12122c1c4d99121163a15a458c8b130a2e017c58a84e115c5015e0698027003e2c0c03d8dc5002e015c110850301b202941a784cd0ec6023c04489051282095c48883a1071e0e6c48c891d12420c3c36a871b07d61fa2052c06b014a50143fc90d510021fac10782ef1ee503661108f171d8216b40a58097269a0364266915281b30884035834b067209244fa89a70c8226b498d8a2312b604143ba4057802e009c00f8b0302ea034c03d8dc501b216b402b84cd011e47b4760814b028a2baa06ccf171ee6445c8444057802e009c03d801f01a601ac58181751b8a03a4047805700d63b04773814b041209541f28b071612036458840e9802e009c03d801f01a62c0c6e285ad00d603a4052839081d33b0478a94f125ca205a069c01700f6009c6e28fbd003e2c0c76a80d31fd613349658f8e81a7005c03d8ed5004e37149738fbc803f007c03d80271b8a034c0748f1321023dbc2d692de81d3034c00f807b004e371400b80e91e2e3dcc200819b26ad03a600f80e901a6007c03d81b31d81034e03d80271b8a0dec00f807b004e37140698f5f1e2d034e00f80d3021613f4036807b004e125401d8625023604ac0968d5700d65724012809d023e084a085c5ad23da16b406984fd004e01b400f807b092a00ec3128d570aea228c012809d0426042c03581392b92047e1688ef7257e05bc22281f50a9a19b2085c02700f6125439b8f1d0f0a4afc4c440d3803e01ec01384950076034c0958f1502a6139c2b1821322da123c31290d91116020c2a082750ee24afc33640d38b5a47b400f807b25ee3c5200fc017004e371403d8fbd0b5a3ee476a801f13f6143200fc02700f6005c6e28fbd1daa3ee431283731b1a364424a803b00da009409c809d04260b4495f84450cc6199c069801e80f7009c08f8dc5002e121403d810b031a02bc1258761068a15f47ed418d8bba063407d410b80f6009c08f80170c4a06ac085809b1b8a2c0c686932f000a0e7475e90b10d2a405a0d5c07b004e047c5818dc5002e042c7e781ab099a54ec7ca41ab8a1a3e946868218821711e4312879301f712142d6802f145e1d5c6ec407b804e047c5818dc5002e03ec085807b1d8e052c70b88951126226c11990d9104e4acc9e3831b04ee3cd477684cd1a1a24b477e410b8a1a3b6c34992651d9e21e426687eb1da2092419c823504ea1a3c1898ee081f7009c08f8b031b8a005c0ba810b037e3ca47c0856d01f613340478b190b2606ac9ec40fb96063b1c68680fb207106fe00b80271b8a047c5818175021606fc26685ad0d264f6477541bf8b5a49949ec887910e23b140c4868f0fd643547978a2f047e0bba085c50d1db63b642d68693037e4994767887910e2133441587eb21aa3b443478ee1145e0c6c3ab823f269a0d2c19c8c4703c20dd40854219a81e474208fc0271b8a121408f8379043201ec2bf8005068a095c807421980f63c82109c02506c107f6242935083730094068411f890a009c6e28017023e06e41bc8fc70d2649947c888750d1e225c7e6849908161d643c2855b0fb507a679f91210fb106e61bc8fc71f42015c76b411f802e009c6e283791f8e49ec7e240d1a57e0d82013c017004e034207ec85728d503460018f051f5a1894125807310021fe43f590d501fa4174068847903ee3dac177879300d503460018fad1e0a092c6eb8dd520b603441a7812b049601cc3ff910710021fac2ba84af2332040ca4b851508ae13ac27485b30b52439411d86a50502216ca4440d180063c147d6905b01fa4174035812b00e61ffc8838003095e46642bd845720ca034487240fd800601cc3ff9107104a1ff443a87f921b2054c247808304ee3fcc7ce905b099a01ac094809520ca4acc18d40278006005c31280270372000c029862501fa11e43b186450b4a56fa07ec48501fa047a0dcd1330372092c03441b9890a047e02983790371009e00b8003007a014c3128485004e07a423c81fd0426046c08f81291d7e07dc27b809d25f24d2a109c479090a086411495971e223afc70b814b0425086624295971e123c440a98e170427462c49641fd88f20c6c3ab85a5109a1214acb93d91e1107a6001803d00a6000c24280270372074e0968579046106e6acb8f06830f16b486840fd8496090477240e9849604ac10740af849656ba03dc57f06ed00f612590a2804f565c77a4023a102425489c9088802f008c0138dc5007600f400b84cd030e07a403d40a1a72a1fe43f590d928b603ea04dc4790f2501ee6e2809a802f009c01e8b030046371400b8395013601ac13080571ee6048c8e887f901f602bc84440578b5a09848864017804e00f414a81ed002d00f602b8023004e371403d803d013637140e980a1200a420484a8257095e15cc95288010fd603a453e8f7281d303a457840a1a59603cc03790010ae612bc07e409b86c63c5a01ec0270046))))) (q (q (q (ReplayFast.packedGroup 6 0xb66ce81b4805709dc014848f19e220140404027805240ba00fc027003d005e4748072800700f400b800300563a1c782802d02163fca016c03d005600b4001807d1e0900b601e8017000600ac743929f20bd00ae01e80170c4a125403485d113122eb40158d531c6a00b4581811f1d82003c00c884b088a233c4f88ee7099a02940358f150672029a024d22f23e6505a016c02b007a3c4c00b8e35005201a49548275245e21e443887eb21b21f8401689491daa00a466f808108aa123c11e8f15066a04045788ec0805b00f40158f13005600f4034806b0492005c71a8029255209d4917887910e21fac86c90de8057189403d809b00f601a401e801700fa092c24a86250ba22eb44c492a904ea18bc14485e50ca200fc1a7956100e620043fe8841105623d443a8089040e505c3fa89ab055600ac016831721a2077436c8849108a232434b879907c60fac88887e31b1e0d3cab0807310021ff4420882b11ea21d402480db21a20774188808905560f8436c813f1092072446485450d2e1e642c64089a45e400203dc069092a18942e88bad1312005c03d807d011a02241358a2f042101ee034803d00d6098400b9327255209d493b956080d300f400b806900f638d478b80b71dce090468a8e34816f13341b4806a80f7005c03d803d00d202dc736825706a2061c74b40b79d2e16b45818e49099a078c035407ba53e005c01e806900f608941a88b03200a3dcc95287f921b2023448693bb0442422203dc4cd00d609845a84069807a005c0348e35253e3c5a034c069002e00f432a8e9680d3005c6c3803d06a201a4932887b10064a941b84069a102401412b937c80bf1cdc08983e9029249441be403d80be005c001803d00d238cc03d848500fa39ac12b83450d2a156c0338e90812b054c094809480f7005c001803d00d23a2c03d86931cd501ee00b803d000601a4719805f099a03ec7454069807a017c3178031002e000c3128651092a2c0c0348d171c5601ec2f292a90ba22eb4331811f1096003c22288cf016e38bc04683651272242448e81e503de17240aa890d117a0814a1440b7892a18942e88663175a047c0078445119e00644258b031c561334052948b1c72029e0ad89a680f701a401e80171c7601ec05f408b821a0004042407b807a005c034805f1c762c0c2d6926510f221c441587eb21aa070400b84cd1c6238ac18d8a2f0eae4d3411f834b06720bbc0f08e2d082a050422883c1197901a624a805f08f218bc01880170c4a01a42e88989175a047c03e808d0f260222034c05f007a005c034808d00f50226125881280f72c0c312807b01d2022203dc4790f261204125834500e6156c3fc806705ee01ea044ce7125963aa2034c06900bd01ee727940d1cfd01a626680fb000900f602f8017007a01a403d800301123c24014862f006240bc029808b1d7e056c9a0855b0ad605041758f1081173c2427b85651aee4d02044c00304420c74788844b124a15f405b808a80f700f403480031e16017c10685ad0d1e3c44517823f262d01a601e805f0c5e00c400b8625092a01a42f292a90ba226245d6811f001e212c22288cf00f609d400186250ca202341b28939121224740f281ef0dea172448688bd041603144a2407b8ba212543178031131218945d6811f001e00649548275160613340528089090200a403d408983123b1401485b9067245449ed406980d200f402f8b03253e3fbc7634069807a017c00b929f0c5e00c479480d3014e00a42d2827504fd00f602f803d0bca11e43128005032d00f6034805f0006022401e80d902bd00f624084cd007a54d20afc10b1ff10226034805f002e000c04484cd007a2d42034c54300d1042e01491b880d3017c0348017011a1254317803100061894328810b0bca4aa42e88989175a047c00789391096247414484450dea07940f788cf0b92243448488bd041603141258890823f189467f847902ee0844979831a8217017c03480170113023400b80e9253e0222074c22108a2249206cc24b041a43442d2831b05ed022680b8257221a169418d8695216101a62a180170c5e00c40348221001e006405280d30b4a18bc01880690442003c00c80a5099a02241069338814f034c110800f09e212543128cff08f24c7c333878b0bae029c3ae86eb08a214942a291fe81a7088400c800f092a189467f84790c8a1d743a58215014f1b14260845123fd029624a862519fe4aa42e8828713120abc222878b1a0256ec26091670c220a74384408989e212541108b0308f2189412580730ff246dc86c8895090a00a49cc845300fe156c13a81490aaa0c4c333855121821c3421d8a83147e1eec7794069899a0a540c493270ffa23d46df9327236e22543fe88f50ff243643178651090a00a42298cf1243e01fc13a81e704164aa47048e05014e25e202fc01700be01a404480a50caa034c74f80052a7639ba069c4951d4217444c48785000a0cba052c0690112017c94f80292372001480792a904ea114c2dc9214811315c40fe806980be005c1bc8e37090a00a40348f1f253e3c84954827500f74f6c86c8e0080d300a4242849500d23c8495485d104ea26249ed8785032501a6014848522061fc486c808104ea0c4c147405f802e000c02f8069254a1ff447a830113423a22034cf071c6612145b2405f802e) (ReplayFast.packedGroup 6 0x64a03dc67d1fa500b600587990b2200b4032807b010a025483f8f1502564d5c40087ff10c2209406c81890e6e49ac272809d049e017a06cc12b04d204e41258bde812b0214032800301b1021600580650006021203dc00b0f32164401680650006021407d81890d56051c1f48c0b0f2a01ec614832d08360f345f7865d012a423207dc0030016019404287990b2200b413480d9211a41fc78a93cb025604f43ca80fb0496329a09ec12b027a1edc935413d84d2092c64640fb8f3a194c32d8dbc81b319f404acf2d2b724282042cfd30cfa3eea032c08503f207742b7809500161e6407d8773027a0534035841d0522036433f8ee7047e1e64148841d09ee0194001820481b311e43cc8003077e324433f80d8829b0194730413d812a002c0ee81f9010a03ec310848d0ee615bc0fe867f1ea503ee2b78799000640246f88df51e360fac0a68f77040603ec09e420599a21ca48ae82f4827b11e400183bf027a01ac20e825b1921080e0019009029a3ddc1f58df51be215bc3cc820301f708fc03987ff104a070407d806a84070fac3cc813d00d61074094825b191a2f64290879d191d04f623c8763055204f482b8647061a1bac963414da926451ca0040fd8ffe209407dd50528f9021604a81dd03f2002c0328003010a01ac07d80fd047e277a07ec003010a01ac07d877307d211e42b78799077e03f207dc3e90ade3c6c09480710ffe2094a3e8149029a5612042c799000615bc04287730b2603ea0fec4ef029a283207dc4790f3209a41df876328a23f542928d0b0dd61ebc07d84031a110216134808481fb33440a980fd189d07e60ee8095000607e40fe856f091a18841618f1309ce054c50641fd800607e42b790851e36139c095848f02a6373c03841f98ade1dcc3ce90851e36139ca0a41dd8016025476a800305863f0204ac69503ba025400580030cfa3bc4001868f0cfa3ccc2b58edf02a64d0471f821d03f23c041f480211e1e4d0471f80250d7e036c9fc8e1683f335bc0da41dd812a000c0fe41638932224c86c8cea812b058c0058799000619f44168f99222e3d6c0e08095008507062c98e60812b02540949406836b09a40c941638cfa002c24080030d1e0014809935f1f31026e0b1908c810b000c6fa81928017021404d8003211a002c0b1c67f2005026e04d867f0016021477382c3013504261418db68137021400580032012026c78d4107a54a1fe486c88010fd6095c13b833b046a020c1cc8f768137000c049d2a50ff2436440087eb04ae123c13b823525a2020c19a80931eed021600580850006008a042c003001619f434a85431de1008e33e86952035007e1bc90128017000c00f800b01363c6c6ab80230212041a011c00b01363c540018f1b003e008c0358e350052159c24786210506092492a808502920b34760409b8016000c00f802302c606d46ae8f2d0312026c0848e38836b000c33e856b1ade06d40848e3e836b4d040d6c14902b60a4a0b1c68f0cfa3cca084c087043a03ac0a083fb236648d40e281f9052d026e0148162801701f4005403d835a01ca005c01f007a000c011806b001619dc04d400b84c2000c6fa9093253e3a6c10781231eee03aca73800b0212112401d8212807b01f40e040238f321d8c899814304d21024a2e8729253a00f200fc003003e06d40118f131e363c5427381dd2a7a068c03541dd804606d40018f1b020f19dc78b4023836a007c3cc802320fe041ca9e806b130a1cdc09784af2211041e0da802320fe42240838372804706d40ee810700d601f43cc8677004507760da8003210a0774083806a836b000c0da81fd8cfa07be1bc8f24836b000c08381b50cfa079e1bc90a0836b19f49b3904504c254da083c01f0f3254f408340858922056c9d488b50109068e248862105060924920401f803e000c0da8e351e263c6c78a84e7092200a43108283034506d603e81b4803f06d42f280030cfa007a0f2c3791c6d007e165801e83bb098489c401f800a38fc6b68f25003e3cb20dac799020e000c0e0806b00464a7c7498e951d36508471a40238046098478b4107836a041c204800322ba0772083c40904d206d40018106836b000c0d5800304d21024323934d0f1e444c01e41ab835606d48498f17169e40120f1cf1d03c32d3c84d41c18006070203dc07b0f761ea461c4107a26a041c8b041dd8b1a2d2a0e0c68f0cfa1f9a0dfc1bf20c5055640c8a6502a906fe9538f1a836b19dc348900883571a5417b867d2041066e22d8daa832f3fa4a68419395ca0a6207dc7b701f5063617f859e830f124481341798ae208c20afc30702bd0586242848f20b9057e18182890315055614f8b44805b00b40aa815f1a6a3eea016c02d26c23f0a0afc56f0ac23ee20aac5830aee15ac7e24117822e1ee208fc0330fb1045e152829b1645044e5a08b2d06ba2cba086c10d02260dac1af8b5482272cbc1aa8b30821b2bd4577835315ed04065ac8b6306ae2e2a07dc79d0f6a3342074cc1507be3022031cb9b00c62c945b340d9849e3b9a069c6ff2811031604e9377022d02fe18f928b0fb102ae98a80ab0a9a07ea05bc1fb051219a2011c0231e2d0296052806a814f0f741ec8668814b56441c28f128137001478b40898f0a16243ee407b984a1e8c6144069a1821f642c6403d99a605e41a687af19a9)) (q (ReplayFast.packedGroup 6 0x3ba20b2c1cf00ca004c001816502ce18bc01881410d0235bc4bd8f3a82cf019400981e702cb073c03280131aa63c746ab833f00063c5478d8f13095e0594760815b10e636920b2c0eb004a15742738d571aa6350c0a4816702ca220c8e286bf1e09073e03280130006073c77382059dda19e477841cf80ca073c0098003208e14241028c450d023cb2102c01300ca073c0f3c0030d0207ba0e7c065002604260018f1b0cf63c5a03dc02129f50196009806500f604240e7806e8213019403d80130006042424281630d0242da0e7c58b090a019a0b1c58b00cd042600984810aca54dc24c823f112a103c3b18757153101ee0328013000601ec2a1901b26a64032049d38f0cf2403a03dc0650026000c03d868103cd01eea9d80658026000c03281e300dd019600180652012400cac690010b1611e43ab8e251ea613bc248810880cb2d3c00180932119012610b91c5136e01ec8b380490d89004e032801b0026073c7cb8163040a39cc0139006840b401c7778f970ada120488b8f5909ee101425481dd827607e20e7c013003601bc0328163200e3bbc2b28481080a54dc25491bb1ae9058e009801b00ca401c9b3901082b3203414192d0808b16ac022410f81fe4f8a085c565090202a607f8498808b187c4434013803601940858481002602a4767856d008a058c7174045804200aea5b8ee48027042c032802b003601bc08781cf23be159424081ed002612640ac8ee88027004c8dd86e10eb610342c587db0be6050c04680450382072cabe84ff068240a438584b70f2e49cc90e91dd224d073e085801b02fa02a603280a90215043e032801b00de00ac087810a82fb0084772410f821e46ec2548481272d043e087868526ce00f2087c021090253ea085c01b23be3b9a050c45b08ce0e5a026c6fd088500f633980b28057006c032804d014200ac01080a91d9e3b942b68153268252dc717402b811e010c7738f8f04a600ac0948f5304e600f2050c04d003601bc032810b004202a477294a501420234717810f02ab3fbc75d410f8902162c09b93031435042e032801b091e3b9c129806f009a162c0218073005646dc7a98137021639b40468a1a82173b9c12980730ff2042c8cd90051b8a5764804410b90fa48447f940b3a01e3714809404d80ca006c026810f0153094ca9b40a19b8a0ae2026c04320023b9c273812f04a6123c3df8076808b050c2c5875b081a072cabe87db07ba05f201ec13b15dd00aea0687f921cd006e102801b007a0554032802b1cc638f42b684812a7100ae2408029205e0904a9a8edc8037019400d803d02aa0814015804d1d6a3ce4014804527c901362c5808d004237b408581dd028646ec3ad840d0026028427f8c792a8e55f40e7870b24e601b490e845b061602a422280b30099077630482730aca2ce2085ce8d02163c32015c1dd00561a4c7584205807a01940aa82050d0208246e2953b1e6d0826010953b1e190816349953b1e610556346803c8143050c2c5840d039655f40e7817d1aca370c0aa403d80ca53640508fbf1e32054c12b92a5007a4e545c387f91d3220ac83090d921da489c8488dc5212d028603294d92132006c78c82051eea091424780a100e5081678c82051d3202341048149048a00f2104ce99026e162c0e581c7081a036c035825b1121081678c8257254a20043fc882b21b20b340a4930b1b4a418484b8dc50409081e2d894e1261d02d618480b483f3486c77b94cf02f5026e04d91f68093173430740378b16478c01b91b28037006c0328049210612141038ea30aca07e2103c02120d61a048558dc50655012603293670091081687690908093019400d820500923a62102c48f09ce2da484b82051b8a2ed48484205a0c2080e25792692421006e346801a827b1254a74401b827a006c032848f249a3a4a024c0290091006e00d813d02c31a1c33a90811b8a421209ec06509ce123c09e401b80ca006c8ab905a8037019400d816109ce04f62d8813c83fb1f7c1e887d6803701942438035003618cc01a84872422006c95d83aa83f3239c24c41dd840e082475841c18b16050c20680132376514c0e740138b161d6c009414d9a523c4a09ec61f2932213a095c335075900e60588f04806f00e401b89b6810b199c053912e80f71e0c3ee406580ca021403d9515203101ee042806500f61a4c85740d9914a18cc443409b897212dc13e40958c560962042c08500ca4064775809b2b3a39c2042c0d9010a019403d90b51e56025475586bb085612a48dd818904ce0dfa07ec0eb0d7d0366032807b06f2427a04ac02120e23714a8c408580ca021404a9018813700847fb8dc529fd02560108ff71f2619cc80d8dc526b239c2042c06500f63f4401090710d0242cc6e293591d5501ee3468065a1165364801402d8492092c7804023805a0194001809b005a000c0328022805b00b4032800b00f63eec78a808503120fa406c858101290366032807b1e2a002c7dd8085031204a403887f921aa20043f58f7101b203ee1278b8c81b3052c7dd408580ca01ec6f381b5005901ee032807b000600b40428799001607040c4858307d219f40c48f2d012b04a407e807080f70194005800300f50216032800b000601ec2c1808503120fa433e8f2d1f0650043ff8825029651f2042c00300ca00b433e82691c26) (q (ReplayFast.packedGroup 6 0xf3c526403980423fd2015c0211e0d007e277815b01150076877850504be3bd200ac02501f90006000802b003a000c00a800b003e4b342c380390f3209ac0d5867d088e3bc4125857d192500e6021900928b23b9a00fc039003a005400080030cfa007a01cc0011dce007400a800b000201648004001802a1a5400a867f003a00ac00a800b0006124c78d92cb04ae424c9528b0f100212f43f58001259a01ac083827721b900060018f1b254a1ffc88387f921b220043f5880304ae37bc6f990850ae612bc08185a90b6609dc5368235046e000438f845508ae127443180830a22143c42c833c805700ac00e8003002a00e4010867d1ff900e60158ee7003a000c16190088057005434a8015003a19fc02e401d803a00ac01c84851dde00542be83248073007434480148057007434a8014803b007477391df200d007600a802b1e32458c34890911b8a0072015c68b002900769539060802b0054032801d005601bc00180390d023cea01cc00300724b3427885871532060c8c4403980de1a04019c379215900ae0158015003a18bc018800300ca00cc01c82050bba007c24180928067008477284850bba01ea015c065002a00743178031000600ac01c803302cd00e601d849301a6162403b4033805600ec032849301a6005400e862f0062000c01280eb0066111c58786bf11ae50e426284c1042e012486640338d0212142ee8693271e429a015c0150042007400194e5002a019400e8003090a1a04010938f0bba41b200ec065007201bc2c480f301d6005400e813f081a55fc0e4816b02da00841bc802b20223fec3ad80a11bb633740cb402b8042477c015401d807203cc0378065154a03ac00a80430112007477790111b6a3d64010848509e205040918ffb00e2124c3fe91b7244a21d444a842b093212a426f84dd299e00245ce8ddb0065007604480650072005403780210056094c03a84850076124c069858901e603ac0128685231244341a28673095213742d284df016654bc46184f909e205043a3875308c24894a67800901761b146ed8033003a168c468843b174501d60108ff5013e53f201cc015004200e434680a28073005401c806501121a342c4840d2afe01d4075813f039205b40a8816b0926376c052875b19ba3fb2052c5892afe03ac0e4816d02a205ac2498ddb065501d6010807481130de400a40398112005401c8021014741ec34990bb1b8a4fa2044c0150376022400a81bb002a00e401080a3293e3c32051c25b26f9022600a802100ca00e46f68075293e096c01080750076124c069858901d6028c2788141244a4624254952f0012533ca3391911bb602247f640a3a5961a048528dc5215501d6835809f0d0241e201cc68d002b019401c801500de162403a92cd08f21d5c712806b0006402414182dc80eb01d48004077888e2c3c056943880eb3b9c02cc075232d01262e68603037d005603280151e3a00e40b08065002a3c7401c8059092600ec2c48d571aa600940758109088e2c3c35f88d72872131426084a50c0601243a881fc80b33c4c78280031e3636bc85f40158072019403b811b002a4b34278806b1a5a073a00ac0770072019400a9087024a053200ac0a50eb2162420687db0f121f7c08d813118f20054249802501d607240b58ddb006600243708ade802b1d642c4840d0fb61e243ef811b026231e400180cf1d0a13f40b48209285e00740519533051a132c0788059002a4e8c0cd85fb286d033e00181e104ae079c09280ce83c34214092820a80ef00e4032807702c2000c0f1416189e20c8a03bc03900060784032807700721624206800301d604fc0e48149254a1fe486c8da5232e4212056c4c5098217342ea89b7015a0cda03bc06500d600e412d816100ee20043f5800304864df48424161954a000c0b041bf936e1e2405f40cf819e416a02ec003037d00e6032803900de3b9c02e80752002083c03591bb0952401c42182650205083e091838880eb04941c4405d80ca00e40378ee7200e01d410784f1201201bc1088493244a124c6d480f30cde0174802421184a63fcc0378589131e46c403b84a90ff2230c86c887d1b02231c297420fa0121244803861d20022a947a992210ff2476203acee7200e083c03a900110de0524773900723063fca03acee7200e01d4107cdc524be401203acee70b123fcc03a840d091600d4075813f039205247ab40759fe6122c4608f53200e52cc035403980ea00e2052caa5014900e678c94df1e32536c01c8f18839f048c0a6caa51ef101d60e78075029a2d3c84b414d80ea0532105caa51eed017602e8b0e841305a409a81ca82c32d3c7bb414d8cea082203ac065041e01d4841809f1b8a4b2c8484075841e019403a814d081a33743ad8160829b01ac032820f00ea371412f806511820534091919b1ee5053612f807310021fac6e280651182497c8bb8f7280eb01d42068cdd0eb6053203ac21100d6097c105807484232304052809f804a027a105c8010fd6097c460820b22ee3daa107c065118213d491f8f74841b03aca18420b8f0a1624245918100ea05243fc828b0ea90826694909683cf3ddc0678f6a829b420c0a69000839f01bc84c8d291e3902de8be80b68347139c0d141678d021a4c799416580423c3a032c01300ca073c0b2806f01e63b9c6a48379067e) (ReplayFast.packedGroup 6 0x4c00f8e47031202f424084ef00063a0c31081590e21007e007802700261ac47158e3906721204277801f1c7e000c71e82510c3e509200fc4ef090218841418711101a206c00f4083824611ca007c027001e019c00981ed23be020c2c386731c7e00660f582be801f019c013801303da003c3588e3c801f11e42c384f102822fec97489150e96000c04584b708f213c42498a49054e1b1400c81770b6a166c007934e8033124c52481770d8a006404b90510b5a015a033c067004e004c08580bd01fa2a943588e39090a157c273810d952638f205ec0bd1c6103f6009802700ce03f4085ce370207477c75140fd8d6238f40e18e2a813f2f5475240678026009c0338003154a027c71b8e3f00ab015471c40ab8046390204fc003000a027c33c8ea5025e3a0a04fc07117aa46dc752950f1d59019e01380130006019c037ce2b17aa394a033c00300ce010c5ea83831c6d019e34e8125024e38c202bc0051c75012e00281e4808705e475240278026009c71780431ce61214ad48e568087004c0258e6f000639d4717802728b2010c3b18d99047e395c2078e1e8097004c0138e572b7238ba013c0131c5e009c739808d033a004c1bc8e6f1ce601940ce801303da576473a80ab0145009e01380131c5e004c0018e750906058c49a4027802639bc00193531ce9004e025802700ce004c049848500de3bbc80c856b2732015c1a2406780ce012c009806f004e1a24777814d1f2d019e025808d013e161c009806f0afa03f40a091db2679004e02580270f32004c04f806710de052407e40b7879e1f6a033c0670096009c2428327016e12a4215919310ea225c24c8185036102de04f85850096009c1938067012202dc294875b04e635d459a8b3909be224205bc04b004e0c9c242811b232601c43fe91b711ea2254a0d849880cf1e6402580270026009c025808d013e07b403384a9020602ae082849f09e2162c24b8a490f0a21bc46a80ab0ea602da055c49f11821e1424b8cdd0fae104c370917d0155040e21583272326046c0df40678096027c04681ed00ce028e437816b0b160ab43c288d5092e230c0a0846103f64804a8e40678096027c0139541011a0c9c3a391bb008613c42c588c302822a9422d9225235209cc6ba810d166a2ce457787d109ba304a013c04b0006042c051809f022a009c0338102822b040c00180a308f2162c3ab80671c4a0554775410b8006027c025810b022a3bc47cc85dd00de05362c184850302126208ac10b013e012c9ac81151d9d042e04f804b021504562ee893482174b3402184f108f2000c4618141154a12a4696806f0cfa3bc47ad81232325027e04f804b06f24d647c8409f86f2012c04f810b0126404204fc04b06f200847fa810b20221a14339900f2026174404f80fc8217012c1bc8003032e404a013ceeb004e3b3a081c02300dd028e241848120350256097817880cf1d5c033855b093223c41a24081849e50aa025c6b1009501de27782388097012c03b8029012a020400181971dbe40bc796409582164d6476c40819e5640bc76e4077809606ac0f680770006040c040800301e211e42c587571c4a19e40a640818046020479780fd0292056c1668ecc8103050409840778356012c03b80950d0a0534a8280fc80ef012c24281ab014605440d581ed012a040c0b885d1092a020407e82750292270c0c589c10cca11d4238862d12fe04540c1855b2732224c86c868900ed060e0a0863b0a4d05c62c584152afe470424a808104ea270c4e088df08ea11c40a0863b02e1040e79681ad01f9028e33980959e56028c9a0814902b65322025c6b1012a012c0cb810300064d6476e4095809602540cb818300064a7c7994183a53e3cc204ac021009606ac0f68197012a3c3c001811e812b13c42c384931492121404080fd04ea05242a885550982060c0cd89c1028202520cdc4851e6e3cec5fd9321283d060e2c3841510de1e048e08f3722ce4b1c94440fd890a4d04a018183240d012e02591df0d0a03f49ac8eda81fb012c07e81ed0356477c339804b02061744344819b0b0a21bc3c28105219e03b415680d7050a4f7a0cdd3591dc103b64378105219e5554076409b88c2026a025c1ab090a18bc34485b1220a012c438823301b6436490381c90292066ca3b814304e1072616b942c837f121443a8233112e4f9c50d41ab8d6206aa0ddd3671db106ae0dd83790356000c79180a101ff03fc9cc41bb86f206ac001802b1e4612143428f210ba2020413a90cf05a906e69058f288357361c0cb81ee833700a43f9880719e2579c9ed419789060a0c040c02901024d8c01489450102060e26f88728117022c01082c31c6505a670b8b95112905863428f2082a3008478485652732224c86c9207277605241668ebe829b04247638ba91e5104c62c5897b082a55fa08fc0211e1904262b28f28820f1614208833682074d6476f40fda6b2014a079c6731e59013637f804c81e303c433c903281e3008c79a40cf9196487a059cf250cf23c82056c3d713021d641d740a5a60e47c430940a38aca3caa050c5651339027e3448149247a01ba049c6890025022e0108e8e811338f4041c6851c7501ee1348759023e0eca03bcf2f27763b3203ac4612182198a032c799002501762498447287200ec0dc405984b6097478c40498796)))) (q (q (ReplayFast.packedGroup 6 0x3cfa02ad265085612bc7904039890a01a401c82e300a900e6007806700f6371401c94a100a901ee02a8039293901a601c800f00aa0a5400080530d263f5c6e28fdd0d02015603d848500aa01a4469959680f71ac4034c05506f2003c01c80671c2e2254119889321b23c8c93282a11e624f1c6e282831e6d019e01c811e80ab0154358805500ce003c01c8edd010e01a415b406780aa003c01c8edd010e019a034c4090072359c018800f028601a410e92351b1257c48d9406980723cc40e081a080cf00e42828031001e359c0338f23004a03ac1d28ec9154a04cc69b83872bfa0fec80a822b13b64e84a3382e100d20312033c0391ace003c07581411f4e0fec79c868f23ce3cc202ac039001e00047cb4041a89218ec2924039a3be00e201ec86f020a035c2c287850fae041c2e980ec807300e40498041010200e4007803d00423c246e280f2808300f40208097001d010601c803d00aa019c01e84850082455c03d4067801e00f4043821d00ce1a24a169517058d019e007803d010e08741a7802501d605048d9801120b1015676c800f220a21e43f586891e5e5314ac9404189ce010201ec0390d0a042407f40398d1a0154033809506f21794007803d0071025e0298dc50199025602a806706f21a141594089850e0634aaa405580ce022402a80671a9a007c0b081a5273101560338055011300841bc807b801e3c1c6e282c880ab003c0438d4d08422dcc224803b0926034c03d800f010e3534210806702c2022402a876b0e6a2e42045c0eb039a4912044c4850ce63c0439c82630082115ca30407b852a07c4012806e80cf003c03d80750112371403381568113019c029407b80ea19cc0338ede80eb003c00080750076124c06980c680eb003c00080211a9e031a037c0870812362409f80eb02da01bca40405584e20152037c0110629015620a87850b120262021c04b0b19007e2b8857f1dad00662648258802709dc5a3400f801e1a34009801f0032398c0078e17112a46dc9528e3c8033007c0078043003e004c00780551d6634cc14a80191c7a023412291890d2a12a40518eb48033004c03a80191cba019c037407580de12142b880a880330064346806f8026007c1bc8ea280af47fc09e845080870a5434a801a803f004c001804300aa38fc732801f00de3a0c3b180571d5a12042b68013265a01d202bc0030026015471f800f048a015a037c003002601540218e651c7e003c12d8073236e22540818057801e000c00980551c7e007c00980030ec20ba200fc0030026015471f801f0087004c00180551c7e010c0378763259a3ab424080570aca08fc30a939880df010c001801300aa38fc0078e8304b6121402bc0130006058c0de83448087000c02a80131d4a010c9b38eac8087015400980031d4a38fc552804280ab1a0400740139362004a013caa51d95003e00c800f004e004c02b805500de01ec7168e391c7a02062d893d880f701bc05e91df1d5612042b6935080df01bc68c81b480df1d8c134806f00eb000c20788951d7a3ab4241867d09320464757406f8ec609a472f8481081e22549f140578032009c009805500ae1ac471680671c79015e00180571c5a38fc70b889321b22c5c0a4814b059a38aa02bc003000a177419940558026009c02a8379021501560018379013e38da025c269015a1d640f491bc808315c425785b101b1006600780270026006402080030d6238f42428aa5021e02aa020c0b704d2012c3b18041259a01d2025c04b1c6e38fc5528054809704d45528269081202b424280050bca01eca66806e8033004c013800f0096020400186b11c56121400c80ab09de159408640198026009c007804b0102000c358805703da004c013800f009602042c38003003238f2040c0b702861d8c966826903aa01d6242808b0c2a01be33c84991d5a15ac75b404b804e004c02580030216000c3588e2b09da12142b8810c8097009c009804b00dd015e35880c900ad012e33c804a80df38fc75280439ca604940214067ab7a4412007c0210026003c0018081001e01bc03380270026000c3588089092a174481480750129003e010800f0026025c02994351c660ca473b4097801e004c04b80fd022a3a0c0938188822b004c013800f012e03f408a8e3f1c72049e0a9903f162d04560948071236e22545ea81039d7a3ab207ece2d1cbe3484a9b409780de019c0138013012e02de35893491c7d025e2498479012b13dc09d81fe810713c424b82c10b0a04144378785098a13040b99449016d01be037800f004e004c04b80030d6238ac71681691c7901be0098027001e01bc72c8e471c623a0ca00814b163e1fe2037c06f1c5638b471f833902960452037c095010601c43fc90d510021fac037824f05dd0256a2c8e64810338cc8ef8e8c80cf003c00980671c6e02040018102810338dc73d8e5d01023a92033c00f004e004c0338095012f1ac4718409581fa000c09686b1012e38f2033c00f004e004c04a80671c61025600981d3012a38b208ac62105062c5c40388370479025e39c8485012d03f63588e2c817b477c7314097895e2282033cbd5003f3a94adc8e64801f009c0098067001e007c04b86b11c7a0afc09b84150b1613dc8148ef72acd02ae71c91df1d55025e27b81371a5a022c001833281170014055401f801e) (ReplayFast.packedGroup 6 0x2a60078f12814b003c84140a3801e4202050c00f210d027e0078f148133003c8474097801e423204ac00f1d35024e0079084811b003c84d408b801e3e3a040c00f1ee501f60078f7480f7003c7bb4079801e3dc203bc00f1ef101d60078e4880d3003c7b54067801e3d4a02ec00f20090156007908880a7003c7de404d801e4252025c00f20c5011e0078e868073003c7824037801e416a019c00f1fe500c60079064805f003c749402d801e3a72015c00f1cb500860078e6c802b003c7734011801e3c5a005c00f1aad001e0078011002a38d4003808d0016003c2c38141005212440108409259a3c64882887110f643643fb80ce8043003c5528ec10b0e13c40a08d531aae01ac0108f1908f225ec5fd92e9122a3c7425b874b22ce4c4c89182b1057a0a0c19c8cad0f8232ba010c00f00521244882867110e221ec78e90d90fee10540674007800e003c005c02b001e05046a98d5712f6002a003c00f0282005471a84910b0e001c7738a1b106e008496686751e3100860078aa51d82090c0354007801e355c016800f0b0e050471a8aa51d8213c40148d531aae01ac00380db00423c743388f1908f22fec974852b095212dc399874b22ce4c4c11f81db030e20e441d814911ea21d43f2885f0396011c21780f707c20e02010c587026209c40254007801e161c0a093a109e2354c6ab81c71f4e05ac78e86711e3211e45fd948f054e4b0c0178007004100be2259185173d00b60da802b84f23c62005c00b1e390056000821d002a003c0008087043a354c6ab8f05028203ac063803707f6071478a8f1d02921222013c421171d00460078f13001e3b5400780111dce00042e78e348043124c27881768023003c78b81410022009c0ea8020804f003c2d6823f04d201ac310828325de20e4414887521d656cc21782010c7e38d2008c00f0021008633b8f1c803f003c0008f8e802319bc78c400f804e00ac2f28021001e007c008804d0065008600f80210072000c787402b803e003c01c800302ce00ca013c0af0021003e00880af002200e400f8003001e3cb42b680231e7612141bc849927b23c9444a85a5102a46f4a7382ba801f003c01c801f000600440b284850afe0de424c8f25112a205441b823324ca10b479985a500ba3f547658f01005a0bba00fc2c30d0200ac1618053001e00e433e8679002205fc242801f004e00bc2c7835b0186233410e844727b2319c2d281d9237a1864a338cba805f003c008817f0072014c013803b0cfa19e431780310926034c061821d088e2c3c22084c50982173446685d5082200bc1788789017e17ec38391bd014a4b1c172874509f61cc41a18765028e0de40748ef880a70b0c3408053005719e4008817f001e023c776802b02f9014e007803900a619f4008817f000615fc02a806701e2164c797844702a631249ec814f02e9019e008857f090a00e424c8895106e08cc919842d047e169493a40558042049c7844053858619f40088485007218bc018800f0afe014c01d849301a6126444a8837046610b421585a5095213e4919823f27d9014e01080391e2212649908c58809b00e4001828d02fe003c04782771e66111c5a340338072000c778402b888e00e4001828d2865009e1bc802a802300e40018011004e00cc1618f99048a1a547f081f30072000ca9b85dd1fa500ce008807d0022009c01c8003006619547ec403385860042017c00f043a111c01d80390c5e00c42498b0f0882131426085cd08220c2c385861901f202fa013c011005e009c0078001010e121401c862f0062000c00292650d1e16b443d887523da200c44b811b00e6126411f855b0066012e20a93452afe0cc2013c679004d00be0078001090a00e40018bd5000a058c347802f1c5206d2013c00f000a0002008c0390096004401380031dbe1a04767800f00723b64029803b088e013402a8067036a3b42033c03900063b7c1418621090a092403b87fb029e143202ac1bb1dad012e0088027090a014c249800f0076111c22085d50b9a2c3c26084c501a600e4317803100063b7c340867d1d9e3b849db8110804f004401c80030195004600780390002000c0138067009608740088f251e5a080c00a8f0e8023003c00080392a7a008c0088f2f1e4e068c03c4011801e000410e80392a7a021c24280032b264d1413a80e5047e004477c9073031100460078001043a00e4a9e8087004a03ac8d98015070e0044962811b00aa067c1d284e71d8901567838f1f1bc23b0a025c00f007200040508087000603c4059841500aa3cb479985ad09ce12bc0cf88a50236012c780802d12e1015601c8003016619e40dc887100a9019e01c80270046000c03380691e76003c00080392a7a008c03c8f2f090a1884141824900ee1fec0a78ecc80cf00e4013800f0002021c001956d01e1009e00780390002000c03a807b1e4a019c799953d004e3c02033c00f0072000400180870d1e3cec20a85890102019c78040818072000c013c3a5004d01ee0078039000201d433e807b2a7a020479380790986076a040c00f0002087401c8003082a1624ac9957f01ca003c0008087007218bc0188025011501ee33e8679001e00e40008087090a000c05980551e6a188443c8871082a16243f5880f03b613b477e82091d8d01a600791e50001019e8de875901ea)) (q (ReplayFast.packedGroup 6 0xa5400c8091007a0074009844b001e00b41f5858116c2038c020844b052a0244026802916250106076807d00ba030a009c00d003200f400e8013009d00a60a580fd005201d2009c4f1092e0b0414a80910b0a04144378785098a13040b982f907b20104009866c803b00f40068019008a013c2c281af02ba520c01c8047003a4d6a022c13b264600f4006829500320244022804f805a1a2c07680c3048a4d6a016c0b7005a00a40664045859a04ec27884970b0a292402789bd08a22be45b8818f03222b9c88d8b60807b003414a8019012200f402885690b02019404c403d801a0a5400c809102760b34360876f01aa035c02b844b00c22b9c5b780df09aa4f0406d403181324ab40184033808a003200cc019006600f408380ec807b003401e80190066003c3458054809b01541f58531052a023c003814902e601341da83d9079e0f543c680dd01c22d145aa8b6b04f60b3c38e86f305da0bea02ac077006240d4066404d809a0fac0cc8823104246dc86c930b240600e2026c0770062033408e8072801f0a540478585035e21bc9eb806b1322003c8bd4033803200f40068295011e009409d809d00c201542c08033017612a40d78058806704ec04e80330099018607692a7017d015681482cd013a04ec012829500aa02ec05c84a9035e4a745e5838d00b2018c5bf87b280b34f04066405582760274019868b009b477c066403381de00942c281af27ae14a4060875305c9006601e800d1b8a006407692cb0189006614a808f0032125c01d80d31b8a00cc2c0804d020a131402a4019892e00ec06980250032019c030404d809a033202ac55b020a21bc260817305f20f640208d2b002710ec009404189e2125c23a84610c5a0102019c4970076034c6e28295011e009402c806100ce00cc08284c500a9019e278806d027602741668ef7017208b40b783f080b3371414a808f01ce006401980558b0a21bc0b983d904ee2d22019c0330d160136567804c803303bc07384970076034c278802500da04ec04e82cd1dee084c35b830b03ea176401f81d11a56130400c403d807a015405e92ad017d0156006868b003500f60068295011e371402a80510ad200f405e4055859a40a4360885707aa0c1411180b480a305d403c800d1632164c022c799003500f604f8acf00a900ce34380108053097c9ad400d801a00cc00a400d801a00cc00380f2801b00cc076800d0052036a006c045006603b40f6800d00fe371401c848b006a00f402c8051019d016624b84f1001604ec1668ef702de0164166809d027601b401282d123a606a4185836101a202140e88abb013500f66e280390016161401e8067115e1d6c067887f172a01aa03fc01101da01fc0848497020a21bc06b8173014e022423a8461010501fe00880ed00160424033c2cd02de027409d8585009e118444f82a305a256ea027c06d092e019a006c03301da013c01c8dc50019013e8ab809e801b00cc0768011021200cc0088025001607b4022804f09ee04ec04e82cd03f2003477b88570a3612e481e871301724a0c172404f806603b400885ab013e123c2b4804501fa002c0f680cf02ea13bc4418039092a013c456948d29ee12f43b88fa30c3e509c443806b095205143ad8c850d8e042a027d2ff01d90036012806d09ee04ec04e82cd03f23bdc42b817b097212dc8e983050e26461c0278449001a1da2022c033008a02a202fc1b300f90116019800701e612bc01980ff08f603b402f809f091e139c8a480391b8a0114008405f895e15d40d980cf03ee186c02f801105ce21e443b87eb220e48ec0358553066a0ad202fc1b3019e13f42f28dc50072122c0d980cf013a03d407884af0aea001c03f806b025a1ce491d82512612228c45388a909d613a42d785a710c2209c3f7805f118a032203fc035091602ac16c807e821756ec33440ff821602940178029805203fa085c94901b5042634180cc815705240a595c9019d01ce8fd930a80cf0b4c27b806d0c76140202ec11d01be0652019c0330d6202ba019c073000e042435880ad00ce047481a925f0066371402e4073800e042435880ad021600cc129937d00e6069c055410b9b8a481402e41098d62042201bc0a31b8a00da084c02101be367a03cc14b00f102862c085750141041e05f903500f9001e161800680df13f48ac8a4c800f01bc00384af085606cc43c8871019e1fac310828303b6482c11e806b03ae027a042c18b01090146126805080cb000c03240fb824603ea05ac2fd0169002688a800880370a5400d4103852a43f202fc12d00bd005e8db801680df040c16180d8808704fc2048025010e01bc021820c82070b0c003922f10e2040c905809e820748bc4388491154a033c276928c80131c3c561800880f3054c03c4007800e02a207fd305235d001e003800b01fe03f481b823f0492064c03540ff84f203b207ec14902960b3406740078152001c06c405985ae01aa007c00f00b103e6007909680d7003c03540f7801e354a07ac00f1aa103ce0078f1a81e3003c6aa40ed801e3c62074c00f1f8103960078df081b7003c71a40d9801e3b52067c00f1d8103360078f1c8197003c6fa40c9801e1a6a062c00f2121030e0078e98817f003c83040bd801e422a05bc00f213102ce0078fbe815f003c80340ad801e4022055c00f2001) (q (ReplayFast.packedGroup 5 0x1c00080950016001c0018001012a361c0794001800e000c0048005000203cc07280cb001a024c02184af00d604bc130898e801b000407580870196031c0a08fa700460232005c9f10159000e00180098012002c00691df13e202ba006c6b10017002400580ed2a020052005c0ed000a187c2d8824d220a0b5ca3090ff10f201ac39982db0fd6102409f812b272500260028009001600040618d290041002e3588009800a002c07b80ed01b600040438009001a004410e91b323c255da006c0ed0152001400080870b560b9c00688788013036c0028001010e03b400580eb018e050404f8fa7019a0024008957522ae00e2004c001010e17942d587030012009a006c82b297609340ef82d704ea08040358409058d0016003800d01d2004c007800d0006005c002802b016654040454017802600342f2800300a602cc56786b10115004e00680d8801f003406c80030166003c0028d29003d003e05980d90d622b3c00f400d802e003c009800d000e01ec079814b023a01c440087f90ffe1fac86a9107261a024c23c84f101f601ac0a287631a7e14b200bc013001e001c079807b222e025a009c00f0026003400380f3012a25249438e7901261fcc09480170ec601aa009c013001e001c0798f5f0125004e007800d000e11e400c801308fa11a4166814909ee03cc0948f57006a012c6918d3f03b90066007800d000e004c09d932309ee4ba477b8025059a40a404e846900da032c0358e6105520d041688549096e474c81e86c5017217841c5864c802713dc0068479001e01b400381770276016c99180cb054d003e001800d800e003c07c800d052a0a34123826d011e45aa007c00f0026003400c8949018612bc1034019814a54040174013801e00340098019003617946e2801d036602c4034401d816200da00cc013001e006c0068019003a04842d8930d2932229a00ec6870101006e02f80a480331a1c05140138026003c0068295011e0064036847b05a6006c09c806b020609bc1f28367166201245dc8417149a0bcc10f9173022d006e23d8295011e13f424b809d00da009499186d71dee07fc0b782d104da234c1b3815f0352471408b401980da11ec1698497052a371400e85750032006c09c859500d61dac20e806f0692040200ec0a9014a2b3c051401b80da11ec1698295003204e4035810304de0f9459c8b3100921f4c5dc84170642044a00cc4970076034c03686b709fa027436b8ef703fe05bc168830b04da234c01f85471671004e007858f013a003414a808f006602840098dc500620fac5b1841d01c604e41688723036e107a009c01b0d161a44062400f801a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35605 : (runProg 6 (evenMask 217) (s35605,get4 s35605 0) p35605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h70 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35605 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R Z7661 u104 104),(R u1 Z9 1)⟩,⟨Z989,Z4336,Z989,Z989⟩,⟨Z1642,Z5132,Z1642,Z1642⟩,⟨Z2681,Z6666,Z2681,Z2681⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3645,(R Z7804 u104 104),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4572 u36 36),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u37 Z1960 37),(R Z5421 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2869 56),Z6836,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z630,(R Z3974 u8 8),Z630,Z630⟩,⟨(R u91 Z1388 91),(R Z4765 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),Z5829,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R Z6990 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,⟨Z1526,(R Z4875 u8 8),Z1526,Z1526⟩,⟨(R u44 Z2454 44),Z6282,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3240,Z7388,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,Z7683,(R u65 Z33 65)⟩,⟨(R Z1036 u82 82),Z4416,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1658,Z5171,Z1658,Z1658⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6702,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3743,Z7835,(R u65 Z443 65)⟩,⟨(R u56 Z1210 56),Z4620,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2096 121),Z5479,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2916 57),Z6870,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z675,(R Z4006 u8 8),Z675,Z675⟩,⟨(R u91 Z1421 91),(R Z4784 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,Z5986,Z2371,Z2371⟩,⟨(R u121 Z3132 121),(R Z7023 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,Z4194,Z806,Z806⟩,⟨Z1543,(R Z5014 u36 36),Z1543,Z1543⟩,⟨(R u121 Z2529 121),Z6450,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,Z7438,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z141,Z3550,Z7719,Z141⟩,⟨(R u21 (R u18 Z1096 18) 21),(R Z4476 u36 36),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z1814,(R Z5212 u36 36),Z1814,Z1814⟩,⟨Z2797,(R Z6730 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z510 74),Z3816,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1249 u120 120),Z4672,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2207,(R Z5670 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z6924 u70 70) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4042 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1483,(R Z4811 u8 8),Z1483,Z1483⟩,⟨Z2406,(R Z6040 u70 70),Z2406,Z2406⟩,⟨Z3182,Z7298,Z3182,Z3182⟩⟩,⟨⟨Z822,Z4246,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5074,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6491,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u56 Z3284 56),(R Z7466 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z188,Z3603,(R Z7773 u104 104),Z188⟩,⟨(R u18 Z1112 18),Z4526,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1892 101),Z5354,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,Z6789,Z2850,Z2850⟩⟩,⟨⟨(R u44 Z584 44),Z3862,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u74 Z1349 74),Z4732,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u44 Z2239 44),(R Z5771 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),(R Z6945 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u7 Z744 7),Z4088,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1509,(R (R Z4849 u8 8) u36 36),Z1509,Z1509⟩,⟨Z2438,(R Z6086 u70 70),Z2438,Z2438⟩,⟨Z3203,Z7347,Z3203,Z3203⟩⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),Z4292,(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨Z1606,Z5096,Z1606,Z1606⟩,⟨Z2645,Z6590,Z2645,Z2645⟩,⟨Z3317,Z7488,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7665 u104 104),(R u65 Z21 65)⟩,⟨(R u18 Z1002 18),Z4348,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1646,(R Z5138 u36 36),Z1646,Z1646⟩,⟨Z2688,Z6675,Z2688,Z2688⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z3663,(R Z7808 u104 104),(R (R Z400 u70 70) u71 71)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4584 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1970 37),Z5445,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2873 56),Z6850,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z640 u5 5),(R Z3982 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1392 91),(R Z4769 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨Z3093,(R Z7004 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z784,(R Z4152 u36 36),Z784,Z784⟩,⟨Z1530,(R Z4886 u8 8),Z1530,Z1530⟩,⟨Z2471,Z6306,Z2471,Z2471⟩,⟨Z3247,Z7397,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3491,(R Z7697 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1040,(R Z4432 u36 36),Z1040,Z1040⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5177,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 Z2734 101),Z6712,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z489 74),Z3749,Z7839,(R u74 Z489 74)⟩,⟨(R u56 Z1219 56),Z4632,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2117,Z5507,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z6874,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z685,(R Z4014 u8 8),Z685,Z685⟩,⟨(R u91 Z1425 91),(R Z4796 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,Z6006,Z2378,Z2378⟩,⟨(R u121 Z3142 121),(R Z7027 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z810,Z4208,Z810,Z810⟩,⟨Z1547,Z5026,Z1547,Z1547⟩,⟨(R u34 (R u18 Z2551 18) 34),(R Z6464 u104 104),(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨(R u56 Z3272 56),Z7442,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3568,Z7723,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4486,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5270 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2802 u120 120),(R Z6771 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3829,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1253 u120 120),Z4684,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2219 u108 108),Z5700,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),(R Z6929 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4050,Z724,Z724⟩,⟨Z1496,(R Z4819 u8 8),Z1496,Z1496⟩,⟨Z2417,(R Z6056 u70 70),Z2417,Z2417⟩,⟨Z3188,Z7303,Z3188,Z3188⟩⟩,⟨⟨Z826,Z4256,Z826,Z826⟩,⟨(R u27 Z1572 27),Z5082,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2619,Z6513,Z2619,Z2619⟩,⟨Z3296,Z7476,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z192,Z3616,Z7783,Z192⟩,⟨Z1136,Z4542,Z1136,Z1136⟩,⟨(R u101 Z1896 101),(R Z5376 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2856 u120 120),Z6818,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z596,Z3873,Z596,Z596⟩,⟨(R u27 Z1368 27),(R Z4748 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2281 37),(R Z5780 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),(R Z6976 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z754,Z4098,Z754,Z754⟩,⟨Z1513,(R Z4857 u8 8),Z1513,Z1513⟩,⟨(R u44 Z2442 44),(R Z6093 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3207,Z7352,Z3207,Z3207⟩⟩,⟨⟨(R u27 Z945 27),Z4308,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1622,Z5101,Z1622,Z1622⟩,⟨Z2649,(R Z6614 u104 104),Z2649,Z2649⟩,⟨Z3325,Z7638,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7675,(R u65 Z25 65)⟩,⟨Z1014,Z4362,Z1014,Z1014⟩,⟨Z1650,(R Z5151 u36 36),Z1650,Z1650⟩,⟨(R Z2695 u120 120),Z6682,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3670,(R Z7812 u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R Z1199 u71 71),Z4596,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5463,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u56 Z2877 56),Z6855,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z665,(R Z3990 u8 8),Z665,Z665⟩,⟨(R u27 Z1397 27),(R Z4773 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),Z5872,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3101 u108 108),(R Z7008 u70 70),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z793,Z4160,Z793,Z793⟩,⟨Z1535,(R Z4892 u8 8),Z1535,Z1535⟩,⟨(R Z2485 u104 104),(R Z6320 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3259,Z7428,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3510,Z7704,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u21 Z1051 21),Z4448,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨(R u56 Z2754 56),(R Z6720 u70 70),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u74 Z499 74),Z3754,Z7845,(R u74 Z499 74)⟩,⟨Z1230,Z4648,Z1230,Z1230⟩,⟨(R u44 Z2129 44),Z5530,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2935 121),Z6878,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4022 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1429 91),(R Z4802 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z6017,Z2382,Z2382⟩,⟨Z3155,(R Z7031 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z814,Z4218,Z814,Z814⟩,⟨Z1551,Z5059,Z1551,Z1551⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6480,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3276,Z7456,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z7727,Z176⟩,⟨(R u21 Z1104 21),Z4496,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5305,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2806,Z6776,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),Z3835,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4692,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),Z5737,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2951 57),(R Z6935 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z731,Z4060,Z731,Z731⟩,⟨Z1501,(R Z4831 u8 8),Z1501,Z1501⟩,⟨Z2430,(R (R Z6069 u70 70) u104 104),Z2430,Z2430⟩,⟨Z3195,Z7332,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z872 65),Z4272,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),Z5087,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,Z6530,Z2626,Z2626⟩,⟨Z3303,Z7480,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3632,Z7788,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4550,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1901 101),Z5387,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2861 56),Z6824,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z608,Z3877,Z608,Z608⟩,⟨(R u91 Z1379 91),(R Z4754 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z5799,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6980 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,Z4114,Z766,Z766⟩,⟨Z1517,(R (R Z4861 u8 8) u36 36),Z1517,Z1517⟩,⟨(R u44 Z2446 44),(R Z6098 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3211,(R Z7372 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z970 91),Z4318,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1630,Z5109,Z1630,Z1630⟩,⟨Z2656,(R Z6622 u104 104),Z2656,Z2656⟩,⟨Z3351,Z7642,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3446,Z7679,(R u65 Z29 65)⟩,⟨Z1032,(R Z4384 u36 36),Z1032,Z1032⟩,⟨Z1654,Z5162,Z1654,Z1654⟩,⟨(R Z2699 u120 120),Z6696,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z429 u10 10),Z3692,(R Z7816 u104 104),(R Z429 u10 10)⟩,⟨Z1203,Z4610,Z1203,Z1203⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5474,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2881 56),(R Z6860 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z670,(R Z3998 u8 8),Z670,Z670⟩,⟨(R u27 Z1401 27),(R Z4777 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R Z5956 u70 70),Z2358,Z2358⟩,⟨(R u57 Z3106 57),(R (R Z7013 u70 70) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4180,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1539,(R Z4902 u8 8),Z1539,Z1539⟩,⟨(R u57 Z2499 57),Z6338,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z7432,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7709 u104 104),(R u65 Z117 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4468,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1797,Z5191,Z1797,Z1797⟩,⟨(R u56 Z2768 56),(R Z6726 u70 70),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 Z506 74),Z3786,Z7849,(R u74 Z506 74)⟩,⟨Z1238,Z4664,Z1238,Z1238⟩,⟨(R u74 Z2162 74),Z5586,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2939 121),(R Z6917 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4030 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u21 Z1455 21),(R Z4806 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2390,Z6022,Z2390,Z2390⟩,⟨Z3178,(R Z7035 u70 70),Z3178,Z3178⟩⟩,⟨⟨Z818,Z4230,Z818,Z818⟩,⟨(R u27 Z1558 27),Z5066,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2589 u82 82),Z6486,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3280,(R Z7462 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z184,Z3593,Z7732,Z184⟩,⟨(R u18 Z1108 18),Z4512,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5330 u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u56 Z2813 56),Z6782,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z560,Z3858,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4724,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2230 44),(R Z5754 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),(R Z6941 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u7 Z738 7),Z4076,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1505,(R Z4842 u8 8),Z1505,Z1505⟩,⟨Z2434,(R Z6078 u70 70),Z2434,Z2434⟩,⟨Z3199,Z7340,Z3199,Z3199⟩⟩,⟨⟨(R u18 Z898 18),Z4284,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1596 91),Z5091,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,Z6578,Z2639,Z2639⟩,⟨(R Z3312 u120 120),Z7484,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3639,Z7794,(R u7 Z317 7)⟩,⟨(R u21 Z1152 21),(R Z4562 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1939 101),Z5403,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2865 56),(R Z6831 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z621,Z3882,Z621,Z621⟩,⟨(R u91 Z1383 91),(R (R Z4758 u8 8) u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z5814,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6986 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4124,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1521,(R Z4869 u8 8),Z1521,Z1521⟩,⟨Z2450,Z6248,Z2450,Z2450⟩,⟨Z3234,(R Z7376 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z979 91),Z4326,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1635,Z5114,Z1635,Z1635⟩,⟨(R u56 Z2665 56),Z6660,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3372,Z7656,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3380,(R Z7662 u104 104),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u18 Z992 18),Z4342,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1643,Z5135,Z1643,Z1643⟩,⟨Z2682,Z6670,Z2682,Z2682⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3647,(R Z7805 u104 104),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4578 u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u37 Z1961 37),Z5431,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2870 56),Z6837,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z634,(R Z3976 u8 8),Z634,Z634⟩,⟨(R u91 Z1389 91),(R Z4766 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z5837,Z2329,Z2329⟩,⟨(R u44 Z3069 44),(R Z6991 u70 70),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z780,Z4142,Z780,Z780⟩,⟨Z1527,(R Z4876 u8 8),Z1527,Z1527⟩,⟨Z2455,Z6285,Z2455,Z2455⟩,⟨Z3241,Z7390,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,Z7685,(R u65 Z34 65)⟩,⟨(R Z1037 u82 82),Z4422,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5172,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6704,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z7836,(R u65 Z450 65)⟩,⟨Z1212,Z4624,Z1212,Z1212⟩,⟨(R u121 Z2100 121),Z5480,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2923 57),Z6871,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z679,(R Z4008 u8 8),Z679,Z679⟩,⟨(R u91 Z1422 91),(R Z4785 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,Z5994,Z2374,Z2374⟩,⟨(R u121 Z3136 121),(R Z7024 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z807,Z4196,Z807,Z807⟩,⟨Z1544,(R Z5018 u36 36),Z1544,Z1544⟩,⟨Z2537,Z6452,Z2537,Z2537⟩,⟨(R u56 Z3269 56),Z7439,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3563,Z7720,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1097 21),Z4478,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1815,Z5233,Z1815,Z1815⟩,⟨Z2799,Z6764,Z2799,Z2799⟩⟩,⟨⟨(R u74 Z511 74),Z3823,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1250 u120 120),Z4674,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2211,Z5675,Z2211,Z2211⟩,⟨(R u121 Z2944 121),(R Z6926 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,(R Z4044 u8 8),Z713,Z713⟩,⟨Z1489,(R Z4812 u8 8),Z1489,Z1489⟩,⟨Z2407,(R Z6042 u70 70),Z2407,Z2407⟩,⟨Z3184,(R Z7299 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z823,Z4250,Z823,Z823⟩,⟨(R u27 Z1566 27),Z5076,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6492,Z2594,Z2594⟩,⟨Z3291,(R Z7467 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z189,Z3613,(R Z7774 u104 104),Z189⟩,⟨(R u18 Z1113 18),Z4528,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1893 101),Z5361,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2853 u120 120),Z6790,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z586 u10 10),Z3864,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u74 Z1352 74),(R Z4734 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2242 44),(R Z5772 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),(R Z6971 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,Z4092,Z747,Z747⟩,⟨Z1510,(R Z4852 u8 8),Z1510,Z1510⟩,⟨Z2439,(R Z6088 u70 70),Z2439,Z2439⟩,⟨Z3204,Z7349,Z3204,Z3204⟩⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z4296,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨Z1615,Z5097,Z1615,Z1615⟩,⟨Z2646,Z6598,Z2646,Z2646⟩,⟨Z3319,Z7634,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R Z7666 u104 104),(R u65 Z22 65)⟩,⟨(R u18 Z1003 18),Z4352,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1647,Z5141,Z1647,Z1647⟩,⟨Z2689,Z6676,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3665,(R Z7809 u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨(R Z1196 u85 85),(R Z4588 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5452,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u56 Z2874 56),Z6852,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z642 u5 5),(R Z3984 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1393 91),(R Z4770 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨Z3096,(R Z7005 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,⟨Z1531,(R Z4887 u8 8),Z1531,Z1531⟩,⟨Z2477,Z6314,Z2477,Z2477⟩,⟨Z3251,Z7423,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,Z7699,(R u1 Z90 1)⟩,⟨(R Z1041 u82 82),Z4440,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z5180,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R Z6715 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 Z496 74),Z3750,Z7840,(R u74 Z496 74)⟩,⟨(R Z1222 u8 8),Z4638,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5508,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2932 121),Z6875,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z686,(R Z4016 u8 8),Z686,Z686⟩,⟨(R u91 Z1426 91),(R Z4799 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,Z6010,Z2379,Z2379⟩,⟨(R u121 Z3143 121),(R Z7028 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z811,Z4210,Z811,Z811⟩,⟨Z1548,Z5029,Z1548,Z1548⟩,⟨(R u34 Z2553 34),Z6470,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨(R u56 Z3273 56),Z7443,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z172,Z3570,Z7724,Z172⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4488,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5282,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2803 u120 120),Z6773,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1254,Z4686,Z1254,Z1254⟩,⟨(R Z2220 u108 108),Z5705,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),(R Z6930 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z726 7),Z4052,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R Z1498 u85 85),(R Z4826 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2418,(R Z6058 u70 70),Z2418,Z2418⟩,⟨Z3192,Z7304,Z3192,Z3192⟩⟩,⟨⟨Z827,Z4258,Z827,Z827⟩,⟨(R u91 Z1580 91),Z5083,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,Z6515,Z2621,Z2621⟩,⟨Z3297,Z7477,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z193,Z3617,Z7784,Z193⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4544,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1897 101),(R Z5377 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2857 u120 120),Z6820,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3874,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1371 27),(R Z4751 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2284 37),Z5789,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2980 121),(R Z6977 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z757,Z4100,Z757,Z757⟩,⟨Z1514,(R Z4858 u8 8),Z1514,Z1514⟩,⟨Z2443,(R Z6094 u70 70),Z2443,Z2443⟩,⟨Z3208,(R Z7362 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u27 Z954 27),Z4312,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,Z5106,Z1626,Z1626⟩,⟨Z2651,(R Z6616 u104 104),Z2651,Z2651⟩,⟨Z3326,Z7639,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,Z7676,(R u65 Z26 65)⟩,⟨Z1021,Z4364,Z1021,Z1021⟩,⟨Z1651,(R Z5154 u36 36),Z1651,Z1651⟩,⟨(R Z2696 u120 120),Z6684,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3689,(R Z7813 u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4598,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1995 101),(R Z5466 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2878 56),(R Z6857 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z666,(R Z3992 u8 8),Z666,Z666⟩,⟨(R u27 Z1398 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),Z5946,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3102 u108 108),(R (R Z7010 u70 70) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z796,Z4162,Z796,Z796⟩,⟨Z1536,(R Z4895 u8 8),Z1536,Z1536⟩,⟨(R (R Z2486 u104 104) u108 108),Z6326,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3260,Z7429,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R Z7706 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u21 Z1057 21),Z4452,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1787 u33 33) u36 36),Z5185,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u56 Z2755 56),(R Z6722 u70 70),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u74 Z500 74),Z3756,Z7846,(R u74 Z500 74)⟩,⟨Z1232,Z4650,Z1232,Z1232⟩,⟨(R u44 (R u34 Z2131 34) 44),Z5556,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2936 121),Z6881,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4024 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1430 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2383,Z6018,Z2383,Z2383⟩,⟨Z3158,(R Z7032 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z815,Z4222,Z815,Z815⟩,⟨Z1552,Z5061,Z1552,Z1552⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6482,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3277,Z7458,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z180,Z3579,Z7729,Z180⟩,⟨(R u21 Z1105 21),Z4504,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1879 37),Z5312,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2808 56),Z6777,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3837,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4700,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z5750,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2952 57),(R Z6937 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u7 Z733 7),Z4062,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1502,(R Z4835 u8 8),Z1502,Z1502⟩,⟨Z2431,(R (R Z6070 u70 70) u104 104),Z2431,Z2431⟩,⟨Z3196,(R Z7335 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4276 u36 36),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u91 Z1590 91),Z5088,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,Z6532,Z2627,Z2627⟩,⟨Z3306,Z7481,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3633,Z7789,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R Z1147 u70 70) u82 82),Z4552,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 Z1902 101),Z5388,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2862 56),Z6826,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z616 u108 108),Z3879,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),(R Z4755 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z5805,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6981 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4116,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1518,(R (R Z4862 u8 8) u36 36),Z1518,Z1518⟩,⟨(R u44 Z2447 44),(R Z6100 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3219,(R Z7373 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z971 91),Z4320,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1631,Z5110,Z1631,Z1631⟩,⟨(R u56 Z2658 56),(R Z6623 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3352,(R Z7652 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3449,Z7680,(R u65 Z30 65)⟩,⟨Z1033,Z4398,Z1033,Z1033⟩,⟨Z1655,Z5163,Z1655,Z1655⟩,⟨Z2700,Z6698,Z2700,Z2700⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3696,(R Z7817 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u56 Z1205 56),Z4612,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u57 Z2067 57),Z5475,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2884 56),(R Z6861 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z671,(R Z4000 u8 8),Z671,Z671⟩,⟨(R u27 Z1402 27),(R Z4778 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2366,Z5966,Z2366,Z2366⟩,⟨(R u57 Z3112 57),(R (R Z7014 u70 70) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4182,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,(R Z4903 u8 8),Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6340,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7433,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R Z7710 u104 104),(R u65 Z118 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4470,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1799,Z5192,Z1799,Z1799⟩,⟨Z2771,(R Z6727 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z507 74),Z3787,Z7850,(R u74 Z507 74)⟩,⟨Z1239,Z4666,Z1239,Z1239⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5610 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2940 121),(R Z6920 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4032 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u21 Z1467 21),(R Z4807 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2392,Z6026,Z2392,Z2392⟩,⟨Z3179,(R Z7036 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z819,Z4232,Z819,Z819⟩,⟨(R u27 Z1559 27),Z5067,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6488,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨(R u56 Z3281 56),(R Z7463 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z185,Z3596,(R Z7770 u104 104),Z185⟩,⟨Z1109,(R Z4516 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1889 101),Z5331,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2814 56),(R Z6785 u104 104),(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨(R u44 Z2233 44),(R Z5759 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2956 57),(R Z6942 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u7 Z739 7),Z4078,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1506,(R Z4843 u8 8),Z1506,Z1506⟩,⟨Z2435,(R Z6082 u70 70),Z2435,Z2435⟩,⟨Z3200,Z7341,Z3200,Z3200⟩⟩,⟨⟨(R u18 Z901 18),Z4286,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1597 91),(R Z5092 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,Z6582,Z2641,Z2641⟩,⟨(R Z3314 u120 120),Z7485,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3641,Z7795,(R u7 Z320 7)⟩,⟨(R u7 Z1154 7),(R Z4564 u36 36),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5405,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨(R u56 Z2866 56),Z6833,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z622,Z3883,Z622,Z622⟩,⟨(R u91 Z1384 91),(R Z4759 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z5815,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6987 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4126,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1522,(R Z4870 u8 8),Z1522,Z1522⟩,⟨Z2451,(R Z6262 u104 104),Z2451,Z2451⟩,⟨Z3236,Z7383,Z3236,Z3236⟩⟩,⟨⟨(R u91 Z980 91),Z4328,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1636,(R Z5117 u36 36),Z1636,Z1636⟩,⟨Z2675,Z6661,Z2675,Z2675⟩,⟨Z3373,Z7657,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R Z7663 u104 104),(R u65 Z19 65)⟩,⟨(R u18 Z1000 18),Z4344,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1644,Z5136,Z1644,Z1644⟩,⟨Z2683,Z6673,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3651,(R Z7806 u104 104),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1181,(R Z4580 u36 36),Z1181,Z1181⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5432,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u56 Z2871 56),Z6838,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z637,(R Z3978 u8 8),Z637,Z637⟩,⟨(R u91 Z1390 91),(R Z4767 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z5841,Z2330,Z2330⟩,⟨Z3074,(R (R Z7001 u70 70) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,⟨Z1528,(R Z4882 u8 8),Z1528,Z1528⟩,⟨Z2464,Z6286,Z2464,Z2464⟩,⟨Z3245,Z7392,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3472,Z7686,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1038 u82 82),Z4424,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5175,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2729 101),Z6709,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z486 74),Z3746,Z7837,(R u74 Z486 74)⟩,⟨(R u56 Z1214 56),Z4626,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2106 121),Z5492,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z6872,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z680,(R (R Z4010 u8 8) u36 36),Z680,Z680⟩,⟨(R u91 Z1423 91),(R Z4787 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,(R Z5998 u104 104),Z2376,Z2376⟩,⟨(R u121 Z3137 121),(R Z7025 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z808,Z4204,Z808,Z808⟩,⟨Z1545,Z5021,Z1545,Z1545⟩,⟨Z2541,Z6458,Z2541,Z2541⟩,⟨Z3270,Z7440,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3564,Z7721,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1098 21),Z4480,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1817,(R Z5248 u36 36),Z1817,Z1817⟩,⟨(R Z2800 u120 120),Z6767,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3826,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u120 120),Z4676,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2214,Z5677,Z2214,Z2214⟩,⟨(R u121 Z2945 121),(R Z6927 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4046 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1494 u85 85),(R Z4815 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2414,(R Z6044 u70 70),Z2414,Z2414⟩,⟨Z3186,Z7301,Z3186,Z3186⟩⟩,⟨⟨Z824,Z4252,Z824,Z824⟩,⟨(R u27 Z1570 27),(R Z5078 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,(R Z6502 u104 104),Z2600,Z2600⟩,⟨Z3293,Z7474,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z190,Z3614,(R Z7775 u104 104),Z190⟩,⟨(R u18 Z1114 18),Z4530,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1894 101),(R Z5374 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2854 u120 120),Z6791,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z592 74),Z3866,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1355 u82 82),(R Z4740 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2276,(R Z5774 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2977 121),(R Z6973 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,Z4094,Z751,Z751⟩,⟨Z1511,(R Z4853 u8 8),Z1511,Z1511⟩,⟨(R u44 Z2440 44),(R Z6090 u70 70),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3205,Z7350,Z3205,Z3205⟩⟩,⟨⟨Z936,Z4302,Z936,Z936⟩,⟨Z1620,Z5099,Z1620,Z1620⟩,⟨Z2647,Z6600,Z2647,Z2647⟩,⟨Z3321,(R Z7635 u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,Z7673,(R u65 Z23 65)⟩,⟨(R u18 Z1005 18),Z4358,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1648,(R Z5148 u36 36),Z1648,Z1648⟩,⟨Z2693,Z6677,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3666,(R Z7810 u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4592,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1972 37),Z5457,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2875 56),Z6853,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z644 u5 5),(R Z3986 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1394,(R Z4771 u8 8),Z1394,Z1394⟩,⟨Z2348,Z5854,Z2348,Z2348⟩,⟨(R Z3099 u108 108),(R Z7006 u70 70),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z789,Z4156,Z789,Z789⟩,⟨Z1533,(R Z4888 u8 8),Z1533,Z1533⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6318 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3257,Z7425,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3508,Z7700,(R u1 Z91 1)⟩,⟨(R u21 Z1044 21),Z4444,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z5181,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R Z6716 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z497 74),Z3752,Z7842,(R u74 Z497 74)⟩,⟨Z1228,Z4640,Z1228,Z1228⟩,⟨(R u34 Z2122 34),Z5521,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2933 121),Z6876,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,(R Z4018 u8 8),Z687,Z687⟩,⟨(R u91 Z1427 91),(R Z4800 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,Z6014,Z2380,Z2380⟩,⟨(R u121 Z3144 121),(R Z7029 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z812,(R Z4214 u36 36),Z812,Z812⟩,⟨Z1549,Z5033,Z1549,Z1549⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6474,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3274,(R Z7453 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z174,Z3572,Z7725,Z174⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4490,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5283,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2804,Z6774,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z3832,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4688,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z5707,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),(R Z6931 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,Z4054,Z728,Z728⟩,⟨(R Z1499 u85 85),(R Z4827 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,(R Z6066 u70 70),Z2427,Z2427⟩,⟨Z3193,Z7305,Z3193,Z3193⟩⟩,⟨⟨Z828,Z4264,Z828,Z828⟩,⟨(R u91 Z1584 91),Z5085,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,Z6520,Z2623,Z2623⟩,⟨Z3300,Z7478,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,Z7785,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4546,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1898 101),(R Z5379 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,(R Z6821 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z603 74),Z3875,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1377 27),(R Z4752 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z5793,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),(R Z6978 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4104,Z760,Z760⟩,⟨Z1515,(R (R Z4859 u8 8) u36 36),Z1515,Z1515⟩,⟨Z2444,(R Z6095 u70 70),Z2444,Z2444⟩,⟨Z3209,Z7364,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z964 91),Z4314,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1628,Z5107,Z1628,Z1628⟩,⟨(R u56 Z2652 56),(R Z6618 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3339,Z7640,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,Z7677,(R u65 Z27 65)⟩,⟨Z1022,Z4368,Z1022,Z1022⟩,⟨Z1652,(R Z5155 u36 36),Z1652,Z1652⟩,⟨Z2697,Z6690,Z2697,Z2697⟩⟩,⟨⟨Z406,Z3690,(R Z7814 u104 104),Z406⟩,⟨Z1201,Z4600,Z1201,Z1201⟩,⟨(R u101 Z1996 101),(R Z5467 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2879 56),(R Z6858 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z668,(R Z3994 u8 8),Z668,Z668⟩,⟨(R u27 Z1399 27),(R Z4775 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),(R Z5954 u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3103 u108 108),(R (R Z7011 u70 70) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z799 u8 8),Z4166,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,(R Z4896 u8 8),Z1537,Z1537⟩,⟨(R (R Z2487 u104 104) u108 108),Z6330,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3262,Z7430,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R Z7707 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4460,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z1788 u33 33) u36 36),Z5186,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u56 Z2764 56),(R (R Z6723 u70 70) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3757,Z7847,(R u74 Z501 74)⟩,⟨Z1233,Z4652,Z1233,Z1233⟩,⟨(R u34 Z2134 34),Z5579,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2937 121),Z6882,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z700,(R Z4026 u8 8),Z700,Z700⟩,⟨Z1447,(R Z4804 u8 8),Z1447,Z1447⟩,⟨Z2388,Z6019,Z2388,Z2388⟩,⟨Z3172,(R Z7033 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z816,Z4224,Z816,Z816⟩,⟨Z1553,(R Z5063 u36 36),Z1553,Z1553⟩,⟨Z2568,Z6484,Z2568,Z2568⟩,⟨(R u56 Z3278 56),Z7459,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z181,Z3589,Z7730,Z181⟩,⟨(R u18 Z1106 18),Z4506,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1880 37),(R Z5317 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2810 56),Z6778,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3841,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4704,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),Z5751,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),(R (R Z6938 u70 70) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u7 Z735 7),Z4064,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1503,(R Z4838 u8 8),Z1503,Z1503⟩,⟨Z2432,(R (R Z6071 u70 70) u104 104),Z2432,Z2432⟩,⟨Z3197,Z7337,Z3197,Z3197⟩⟩,⟨⟨(R u18 Z894 18),Z4278,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1591 91),Z5089,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R Z6569 u104 104),Z2630,Z2630⟩,⟨Z3309,Z7482,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3635,Z7792,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1148,(R Z4556 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z5389,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2863 56),Z6827,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨(R u91 Z1381 91),(R Z4756 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z5808,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6983 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4120,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1519,(R (R Z4863 u8 8) u36 36),Z1519,Z1519⟩,⟨(R u44 Z2448 44),Z6234,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3232,(R Z7374 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u91 Z973 91),Z4322,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1632,Z5112,Z1632,Z1632⟩,⟨(R u56 Z2660 56),(R Z6624 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3353,Z7654,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3458,Z7681,(R u65 Z31 65)⟩,⟨Z1034,Z4400,Z1034,Z1034⟩,⟨Z1656,Z5165,Z1656,Z1656⟩,⟨(R u37 Z2703 37),Z6700,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3706,Z7833,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1206,Z4614,Z1206,Z1206⟩,⟨(R Z2086 u33 33),Z5476,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2914 57),(R Z6862 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z673,(R Z4002 u8 8),Z673,Z673⟩,⟨(R u27 Z1403 27),(R Z4781 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z5968,Z2367,Z2367⟩,⟨(R u57 Z3118 57),(R (R Z7015 u70 70) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z804,Z4186,Z804,Z804⟩,⟨Z1541,Z4918,Z1541,Z1541⟩,⟨(R u121 Z2523 121),Z6341,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3266 56),Z7435,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R Z7711 u104 104),(R u65 Z129 65)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4472,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1801,Z5199,Z1801,Z1801⟩,⟨(R Z2778 u38 38),(R Z6728 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z508 74),Z3792,Z7852,(R u74 Z508 74)⟩,⟨Z1241,Z4668,Z1241,Z1241⟩,⟨Z2170,(R Z5653 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R Z6921 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,(R Z4038 u8 8),Z707,Z707⟩,⟨Z1470,(R Z4808 u8 8),Z1470,Z1470⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨Z3180,Z7295,Z3180,Z3180⟩⟩,⟨⟨Z820,Z4242,Z820,Z820⟩,⟨(R u27 Z1560 27),Z5072,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6489,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨(R u56 Z3282 56),(R Z7464 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z186,Z3598,(R Z7771 u104 104),Z186⟩,⟨Z1110,Z4520,Z1110,Z1110⟩,⟨(R u101 Z1890 101),Z5338,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2815 56),Z6787,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u44 Z572 44),Z3860,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1330 u10 10),Z4728,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2235 44),(R Z5761 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),(R Z6943 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z740,Z4080,Z740,Z740⟩,⟨Z1507,(R Z4846 u8 8),Z1507,Z1507⟩,⟨(R u44 Z2436 44),(R Z6084 u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3201,Z7342,Z3201,Z3201⟩⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),Z4288,(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R u91 Z1598 91),Z5093,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,Z6586,Z2642,Z2642⟩,⟨(R Z3315 u120 120),Z7486,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3642,Z7796,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u7 Z1158 7),(R Z4566 u36 36),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨Z1958,Z5409,Z1958,Z1958⟩,⟨(R u56 Z2867 56),Z6834,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z624,Z3884,Z624,Z624⟩,⟨(R u91 Z1385 91),(R Z4761 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z5816,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6988 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4128,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1524,(R Z4871 u8 8),Z1524,Z1524⟩,⟨(R u44 Z2452 44),Z6270,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3237,Z7384,Z3237,Z3237⟩⟩,⟨⟨(R u91 Z982 91),(R Z4332 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,(R Z5128 u36 36),Z1640,Z1640⟩,⟨Z2676,Z6662,Z2676,Z2676⟩,⟨Z3375,Z7658,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R Z7664 u104 104),(R u65 Z20 65)⟩,⟨(R u18 Z1001 18),Z4346,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1645,Z5137,Z1645,Z1645⟩,⟨Z2687,Z6674,Z2687,Z2687⟩⟩,⟨⟨Z396,Z3661,(R Z7807 u104 104),Z396⟩,⟨Z1183,(R Z4582 u36 36),Z1183,Z1183⟩,⟨(R u37 Z1969 37),Z5443,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2872 56),(R Z6848 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z639 u5 5),(R Z3980 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1391 91),(R Z4768 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z5845,Z2341,Z2341⟩,⟨Z3089,(R Z7003 u70 70),Z3089,Z3089⟩⟩,⟨⟨Z783,(R Z4150 u36 36),Z783,Z783⟩,⟨Z1529,(R Z4883 u8 8),Z1529,Z1529⟩,⟨Z2465,Z6302,Z2465,Z2465⟩,⟨Z3246,Z7394,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3475,Z7687,Z88⟩,⟨(R Z1039 u82 82),Z4428,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5176,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2732 101),Z6710,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z488 74),Z3747,Z7838,(R u74 Z488 74)⟩,⟨(R u56 Z1216 56),Z4628,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2112,Z5493,Z2112,Z2112⟩,⟨(R u121 Z2930 121),Z6873,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z681,(R (R Z4012 u8 8) u36 36),Z681,Z681⟩,⟨(R u91 Z1424 91),(R Z4788 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,(R Z6000 u104 104),Z2377,Z2377⟩,⟨(R u121 Z3138 121),(R Z7026 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z809,Z4206,Z809,Z809⟩,⟨Z1546,Z5022,Z1546,Z1546⟩,⟨(R u34 Z2547 34),(R Z6462 u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3271,Z7441,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3566,Z7722,(R (R Z165 u2 2) u36 36)⟩,⟨(R u21 Z1099 21),Z4484,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1854,Z5256,Z1854,Z1854⟩,⟨(R Z2801 u120 120),Z6768,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3828,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1252 u120 120),Z4682,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2217 u108 108),Z5678,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,(R Z6928 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z721 u70 70),(R Z4048 u8 8),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1495 u85 85),(R (R Z4816 u8 8) u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2415,(R Z6054 u70 70),Z2415,Z2415⟩,⟨Z3187,Z7302,Z3187,Z3187⟩⟩,⟨⟨Z825,Z4254,Z825,Z825⟩,⟨(R u27 Z1571 27),Z5079,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,(R Z6504 u104 104),Z2616,Z2616⟩,⟨Z3294,Z7475,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z191,Z3615,Z7782,Z191⟩,⟨Z1115,Z4532,Z1115,Z1115⟩,⟨(R u101 Z1895 101),(R Z5375 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2855 u120 120),Z6792,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z593 74),Z3868,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1363 27),(R (R Z4741 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),(R Z5776 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),(R (R Z6974 u70 70) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z753,Z4096,Z753,Z753⟩,⟨Z1512,(R Z4856 u8 8),Z1512,Z1512⟩,⟨(R u44 Z2441 44),(R Z6092 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3206,Z7351,Z3206,Z3206⟩⟩,⟨⟨(R u27 Z941 27),Z4304,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,Z5100,Z1621,Z1621⟩,⟨(R u56 Z2648 56),(R Z6612 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3322,Z7637,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,Z7674,(R u65 Z24 65)⟩,⟨Z1008,Z4360,Z1008,Z1008⟩,⟨Z1649,(R Z5150 u36 36),Z1649,Z1649⟩,⟨(R Z2694 u120 120),Z6678,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3668,(R Z7811 u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4594,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5462,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u56 Z2876 56),Z6854,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z647,(R Z3988 u8 8),Z647,Z647⟩,⟨(R u27 Z1395 27),(R Z4772 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z5866,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3100,(R Z7007 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,⟨Z1534,(R Z4891 u8 8),Z1534,Z1534⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6319 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3258,(R Z7426 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3509,Z7702,(R u1 Z92 1)⟩,⟨(R u21 Z1046 21),Z4446,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5182,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2753,(R Z6719 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z498 74),Z3753,Z7843,(R u74 Z498 74)⟩,⟨Z1229,Z4644,Z1229,Z1229⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5525,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2934 121),Z6877,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z691,(R Z4020 u8 8),Z691,Z691⟩,⟨(R u91 Z1428 91),(R Z4801 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,Z6016,Z2381,Z2381⟩,⟨(R u121 Z3149 121),(R Z7030 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z813,(R Z4216 u36 36),Z813,Z813⟩,⟨Z1550,Z5039,Z1550,Z1550⟩,⟨(R u34 Z2558 34),Z6478,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨(R u56 Z3275 56),Z7455,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z175,Z3574,Z7726,Z175⟩,⟨(R u21 Z1103 21),Z4492,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5297,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2805 u120 120),Z6775,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3833,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4690,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z5735,Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R Z6934 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u7 Z729 7),Z4056,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1500,(R Z4829 u8 8),Z1500,Z1500⟩,⟨Z2429,(R Z6068 u70 70),Z2429,Z2429⟩,⟨Z3194,Z7306,Z3194,Z3194⟩⟩,⟨⟨Z829,Z4268,Z829,Z829⟩,⟨(R u91 Z1585 91),Z5086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2624,Z6525,Z2624,Z2624⟩,⟨Z3302,Z7479,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z3620,Z7786,(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4548,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1899 101),Z5385,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2860 56),Z6823,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u74 Z605 74),Z3876,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1378 91),(R Z4753 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z5796,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),(R Z6979 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,Z4112,Z763,Z763⟩,⟨Z1516,(R (R Z4860 u8 8) u36 36),Z1516,Z1516⟩,⟨Z2445,(R Z6096 u70 70),Z2445,Z2445⟩,⟨Z3210,(R Z7371 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z967 91),Z4316,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1629,Z5108,Z1629,Z1629⟩,⟨(R u56 Z2654 56),(R Z6621 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3341,Z7641,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3445,Z7678,(R u65 Z28 65)⟩,⟨Z1025,Z4372,Z1025,Z1025⟩,⟨Z1653,Z5159,Z1653,Z1653⟩,⟨(R Z2698 u120 120),Z6693,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3691,(R Z7815 u104 104),(R u1 Z417 1)⟩,⟨Z1202,Z4604,Z1202,Z1202⟩,⟨(R u101 Z1998 101),(R Z5471 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2880 56),(R Z6859 u104 104),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z669,(R Z3996 u8 8),Z669,Z669⟩,⟨(R u27 Z1400 27),(R Z4776 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,(R Z5955 u70 70),Z2356,Z2356⟩,⟨Z3105,(R (R Z7012 u70 70) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z801 u8 8),Z4178,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,(R Z4901 u8 8),Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z6332,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,Z7431,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R Z7708 u104 104),(R u65 Z116 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4464,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z1791 u33 33),Z5190,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u56 Z2766 56),(R Z6725 u70 70),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u74 Z504 74),Z3784,Z7848,(R u74 Z504 74)⟩,⟨Z1235,Z4662,Z1235,Z1235⟩,⟨(R u74 Z2150 74),Z5584,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2938 121),Z6883,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z701,(R Z4028 u8 8),Z701,Z701⟩,⟨(R u21 Z1449 21),(R Z4805 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2389,Z6021,Z2389,Z2389⟩,⟨Z3174,(R Z7034 u70 70),Z3174,Z3174⟩⟩,⟨⟨Z817,Z4226,Z817,Z817⟩,⟨(R u27 Z1554 27),Z5065,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,Z6485,Z2578,Z2578⟩,⟨(R u56 Z3279 56),Z7460,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z183,Z3591,Z7731,Z183⟩,⟨(R u18 Z1107 18),Z4508,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 Z1885 37),Z5318,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2811 56),Z6781,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4708,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2229 44),Z5752,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2954 57),(R Z6940 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z737,Z4072,Z737,Z737⟩,⟨Z1504,(R Z4840 u8 8),Z1504,Z1504⟩,⟨Z2433,(R (R Z6072 u70 70) u104 104),Z2433,Z2433⟩,⟨Z3198,Z7338,Z3198,Z3198⟩⟩,⟨⟨(R u18 Z896 18),Z4280,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1592 91),Z5090,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R Z6571 u104 104),Z2632,Z2632⟩,⟨(R Z3311 u120 120),Z7483,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3637,Z7793,(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4560 u36 36),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1904 101),Z5401,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2864 56),Z6830,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,⟨(R u91 Z1382 91),(R Z4757 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z5809,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6984 u70 70) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z773,Z4122,Z773,Z773⟩,⟨Z1520,(R (R Z4865 u8 8) u36 36),Z1520,Z1520⟩,⟨Z2449,Z6246,Z2449,Z2449⟩,⟨Z3233,(R Z7375 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z977 91),Z4324,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,Z5113,Z1634,Z1634⟩,⟨Z2662,Z6658,Z2662,Z2662⟩,⟨Z3359,Z7655,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3463,Z7682,(R u65 Z32 65)⟩,⟨Z1035,Z4412,Z1035,Z1035⟩,⟨Z1657,Z5169,Z1657,Z1657⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6701,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3742,Z7834,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u56 Z1208 56),Z4616,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2093 121),Z5478,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),Z6869,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z674,(R Z4004 u8 8),Z674,Z674⟩,⟨(R u27 Z1404 27),(R Z4783 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,Z5982,Z2368,Z2368⟩,⟨(R u57 Z3123 57),(R Z7022 u70 70),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z805,Z4192,Z805,Z805⟩,⟨Z1542,(R Z5013 u36 36),Z1542,Z1542⟩,⟨(R u121 Z2525 121),Z6346,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,(R Z7436 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7718,(R u65 Z130 65)⟩,⟨Z1095,(R Z4474 u36 36),Z1095,Z1095⟩,⟨Z1813,Z5210,Z1813,Z1813⟩,⟨Z2788,(R Z6729 u70 70),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z509 74),Z3813,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1244,Z4670,Z1244,Z1244⟩,⟨(R u44 Z2175 44),(R Z5663 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),(R Z6923 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4040 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1476,(R Z4810 u8 8),Z1476,Z1476⟩,⟨Z2404,(R Z6038 u70 70),Z2404,Z2404⟩,⟨Z3181,Z7296,Z3181,Z3181⟩⟩,⟨⟨Z821,Z4244,Z821,Z821⟩,⟨(R u27 Z1564 27),Z5073,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6490,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3283,(R Z7465 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z187,Z3602,(R Z7772 u104 104),Z187⟩,⟨Z1111,Z4524,Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z5350,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,Z6788,Z2824,Z2824⟩⟩,⟨⟨(R u44 Z583 44),Z3861,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1345 74),Z4730,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2236 44),(R Z5765 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),(R Z6944 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u7 Z742 7),(R Z4084 u36 36),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1508,(R Z4847 u8 8),Z1508,Z1508⟩,⟨Z2437,(R Z6085 u70 70),Z2437,Z2437⟩,⟨Z3202,(R Z7345 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),Z4290,(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨Z1603,Z5095,Z1603,Z1603⟩,⟨Z2644,Z6588,Z2644,Z2644⟩,⟨(R Z3316 u120 120),Z7487,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3644,(R Z7803 u104 104),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4568 u36 36),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u37 Z1959 37),Z5410,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2868 56),Z6835,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z628,Z3886,Z628,Z628⟩,⟨(R u91 Z1387 91),(R Z4762 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z5820,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6989 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,⟨Z1525,(R Z4874 u8 8),Z1525,Z1525⟩,⟨(R u44 Z2453 44),Z6280,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3239,Z7385,Z3239,Z3239⟩⟩,⟨⟨Z985,Z4334,Z985,Z985⟩,⟨Z1641,Z5129,Z1641,Z1641⟩,⟨Z2677,Z6665,Z2677,Z2677⟩,⟨Z3376,Z7659,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35605 ok35605)
