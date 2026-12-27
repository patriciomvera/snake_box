import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22229 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 878307491728326696) (lf 155655) (lf 155655)) (node (lf 16174817455) (lf 131956832010342) (lf 16174817455) (lf 16174817455)) (node (lf 12839492374438441861204) (lf 8781541979780278698016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527069)) (node (node (lf 148439304617990) (lf 1026937272601968724) (lf 148439304617990) (lf 148439304617990)) (node (lf 1126004373065261234) (lf 135800424103968) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589652128) (lf 8560289170271767347292) (lf 140752589652128) (lf 140752589652128)) (lf 3383707)) (node (node (lf 33537051025421) (lf 1135009370343440442) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559201) (lf 9445426594857286320136) (lf 12953559201) (lf 12953559201)) (lf 909419) (lf 3375425)) (node (node (lf 6778429481) (lf 1080990365681238056) (lf 6778429481) (lf 6778429481)) (node (lf 130856783569094) (lf 9445579719443640451084) (lf 130856783569094) (lf 130856783569094)) (lf 2007157) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 109964250431534) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 434227) (lf 135805658841139) (lf 434227) (lf 434227)) (node (lf 53332690034719) (lf 8707908125872637149216) (lf 53332690034719) (lf 53332690034719)) (lf 141304358756543)) (node (node (lf 98966248243332) (lf 1144037463741677664) (lf 98966248243332) (lf 98966248243332)) (node (lf 68723839311917) (lf 1071960072789655603) (lf 68723839311917) (lf 68723839311917)) (lf 958565) (lf 3326223)) (node (node (lf 6375596059) (lf 1080987066072563736) (lf 6375596059) (lf 6375596059)) (node (lf 1468229558850871302) (lf 8781496930589865377800) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 9298240007368016167116) (lf 3342663)) (node (node (lf 2751782921) (lf 9371954890327439704108) (lf 2751782921) (lf 2751782921)) (node (lf 696403) (lf 8707854071681992327180) (lf 696403) (lf 696403)) (lf 16443547829) (lf 102264246198330))) (node (node (node (lf 1122313) (lf 109963646165050) (lf 1122313) (lf 1122313)) (node (lf 1515671) (lf 891811141905858572) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 9445723861019995635772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590849)) (node (node (lf 14429708439) (lf 1144050657881211000) (lf 14429708439) (lf 14429708439)) (node (lf 864795044787683500) (lf 135805658841168) (lf 864795044787683500) (lf 864795044787683500)) (lf 9076870068535266394310) (lf 3244321)) (node (node (lf 1318945) (lf 109964048203804) (lf 1318945) (lf 1318945)) (node (lf 181426532859982) (lf 9445723832432693313544) (lf 181426532859982) (lf 181426532859982)) (lf 9372026984762366017742) (lf 3277149)) (node (node (lf 1342130966965370924) (lf 131954818580532) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6510272597) (lf 8117288053041151606810) (lf 6510272597) (lf 6510272597)) (lf 9445854497302812360888) (lf 878307490654584856))) (node (node (node (lf 7379454317793767399556) (lf 1135014321366990912) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639529) (lf 1112518859728715788) (lf 8120639529) (lf 8120639529)) (node (lf 6510321697) (lf 9445795924111591833670) (lf 6510321697) (lf 6510321697)) (lf 141303956250849)) (node (node (lf 32437673615379) (lf 837756401773658142) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953575583) (lf 630578719991365640) (lf 12953575583) (lf 12953575583)) (lf 136905372803301) (lf 3424565)) (node (node (lf 123705863954577) (lf 7084360459103108497438) (lf 123705863954577) (lf 123705863954577)) (node (lf 14832738445) (lf 9445426597056309575692) (lf 14832738445) (lf 14832738445)) (lf 1153054011731837160) (lf 3195245)) (node (node (lf 130304812884109) (lf 1026930679088971840) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967087323) (lf 8560280126788628873242) (lf 14967087323) (lf 14967087323)) (lf 16846119099) (lf 125353654517788)))) (node (node (node (node (lf 1204357) (lf 1026927928699289640) (lf 1204357) (lf 1204357)) (node (lf 12953428113) (lf 9150612004428334268512) (lf 12953428113) (lf 12953428113)) (node (lf 12839492374438441811996) (lf 1044923081460154400) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345131228)) (node (node (lf 9731940489) (lf 1008923977362178134) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 1062947929088426016) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 8707908158857985982556) (lf 15369789603) (lf 15369789603)) (lf 3326217)) (node (node (lf 51129505521677) (lf 125357748519012) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 8117288043145546956808) (lf 141300197695649) (lf 141300197695649)) (lf 16846266603) (lf 3547567)) (node (node (lf 160535408967724) (lf 6862999537914772619308) (lf 160535408967724) (lf 160535408967724)) (node (lf 184724396580942) (lf 8560181039900245147660) (lf 184724396580942) (lf 184724396580942)) (lf 8389566565) (lf 3359103))) (node (node (node (lf 1105927) (lf 1135014320159031342) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 720650710592782344) (lf 1532083) (lf 1532083)) (node (lf 69825364418591) (lf 9445804910420125663264) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 116560313335940) (lf 1117018061242564708) (lf 116560313335940) (lf 116560313335940)) (node (lf 68723570810909) (lf 108859637760070) (lf 68723570810909) (lf 68723570810909)) (lf 129757943210210) (lf 3195163)) (node (node (lf 88521357615255) (lf 864783491727163420) (lf 88521357615255) (lf 88521357615255)) (node (lf 7896134315035445444742) (lf 8707754990291166740488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9298226494919463764140) (lf 3260747)) (node (node (lf 11342766217) (lf 1080966176827719726) (lf 11342766217) (lf 11342766217)) (node (lf 14832804051) (lf 8707863078881247084556) (lf 14832804051) (lf 14832804051)) (lf 974951) (lf 13423370384))) (node (node (node (lf 145138219417609) (lf 1116999922454822970) (lf 145138219417609) (lf 145138219417609)) (node (lf 1466519) (lf 135799081926668) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 8707908141265799938108) (lf 6510338141) (lf 6510338141)) (lf 14167680482238421270592)) (node (node (lf 10805780631) (lf 86871082516508) (lf 10805780631) (lf 10805780631)) (node (lf 1135011022429913260) (lf 1071977669606621276) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1908841) (lf 3227941)) (node (node (lf 35736342749209) (lf 1035933474257109020) (lf 35736342749209) (lf 35736342749209)) (node (lf 1925325) (lf 8707908112678497615880) (lf 1925325) (lf 1925325)) (lf 9372026984762097385646) (lf 3244383)) (node (node (lf 499757) (lf 9150593965840568942644) (lf 499757) (lf 499757)) (node (lf 6510272537) (lf 8781370839695903424538) (lf 6510272537) (lf 6510272537)) (lf 2056315) (lf 1008913529116033048))) (node (node (node (lf 17985404941) (lf 123158725222496) (lf 17985404941) (lf 17985404941)) (node (lf 16711622837) (lf 1112519959240359948) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 1071977664975962192) (lf 8657838161) (lf 8657838161)) (lf 9482770506747171700960)) (node (node (lf 10404224882845128286226) (lf 109962438246440) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819226783) (lf 8707493781512778776584) (lf 12819226783) (lf 12819226783)) (lf 136905372803273) (lf 3473719)) (node (node (lf 123708011454617) (lf 8265105202209998159902) (lf 123708011454617) (lf 123708011454617)) (node (lf 6376005711) (lf 8117288045344570212364) (lf 6376005711) (lf 6376005711)) (lf 2007267) (lf 3244399)) (node (node (lf 516143) (lf 1080987068756918336) (lf 516143) (lf 516143)) (node (lf 14967070931) (lf 7305757417884556427296) (lf 14967070931) (lf 14967070931)) (lf 70926889492573) (lf 774706006654812190)))) (node (node (node (node (lf 1204359) (lf 810742500255236140) (lf 1204359) (lf 1204359)) (node (lf 16174620817) (lf 1144046261780856928) (lf 16174620817) (lf 16174620817)) (node (lf 139103322218709) (lf 8191345248612301635616) (lf 139103322218709) (lf 139103322218709)) (lf 2089087)) (node (node (lf 1204243) (lf 1117010368419266646) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 103366106153020) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693667) (lf 9445795936206219739228) (lf 7315693667) (lf 7315693667)) (lf 3260685)) (node (node (lf 10478164998020239958028) (lf 131956428898400) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1728707) (lf 8781370829800298774536) (lf 1728707) (lf 1728707)) (lf 1639378441399517284) (lf 3260741)) (node (node (lf 6912598055) (lf 9150395803058917769260) (lf 6912598055) (lf 6912598055)) (node (lf 5704933395) (lf 990868890010124300) (lf 5704933395) (lf 5704933395)) (lf 16980582645) (lf 3309953))) (node (node (node (lf 188423) (lf 1008913530995081268) (lf 188423) (lf 188423)) (node (lf 11363716799950966136882) (lf 990890333439754248) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202833862871) (lf 1044938474622943292) (lf 140202833862871) (lf 140202833862871)) (lf 2105473)) (node (node (lf 5838675991) (lf 1144039659006836836) (lf 5838675991) (lf 5838675991)) (node (lf 95509714816837451367415836) (lf 135804584968272) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1892455) (lf 3326235)) (node (node (lf 122608365609119) (lf 864785690750451740) (lf 122608365609119) (lf 122608365609119)) (node (lf 15570903238) (lf 999873890375827464) (lf 15570903238) (lf 15570903238)) (lf 69826438324271) (lf 3211601)) (node (node (lf 15637749897) (lf 9372062977818008420398) (lf 15637749897) (lf 15637749897)) (node (lf 6376054855) (lf 8781695091172493295628) (lf 6376054855) (lf 6376054855)) (lf 2023655) (lf 123158389719136))) (node (node (node (lf 92919001391241) (lf 963877535526600768) (lf 92919001391241) (lf 92919001391241)) (node (lf 2023575) (lf 999897532962947084) (lf 2023575) (lf 2023575)) (node (lf 6510338129) (lf 1044943972181082182) (lf 6510338129) (lf 6510338129)) (lf 141304358969569)) (node (node (lf 12416458905) (lf 105562780467228) (lf 12416458905) (lf 12416458905)) (node (lf 4362592287) (lf 1071984266676387944) (lf 4362592287) (lf 4362592287)) (lf 66527500738601) (lf 3162411)) (node (node (lf 10625756950164884652056) (lf 16107765788) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925327) (lf 5903651734897633214476) (lf 1925327) (lf 1925327)) (lf 16175194349) (lf 3514795)) (node (node (lf 7315365933) (lf 1080969476167958586) (lf 7315365933) (lf 7315365933)) (node (lf 8120868889) (lf 8781496940485470027802) (lf 8120868889) (lf 8120868889)) (lf 17114833147) (lf 1116999920173121560))) (node (node (node (lf 774698310208405636) (lf 126457260564582) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16711622825) (lf 98416626106394) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 1071978764487606352) (lf 141302345490653) (lf 141302345490653)) (lf 9482770504547611443392)) (node (node (lf 837756402512576650) (lf 1026915282704957484) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 6936669400828223897608) (lf 1581121) (lf 1581121)) (lf 9150666052579048063144) (lf 3391803)) (node (node (lf 1008911880453079192) (lf 8264916056523206393896) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7449731143) (lf 8781370831999322030092) (lf 7449731143) (lf 7449731143)) (lf 2023603) (lf 3482023)) (node (node (lf 16040583343) (lf 1135039060378615872) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 8560136014899087638560) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772) (lf 878307491057238046)))) (node (node (node (node (lf 1597579) (lf 1026915282369413164) (lf 1597579) (lf 1597579)) (node (lf 1080969475363537040) (lf 1117024664419237990) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1135030266232520908) (lf 9445723845626832846880) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304358985967)) (node (node (lf 1728659) (lf 131956428857440) (lf 1728659) (lf 1728659)) (node (lf 68723570860061) (lf 999902477677985843) (lf 68723570860061) (lf 68723570860061)) (lf 7315726437) (lf 3211535)) (node (node (lf 52229017165851) (lf 139654084034686) (lf 52229017165851) (lf 52229017165851)) (node (lf 2654308) (lf 8117414143935113560072) (lf 2654308) (lf 2654308)) (lf 139104396091627) (lf 3211591)) (node (node (lf 15503581351) (lf 900825490133614636) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 1071933684510752780) (lf 14698586323) (lf 14698586323)) (lf 16980549861) (lf 107213659177000))) (node (node (node (lf 13355786375) (lf 1116999922052169780) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123072213014) (lf 806229005090111500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 8191345264005464424508) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808609)) (node (node (lf 14429659287) (lf 136355549569144) (lf 14429659287) (lf 14429659287)) (node (lf 103916399665325) (lf 129754385449040) (lf 103916399665325) (lf 103916399665325)) (lf 128108608643271) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 1026919677798285340) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15570903176) (lf 8191345235418162102280) (lf 15570903176) (lf 15570903176)) (lf 140203907735783) (lf 3342673)) (node (node (lf 7181033517) (lf 900825490670485556) (lf 7181033517) (lf 7181033517)) (node (lf 1108007568553951430) (lf 9445804899425009385484) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141303956283625) (lf 16107724944))) (node (node (node (lf 7379382255801213173892) (lf 1035935129564659776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639541) (lf 1044912087350706188) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 8560280150977884684358) (lf 53332689952801) (lf 53332689952801)) (lf 141304358772929)) (node (node (lf 1269787) (lf 16107307036) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 5682227753418909384712) (lf 8523341883) (lf 8523341883)) (lf 136904835916005) (lf 3309867)) (node (node (lf 88521357598865) (lf 131956428505116) (lf 88521357598865) (lf 88521357598865)) (node (lf 1794187) (lf 8191048000041778364428) (lf 1794187) (lf 1794187)) (lf 141303419347177) (lf 3211625)) (node (node (lf 7315234829) (lf 1144046259230720058) (lf 7315234829) (lf 7315234829)) (node (lf 6241869907) (lf 999883785980477466) (lf 6241869907) (lf 6241869907)) (lf 17114816747) (lf 107215269134364))) (node (node (node (lf 918828891447050372) (lf 138551888470140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558541550665754) (lf 846775146974248992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 1153049056546455632) (lf 140752589668572) (lf 140752589668572)) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 1008905282241953844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96718788228421268288241696) (lf 8191047997842755108872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1925227) (lf 3195197)) (node (node (lf 15235080355) (lf 900825489865179176) (lf 15235080355) (lf 15235080355)) (node (lf 909391) (lf 8191201122429109239820) (lf 909391) (lf 909391)) (lf 1859795) (lf 3408249)) (node (node (lf 11745468561) (lf 1117010368754810966) (lf 11745468561) (lf 11745468561)) (node (lf 68725718605853) (lf 8117459193125526880288) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069) (lf 1116979578335592478))))) (node (node (node (node (node (lf 17314234374) (lf 109964250382376) (lf 17314234374) (lf 17314234374)) (node (lf 16174669969) (lf 136355549610104) (lf 16174669969) (lf 16174669969)) (node (lf 12839366271999406669852) (lf 9445624766435030515744) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527037)) (node (node (lf 148439304618014) (lf 131955624009812) (lf 148439304618014) (lf 148439304618014)) (node (lf 9224227824150620029082) (lf 990879885126164512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 8707863122861712195676) (lf 6913040483) (lf 6913040483)) (lf 3178761)) (node (node (lf 51129237069837) (lf 131954281414720) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559293) (lf 6936696422425988169736) (lf 17248559293) (lf 17248559293)) (lf 1007723) (lf 3408193)) (node (node (lf 6778429485) (lf 1117024660258488360) (lf 6778429485) (lf 6778429485)) (node (lf 184724396580942) (lf 891789697402585100) (lf 184724396580942) (lf 184724396580942)) (lf 8389599349) (lf 3219847))) (node (node (node (lf 9463472261) (lf 1026916381881040942) (lf 9463472261) (lf 9463472261)) (node (lf 483379) (lf 806221308240166920) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 9445777888822361391136) (lf 69825498701911) (lf 69825498701911)) (lf 140204578824415)) (node (node (lf 116558434287748) (lf 1035953267949748324) (lf 116558434287748) (lf 116558434287748)) (node (lf 68723839311901) (lf 1071960077420576828) (lf 68723839311901) (lf 68723839311901)) (lf 130307766132963) (lf 3391763)) (node (node (lf 6375596055) (lf 837756396002066460) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511622) (lf 9445579717244617195528) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9298240007368016167084) (lf 3162443)) (node (node (lf 3825541129) (lf 8486529189186280128556) (lf 3825541129) (lf 3825541129)) (node (lf 6241820755) (lf 8781641047976964751372) (lf 6241820755) (lf 6241820755)) (lf 16443416757) (lf 107214867136570))) (node (node (node (lf 145137145552902) (lf 109964250529850) (lf 145137145552902) (lf 145137145552902)) (node (lf 2023609) (lf 1112497969007476748) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 8707863105269526151228) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889394241)) (node (node (lf 7895918115861830975622) (lf 1144052856904466556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9298023808194401697964) (lf 140749501890640) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870068535266394278) (lf 3277089)) (node (node (lf 18144022470681) (lf 954868679756480540) (lf 18144022470681) (lf 18144022470681)) (node (lf 1695949) (lf 8707863076682223829000) (lf 1695949) (lf 1695949)) (lf 9372026984762366017710) (lf 3342685)) (node (node (lf 163834346553388) (lf 8265096207105371308084) (lf 163834346553388) (lf 163834346553388)) (node (lf 8120885333) (lf 8191075029336124031002) (lf 8120885333) (lf 8120885333)) (lf 1153058410315284664) (lf 109964250251288))) (node (node (node (lf 1155211) (lf 1144021520621748288) (lf 1155211) (lf 1155211)) (node (lf 8120639513) (lf 1071933684510515212) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 999920069864292432) (lf 70925010313297) (lf 70925010313297)) (lf 141303956250817)) (node (node (lf 50029859659795) (lf 1134993977180651550) (lf 50029859659795) (lf 50029859659795)) (node (lf 17114341567) (lf 8117197971152999383048) (lf 17114341567) (lf 17114341567)) (lf 132506789388489) (lf 3359031)) (node (node (lf 123708011454623) (lf 900822190659158046) (lf 123708011454623) (lf 123708011454623)) (node (lf 15906480269) (lf 6936696424625011425292) (lf 15906480269) (lf 15906480269)) (lf 111830139851395718072385586) (lf 3244397)) (node (node (lf 129754989961356) (lf 1117002671636545600) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832853203) (lf 8707854079378573721626) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026) (lf 16107724828)))) (node (node (node (node (lf 1335429) (lf 131954482937896) (lf 1335429) (lf 1335429)) (node (lf 16174817453) (lf 1080990369439334496) (lf 16174817453) (lf 16174817453)) (node (lf 123709890978005) (lf 1062937480238071840) (lf 123709890978005) (lf 123709890978005)) (lf 9445872513900345131196)) (node (node (lf 10805715085) (lf 1026938372113596502) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026805) (lf 1071944679626792992) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 8781695135152958406748) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 51131384602653) (lf 16107765904) (lf 51131384602653) (lf 51131384602653)) (node (lf 17248559265) (lf 8191075019440519381000) (lf 17248559265) (lf 17248559265)) (lf 16040943843) (lf 3178821)) (node (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 184724396580942) (lf 8707754992490189996044) (lf 184724396580942) (lf 184724396580942)) (lf 8389566549) (lf 3383707))) (node (node (node (lf 73735) (lf 837768496066019380) (lf 73735) (lf 73735)) (node (lf 1466531) (lf 720650715156185096) (lf 1466531) (lf 1466531)) (node (lf 105784551419033653416149022) (lf 891816085681651772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230)) (node (node (lf 116560313385092) (lf 1117018065000661092) (lf 116560313385092) (lf 116560313385092)) (node (lf 95507501207548606221221916) (lf 1112516664597741638) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 134155989721314) (lf 3244315)) (node (node (lf 105014166282395) (lf 109962437394460) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 8781541966586139164680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9298240007367613317292) (lf 3293515)) (node (node (lf 15637749927) (lf 9297996778346138517550) (lf 15637749927) (lf 15637749927)) (node (lf 16443482325) (lf 8781650055176219508748) (lf 16443482325) (lf 16443482325)) (lf 974935) (lf 116561319952468))) (node (node (node (lf 110510650499207) (lf 1135009370007896122) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564823) (lf 990868890009886732) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 9445795918614033694780) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002361)) (node (node (lf 10268893321) (lf 92368640737308) (lf 10268893321) (lf 10268893321)) (node (lf 1135012671898681516) (lf 1062971569863491678) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 66527500755045) (lf 3309861)) (node (node (lf 53328528793625) (lf 1144019866924613660) (lf 53328528793625) (lf 53328528793625)) (node (lf 1679499) (lf 8781713103371979554824) (lf 1679499) (lf 1679499)) (lf 9372022478413690945710) (lf 3277151)) (node (node (lf 368653) (lf 1117024661063794740) (lf 368653) (lf 368653)) (node (lf 8120885273) (lf 846761397710192666) (lf 8120885273) (lf 8120885273)) (lf 8523849851) (lf 1026904287253135384))) (node (node (node (lf 17985536013) (lf 123158725681248) (lf 17985536013) (lf 17985536013)) (node (lf 12953526425) (lf 1153019920293822476) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 1153042459476590672) (lf 6510223393) (lf 6510223393)) (lf 9482770506747171700928)) (node (node (lf 10404368998033204142098) (lf 1008898685172187176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17114325167) (lf 8781280757807751200776) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3506487)) (node (node (lf 123708011454609) (lf 8412724190796216795166) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449747535) (lf 8191075021639542636556) (lf 7449747535) (lf 7449747535)) (lf 2007251) (lf 3285391)) (node (node (lf 909359) (lf 9150593972437638709312) (lf 909359) (lf 909359)) (node (lf 16846151899) (lf 846764696245076000) (lf 16846151899) (lf 16846151899)) (lf 70926889492541) (lf 878296495940796446)))) (node (node (node (node (lf 1597575) (lf 878300894926897196) (lf 1597575) (lf 1597575)) (node (lf 16174817425) (lf 1080990369707769956) (lf 16174817425) (lf 16174817425)) (node (lf 9298167940976811344076) (lf 8560280130087163756576) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023726687)) (node (node (lf 10109185075051814371347) (lf 1135024766928781398) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 33539064504349) (lf 103362079621180) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693667) (lf 8707908159957497610334) (lf 7315693667) (lf 7315693667)) (lf 3293453)) (node (node (lf 1302559) (lf 131956831551590) (lf 1302559) (lf 1302559)) (node (lf 1859779) (lf 9445453616455050592264) (lf 1859779) (lf 1859779)) (lf 1639370194860933164) (lf 3293509)) (node (node (lf 11745419427) (lf 7084387488397454164012) (lf 11745419427) (lf 11745419427)) (node (lf 6107619411) (lf 999876089399083020) (lf 6107619411) (lf 6107619411)) (lf 16712114405) (lf 107212585435160))) (node (node (node (lf 581639) (lf 1026919680415924276) (lf 581639) (lf 581639)) (node (lf 12685090997) (lf 1062947927477813256) (lf 12685090997) (lf 12685090997)) (node (lf 123710025162911) (lf 1062952873400860732) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841401)) (node (node (lf 5838725143) (lf 1117019164512288870) (lf 5838725143) (lf 5838725143)) (node (lf 95509714830349899516968988) (lf 127555362160720) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 61029942616135) (lf 3375389)) (node (node (lf 122606218076311) (lf 1026915279751708700) (lf 122606218076311) (lf 122606218076311)) (node (lf 13490503816) (lf 1044909887320621064) (lf 13490503816) (lf 13490503816)) (lf 69826438291503) (lf 3244369)) (node (node (lf 128105521160329) (lf 7084387492795500675124) (lf 128105521160329) (lf 128105521160329)) (node (lf 122609976631495) (lf 9445777877827245113356) (lf 122609976631495) (lf 122609976631495)) (lf 2023639) (lf 125353990381668))) (node (node (node (lf 110511187435657) (lf 1008913531800387648) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361316282518) (lf 1112511163147206668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 1062958370958999622) (lf 8657838175) (lf 8657838175)) (lf 141304358969537)) (node (node (lf 12416393353) (lf 13422952476) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 1071986461069115443) (lf 8523358271) (lf 8523358271)) (lf 1621361843598311524) (lf 3195179)) (node (node (lf 10625756967207516225564) (lf 1008922871206674460) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794243) (lf 6936669403027247153164) (lf 1794243) (lf 1794243)) (lf 141303419363561) (lf 3408231)) (node (node (lf 7315234829) (lf 9150449853951027707962) (lf 7315234829) (lf 7315234829)) (node (lf 8120967193) (lf 9445579727140221845530) (lf 8120967193) (lf 8120967193)) (lf 16980599019) (lf 1135014318682636312))) (node (node (node (lf 918813498284261508) (lf 16107765899) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622809) (lf 990890334647713818) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 1153043558988234832) (lf 123710025212065) (lf 123710025212065)) (lf 9482761497348356702400)) (node (node (lf 981871590588432522) (lf 1135001673762045996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 70922862567457) (lf 7305604282303086018568) (lf 70922862567457) (lf 70922862567457)) (lf 8855486620552901755048) (lf 3440955)) (node (node (lf 1008911880453079184) (lf 8412490009113151242280) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 647239) (lf 9445453618654073847820) (lf 647239) (lf 647239)) (lf 2056419) (lf 3391859)) (node (node (lf 130854635823270) (lf 1144046259633373248) (lf 130854635823270) (lf 130854635823270)) (node (lf 68725987057755) (lf 8707709967489032486944) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658288700) (lf 109964250300446)))) (node (node (node (node (lf 1335443) (lf 1026927928967725100) (lf 1335443) (lf 1335443)) (node (lf 1080969475363504272) (lf 1135043461646352504) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1135028616763703500) (lf 8707863089876363362336) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304358985951)) (node (node (lf 10403111059) (lf 131956429316192) (lf 10403111059) (lf 10403111059)) (node (lf 35738221977629) (lf 999902479355985980) (lf 35738221977629) (lf 35738221977629)) (lf 860261) (lf 3244303)) (node (node (lf 2214846487) (lf 963880281621315608) (lf 2214846487) (lf 2214846487)) (node (lf 21744091220) (lf 8191201120230085984264) (lf 21744091220) (lf 21744091220)) (lf 139104127639725) (lf 3227975)) (node (node (lf 15503515783) (lf 9371810775139363586092) (lf 15503515783) (lf 15503515783)) (node (lf 14295916691) (lf 1152998479011381260) (lf 14295916691) (lf 14295916691)) (lf 16980549845) (lf 107213927612460))) (node (node (node (lf 13355901063) (lf 1135014320561684532) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 1112473779751305228) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 8560280145480326545468) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 138554572824700) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021045) (lf 129750358917200) (lf 139100906021045) (lf 139100906021045)) (lf 131407277777095) (lf 3490079)) (node (node (lf 999903581619609754) (lf 864793387331960860) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 745551) (lf 8560280116893024223240) (lf 745551) (lf 745551)) (lf 132507192058031) (lf 3178845)) (node (node (lf 7181131821) (lf 8265006135112823734324) (lf 7181131821) (lf 7181131821)) (node (lf 1108007568553951382) (lf 6936696432321592819738) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905641238713) (lf 136352529252472))) (node (node (node (lf 7379454313395251101828) (lf 131954281373760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543145) (lf 1062926485121556492) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 8707854103567829532742) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751857)) (node (node (lf 17044376608787) (lf 774706006990356510) (lf 17044376608787) (lf 17044376608787)) (node (lf 4228243487) (lf 5903588682303826657288) (lf 4228243487) (lf 4228243487)) (lf 132506789404873) (lf 3326251)) (node (node (lf 106113677910169) (lf 1117015860944044060) (lf 106113677910169) (lf 106113677910169)) (node (lf 1925259) (lf 8559982881516640485388) (lf 1925259) (lf 1925259)) (lf 16175177961) (lf 3228009)) (node (node (lf 12684992653) (lf 954873085050912832) (lf 12684992653) (lf 12684992653)) (node (lf 8255152219) (lf 1044919782925271066) (lf 8255152219) (lf 8255152219)) (lf 17114816731) (lf 13422911516))) (node (node (node (lf 5301985287) (lf 139651400097918) (lf 5301985287) (lf 5301985287)) (node (lf 105016045559963) (lf 891800691847618592) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709958095008) (lf 1071986461069115472) (lf 123709958095008) (lf 123709958095008)) (lf 3252619)) (node (node (lf 18143888236557) (lf 1135006071808557108) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575585) (lf 8559982879317617229832) (lf 12953575585) (lf 12953575585)) (lf 7449976939) (lf 3277117)) (node (node (lf 124256760676515) (lf 131954818482216) (lf 124256760676515) (lf 124256760676515)) (node (lf 14966972615) (lf 8560136003903971360780) (lf 14966972615) (lf 14966972615)) (lf 1859763) (lf 3424633)) (node (node (lf 16174669997) (lf 131956429357152) (lf 16174669997) (lf 16174669997)) (node (lf 68725987057749) (lf 8191246169420499304480) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653533) (lf 1116999920575774750))))) (node (node (node (node (node (lf 1106053) (lf 1008913530189774888) (lf 1106053) (lf 1106053)) (node (lf 12953428137) (lf 138554572865660) (lf 12953428137) (lf 12953428137)) (node (lf 12839492374438441861148) (lf 990879885126402080) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664395965)) (node (node (lf 1216014783430770694) (lf 1117009268907638868) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1126003273486450842) (lf 990890335050367008) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7181492323) (lf 8781650099156684619868) (lf 7181492323) (lf 7181492323)) (lf 3211529)) (node (node (lf 51131384569883) (lf 1135012668878323776) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526433) (lf 7305631303900850290696) (lf 12953526433) (lf 12953526433)) (lf 16040960235) (lf 3440961)) (node (node (lf 160532187676712) (lf 8412499018511429255212) (lf 160532187676712) (lf 160532187676712)) (node (lf 184724396580942) (lf 8117459182130410602508) (lf 184724396580942) (lf 184724396580942)) (lf 8121131109) (lf 3391869))) (node (node (node (lf 1122437) (lf 131954482987054) (lf 1122437) (lf 1122437)) (node (lf 417811) (lf 1112466082901360648) (lf 417811) (lf 417811)) (node (lf 53332690001951) (lf 8781713116566119088160) (lf 53332690001951) (lf 53332690001951)) (lf 140203773386943)) (node (node (lf 116560313385106) (lf 131956697292900) (lf 116560313385106) (lf 116560313385106)) (node (lf 33538661785629) (lf 108857020432435) (lf 33538661785629) (lf 33538661785629)) (lf 134706081112293) (lf 3490067)) (node (node (lf 6375858207) (lf 864777994168942620) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 8117459179931387346952) (lf 127007486189767) (lf 127007486189767)) (lf 8855504637150434525356) (lf 3195211)) (node (node (lf 7046766601) (lf 9150611975841031946284) (lf 7046766601) (lf 7046766601)) (node (lf 761941) (lf 9445723834631716569100) (lf 761941) (lf 761941)) (lf 991351) (lf 107215269789760))) (node (node (node (lf 145138219294726) (lf 1026922978950807610) (lf 145138219294726) (lf 145138219294726)) (node (lf 1564851) (lf 76971183071244) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 8781650081564498575420) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926620958785)) (node (node (lf 1253401) (lf 109961364504600) (lf 1253401) (lf 1253401)) (node (lf 1135012671898730676) (lf 140754065293392) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 9076843046387410583718) (lf 3326241)) (node (node (lf 35736342749213) (lf 1008911876090232860) (lf 35736342749213) (lf 35736342749213)) (node (lf 1679555) (lf 8781650052977196253192) (lf 1679555) (lf 1679555)) (lf 8855513644349823500462) (lf 3162463)) (node (node (lf 163834346553390) (lf 8265105214304626065460) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167513) (lf 8560009910810986151962) (lf 5839167513) (lf 5839167513)) (lf 1121531563521933496) (lf 954870333587488792))) (node (node (node (lf 1269899) (lf 116561655914580) (lf 1269899) (lf 1269899)) (node (lf 12953526453) (lf 1071955127001006092) (lf 12953526453) (lf 12953526453)) (node (lf 53332555735073) (lf 1044956066809086032) (lf 53332555735073) (lf 53332555735073)) (lf 141303956119745)) (node (node (lf 50031738740763) (lf 774711504548495400) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 8190984947447971807240) (lf 12819325087) (lf 12819325087)) (lf 136904835899593) (lf 3408183)) (node (node (lf 106113677861009) (lf 9150449838557864919070) (lf 106113677861009) (lf 106113677861009)) (node (lf 1695823) (lf 7305631306099873546252) (lf 1695823) (lf 1695823)) (lf 2023669) (lf 3309933)) (node (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 16846135515) (lf 8707908122574102265882) (lf 16846135515) (lf 16846135515)) (lf 2072701) (lf 136352529055772)))) (node (node (node (node (lf 1597573) (lf 1116999921246863400) (lf 1597573) (lf 1597573)) (node (lf 16174653585) (lf 1117024664016584800) (lf 16174653585) (lf 16174653585)) (node (lf 139103322218715) (lf 1071944679627030560) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345000124)) (node (node (lf 10805715081) (lf 1026938375871692886) (lf 10805715081) (lf 10805715081)) (node (lf 35738222026797) (lf 1071944680231256096) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 9445777921807710224476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195149)) (node (node (lf 51131384569869) (lf 139651399680126) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 8560009900915381501960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846282987) (lf 3195205)) (node (node (lf 3154452519) (lf 900818893063749676) (lf 3154452519) (lf 3154452519)) (node (lf 22549364817) (lf 8781541968785162420236) (lf 22549364817) (lf 22549364817)) (lf 8389566517) (lf 3408255))) (node (node (node (lf 2617319431) (lf 878307492533633076) (lf 2617319431) (lf 2617319431)) (node (lf 1466515) (lf 98415418146824) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664121374) (lf 990895278289190972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881518900173848766)) (node (node (lf 1237015) (lf 1135032459752079460) (lf 1237015) (lf 1237015)) (node (lf 95509714830349899919687724) (lf 1062958375723958342) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 134156258156770) (lf 3277083)) (node (node (lf 122606352326811) (lf 810742494416699420) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466157489704943750) (lf 9445624753240890982408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 3342667)) (node (node (lf 12416524425) (lf 9298023799943902789678) (lf 12416524425) (lf 12416524425)) (node (lf 134155184283858) (lf 9445732841830971326476) (lf 134155184283858) (lf 134155184283858)) (lf 2040055) (lf 117660831580246))) (node (node (node (lf 84122371432581) (lf 109964250579008) (lf 84122371432581) (lf 84122371432581)) (node (lf 2023615) (lf 990890333708189708) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 990900775847329862) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002337)) (node (node (lf 88520954929289) (lf 98965710602268) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592315) (lf 1112519964743286878) (lf 4362592315) (lf 4362592315)) (lf 57731273498665) (lf 3375401)) (node (node (lf 35736342732825) (lf 123158724870172) (lf 35736342732825) (lf 35736342732825)) (node (lf 1695939) (lf 9445795890026731372552) (lf 1695939) (lf 1695939)) (lf 132507192107241) (lf 3318163)) (node (node (lf 892973) (lf 1144046258828066868) (lf 892973) (lf 892973)) (node (lf 8120967253) (lf 8560136011600552755226) (lf 8120967253) (lf 8120967253)) (lf 8389615675) (lf 1026927927625547800))) (node (node (node (lf 147337511141389) (lf 125357748478052) (lf 147337511141389) (lf 147337511141389)) (node (lf 16711688377) (lf 720660606197432346) (lf 16711688377) (lf 16711688377)) (node (lf 8657838113) (lf 1044957166320730192) (lf 8657838113) (lf 8657838113)) (lf 9482770506747171569856)) (node (node (lf 10404369013426501156891) (lf 810742500590780460) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325151) (lf 9445363544462503018504) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3522871)) (node (node (lf 864779649745617040) (lf 9150593953745941037086) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 663631) (lf 8560009903114404757516) (lf 663631) (lf 663631)) (lf 2007219) (lf 3309935)) (node (node (lf 7449600047) (lf 9371954901322555981888) (lf 7449600047) (lf 7449600047)) (node (lf 14967070875) (lf 8117414157129253093408) (lf 14967070875) (lf 14967070875)) (lf 70926889361469) (lf 837756401438113822)))) (node (node (node (node (lf 1204363) (lf 837764098019508268) (lf 1204363) (lf 1204363)) (node (lf 1080969475363537064) (lf 1117024664285020260) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1008927827197329612) (lf 8707854082677108604960) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 115457138711704186634747966)) (node (node (lf 1237139) (lf 1026943869671735392) (lf 1237139) (lf 1237139)) (node (lf 68723570860085) (lf 135802303152188) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 8781695136252470034526) (lf 827491) (lf 827491)) (lf 3326221)) (node (node (lf 18144022454295) (lf 136355549151352) (lf 18144022454295) (lf 18144022454295)) (node (lf 21744091220) (lf 7305757404690416893960) (lf 21744091220) (lf 21744091220)) (lf 1639378441399517228) (lf 3342661)) (node (node (lf 15503515811) (lf 8264979109117012951084) (lf 15503515811) (lf 15503515811)) (node (lf 6107586579) (lf 1044912086343876620) (lf 6107586579) (lf 6107586579)) (lf 16712114389) (lf 13087408156))) (node (node (node (lf 10134560903) (lf 1026927929504596020) (lf 10134560903) (lf 10134560903)) (node (lf 16443220149) (lf 1071931485487259656) (lf 16443220149) (lf 16443220149)) (node (lf 123710025097375) (lf 1071960072789819452) (lf 123710025097375) (lf 123710025097375)) (lf 70927023841377)) (node (node (lf 10268893331) (lf 1135033563021803622) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187765) (lf 135805256138832) (lf 106115557187765) (lf 106115557187765)) (lf 108203214782563847118798886) (lf 3473693)) (node (node (lf 855771900802187414) (lf 109963242799132) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127556839325832) (lf 1062924286098538504) (lf 127556839325832) (lf 127556839325832)) (lf 13503516619794991923246) (lf 3260753)) (node (node (lf 1044936279962468488) (lf 8264979113515059462196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211661586583) (lf 8781713105571002810380) (lf 118211661586583) (lf 118211661586583)) (lf 8658034793) (lf 125357412974692))) (node (node (node (lf 110512261243017) (lf 1026926277485690944) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 1044912086343639052) (lf 1515577) (lf 1515577)) (node (lf 6510338081) (lf 1071965570347958342) (lf 6510338081) (lf 6510338081)) (lf 141304358904033)) (node (node (lf 101715631349897) (lf 116557896908828) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341807) (lf 1153052355081388083) (lf 4228341807) (lf 4228341807)) (lf 1621361843598311464) (lf 3244331)) (node (node (lf 10625756967207516225560) (lf 1008923970718318620) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925315) (lf 7305604284502109274124) (lf 1925315) (lf 1925315)) (lf 16175194345) (lf 3457383)) (node (node (lf 4094009357) (lf 1080987068354265146) (lf 4094009357) (lf 4094009357)) (node (lf 1794139) (lf 891797393983979546) (lf 1794139) (lf 1794139)) (lf 16980599003) (lf 86870746972188))) (node (node (node (lf 7527046280383705464964) (lf 16107765955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1531963) (lf 1062947928685772826) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 1062977062656868432) (lf 141302345490593) (lf 141302345490593)) (lf 3162371)) (node (node (lf 981886983952621706) (lf 837768496401563700) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11806208975238779568160) (lf 693629114774667272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9150666052579047833768) (lf 3506491)) (node (node (lf 8265006124671624741008) (lf 7084360464600666636328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449862223) (lf 7305757406889440149516) (lf 7449862223) (lf 7449862223)) (lf 2056403) (lf 3539315)) (node (node (lf 11745468585) (lf 9372062987713613070400) (lf 11745468585) (lf 11745468585)) (node (lf 68725718605909) (lf 9445579730438756728864) (lf 68725718605909) (lf 68725718605909)) (lf 141304224768221) (lf 1026907585788018718)))) (node (node (node (node (lf 1597587) (lf 131954482970668) (lf 1597587) (lf 1597587)) (node (lf 1080969475229286544) (lf 1144050660901109880) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1135030266232471756) (lf 8781650066171335786528) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304358887647)) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 1062952873400696883) (lf 68723839311925) (lf 68723839311925)) (lf 7852630117) (lf 3260687)) (node (node (lf 4228128799) (lf 1008916277895102488) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 8560136001704948105224) (lf 1630279) (lf 1630279)) (lf 139104396091621) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 8412724198492798189612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8043744303020015894674) (lf 8191345237617185357836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549813) (lf 107214061830190))) (node (node (node (lf 13356032135) (lf 864793392365174842) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 806232303625043980) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 8707854098070271393852) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023611969)) (node (node (lf 14429642899) (lf 139654084452478) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472885) (lf 130849266335795) (lf 139101174472885) (lf 139101174472885)) (lf 131407277777063) (lf 3178785)) (node (node (lf 999903581619609750) (lf 1008908577555300380) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 876623) (lf 8707854069482969071624) (lf 876623) (lf 876623)) (lf 140203907735727) (lf 3195229)) (node (node (lf 163831125229612) (lf 9150449850652492824628) (lf 163831125229612) (lf 163831125229612)) (node (lf 1108003719927611542) (lf 7305631313796454940698) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956185273) (lf 138551552508028))) (node (node (node (lf 7379454317793297612932) (lf 131954483134528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 1062947927746248716) (lf 4362543129) (lf 4362543129)) (node (lf 6510321745) (lf 9445723866517553774662) (lf 6510321745) (lf 6510321745)) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 783713206245113886) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 6936606350433440595976) (lf 8523341855) (lf 8523341855)) (lf 136904835915977) (lf 3375413)) (node (node (lf 123705863954585) (lf 900814494077648926) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634058124478226382986) (lf 8707556834106585333772) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 17248952557) (lf 3309929)) (node (node (lf 15906349229) (lf 963880284305670208) (lf 15906349229) (lf 15906349229)) (node (lf 6241869851) (lf 1062934181703188506) (lf 6241869851) (lf 6241869851)) (lf 17114816699) (lf 13423370268))) (node (node (node (lf 148437157003270) (lf 963886881576763476) (lf 148437157003270) (lf 148437157003270)) (node (lf 138001394393243) (lf 891800695136108576) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564941984) (lf 1153051255569743952) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3318163)) (node (node (lf 33537319477275) (lf 864793392700719162) (lf 33537319477275) (lf 33537319477275)) (node (lf 17248559295) (lf 8707556831907562078216) (lf 17248559295) (lf 17248559295)) (lf 893035) (lf 3309885)) (node (node (lf 3557138473) (lf 1080987067146305576) (lf 3557138473) (lf 3557138473)) (node (lf 16040714439) (lf 8707709956493916209164) (lf 16040714439) (lf 16040714439)) (lf 1728691) (lf 3449251)) (node (node (lf 16174669993) (lf 1117015866312949856) (lf 16174669993) (lf 16174669993)) (node (lf 53332555767837) (lf 8560181050895361425440) (lf 53332555767837) (lf 53332555767837)) (lf 141304224653501) (lf 878296496611885096))))) (node (node (node (node (node (lf 1138821) (lf 1026913083346157608) (lf 1138821) (lf 1138821)) (node (lf 11611218065) (lf 1080989269927690336) (lf 11611218065) (lf 11611218065)) (node (lf 12839492372788973043740) (lf 999887084515360800) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104127525053)) (node (node (lf 88520417976457) (lf 1135023667417153620) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126004372998078618) (lf 990879886938439712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 9445732885811436437596) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 33537319477261) (lf 123158725263456) (lf 33537319477261) (lf 33537319477261)) (node (lf 17248559289) (lf 720650712538939400) (lf 17248559289) (lf 17248559289)) (lf 15906726115) (lf 3522881)) (node (node (lf 160535408902184) (lf 9150368781461153497132) (lf 160535408902184) (lf 160535408902184)) (node (lf 22549241934) (lf 8191246158425383026700) (lf 22549241934) (lf 22549241934)) (lf 8121131061) (lf 3416479))) (node (node (node (lf 1155205) (lf 1116999921649516590) (lf 1155205) (lf 1155205)) (node (lf 1482931) (lf 806229004821676040) (lf 1482931) (lf 1482931)) (node (lf 69825498701855) (lf 9445795903220870905888) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106334)) (node (node (lf 954862087250788484) (lf 131956697751652) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723570810925) (lf 108863664291910) (lf 68723570810925) (lf 68723570810925)) (lf 1099008067021611234) (lf 3162395)) (node (node (lf 86441664369572614550798358) (lf 109961766223900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127008023060679) (lf 8191246156226359771144) (lf 127008023060679) (lf 127008023060679)) (lf 9298240007368015970476) (lf 3244363)) (node (node (lf 10920940896786378440712) (lf 9297969756748374245422) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7852499029) (lf 8560289126291302236172) (lf 7852499029) (lf 7852499029)) (lf 1040503) (lf 13422952587))) (node (node (node (lf 1188972293469052934) (lf 131954483085370) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466535) (lf 98415686582284) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 9445732868219250393148) (lf 1843297) (lf 1843297)) (lf 14167680482238421467232)) (node (node (lf 2214797321) (lf 1116976280136253464) (lf 2214797321) (lf 2214797321)) (node (lf 1135012671898730668) (lf 1071977664975962163) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 9076870067985174806694) (lf 3195173)) (node (node (lf 53328528793629) (lf 1026926274868150300) (lf 53328528793629) (lf 53328528793629)) (node (lf 1794253) (lf 9445732839631948070920) (lf 1794253) (lf 1794253)) (lf 9372026984762365821102) (lf 3211615)) (node (node (lf 1417261) (lf 1080987067951611956) (lf 1417261) (lf 1417261)) (node (lf 8120967255) (lf 8707583863400931000346) (lf 8120967255) (lf 8120967255)) (lf 1153058410315186360) (lf 963877532842246168))) (node (node (node (lf 1155085) (lf 117661167542358) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 1071933685114978316) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 1062970465587003472) (lf 70925010313249) (lf 70925010313249)) (lf 141303419248833)) (node (node (lf 50031738707987) (lf 837761899331797032) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 8559919828922833928200) (lf 17114325179) (lf 17114325179)) (lf 136904835899561) (lf 3424567)) (node (node (lf 123705863905425) (lf 8265096195010743402526) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465223) (lf 720652911562194956) (lf 5436465223) (lf 5436465223)) (lf 2056437) (lf 3342701)) (node (node (lf 385063) (lf 8265105220901695832128) (lf 385063) (lf 385063)) (node (lf 14832853147) (lf 9445795899922336022554) (lf 14832853147) (lf 14832853147)) (lf 68727732019261) (lf 138551552344092)))) (node (node (node (node (lf 1138823) (lf 1135014319756378152) (lf 1138823) (lf 1138823)) (node (lf 16174817449) (lf 1135039062526099552) (lf 16174817449) (lf 16174817449)) (node (lf 123709890928845) (lf 1153009474127659040) (lf 123709890928845) (lf 123709890928845)) (lf 9335178535360133824700)) (node (node (lf 87970662154376) (lf 131955758227542) (lf 87970662154376) (lf 87970662154376)) (node (lf 35738222026781) (lf 103359462211635) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 8781713149551467921500) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 10478164998020239958042) (lf 1135023663994601556) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630403) (lf 8707583853505326350344) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 3227973)) (node (node (lf 6912548903) (lf 8264952087519248678956) (lf 6912548903) (lf 6912548903)) (node (lf 5839167571) (lf 9445624755439914237964) (lf 5839167571) (lf 5839167571)) (lf 7852564565) (lf 3539327))) (node (node (node (lf 4764803079) (lf 109964250480692) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 135798813491208) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424395685918) (lf 999902477678149692) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9408965512754617893054)) (node (node (lf 2080579607) (lf 1135032463510175844) (lf 2080579607) (lf 2080579607)) (node (lf 95509714830349899919622172) (lf 120958292295760) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 134156258181349) (lf 3293467)) (node (node (lf 122606352326807) (lf 837764092583575580) (lf 122606352326807) (lf 122606352326807)) (node (lf 128106595147913) (lf 990866690986868744) (lf 128106595147913) (lf 128106595147913)) (lf 69826438324327) (lf 3178833)) (node (node (lf 15637881001) (lf 1080987067548958766) (lf 15637881001) (lf 15637881001)) (node (lf 1761367) (lf 8707908114877520871436) (lf 1761367) (lf 1761367)) (lf 2089207) (lf 123154967126112))) (node (node (node (lf 110510650499205) (lf 954870336271843392) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368215) (lf 990868891822161932) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 999907975236288582) (lf 53332690051105) (lf 53332690051105)) (lf 141304358969585)) (node (node (lf 10805780617) (lf 102264245534748) (lf 10805780617) (lf 10805780617)) (node (lf 4362592303) (lf 1071984262045827123) (lf 4362592303) (lf 4362592303)) (lf 66527500754985) (lf 3457321)) (node (node (lf 53330676293661) (lf 125357748158492) (lf 53330676293661) (lf 53330676293661)) (node (lf 1794255) (lf 9445804897225986129928) (lf 1794255) (lf 1794255)) (lf 141303419363565) (lf 3342687)) (node (node (lf 4094009357) (lf 8265006138411358617658) (lf 4094009357) (lf 4094009357)) (node (lf 6510256153) (lf 8707709964190497603610) (lf 6510256153) (lf 6510256153)) (lf 8523833403) (lf 131954482806808))) (node (node (node (lf 147337511141389) (lf 125357748936804) (lf 147337511141389) (lf 147337511141389)) (node (lf 12416524441) (lf 720660610760835098) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 1062971565098647632) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506746634698944)) (node (node (lf 10404369013426501148690) (lf 837764098355052588) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9371810785588751483038) (lf 5903651732698609958920) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904835670185) (lf 3359035)) (node (node (lf 1008894837821472912) (lf 9371954882630858309662) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6375989319) (lf 8707583855704349605900) (lf 6375989319) (lf 6375989319)) (lf 2023635) (lf 3342703)) (node (node (lf 16040452263) (lf 1117024661869101120) (lf 16040452263) (lf 16040452263)) (node (lf 16846119067) (lf 8191201133424225517600) (lf 16846119067) (lf 16846119067)) (lf 68726792364093) (lf 878304192522305566)))) (node (node (node (node (lf 1335435) (lf 109964250415148) (lf 1335435) (lf 1335435)) (node (lf 1080959579624636560) (lf 1144046262049292388) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1135030266232520916) (lf 8781641058972081029152) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 115457138711704186634616894)) (node (node (lf 1269907) (lf 1026943873429831776) (lf 1269907) (lf 1269907)) (node (lf 33539064438813) (lf 990895284127760444) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 9445795937305731367006) (lf 7315726437) (lf 7315726437)) (lf 3162383)) (node (node (lf 2214846491) (lf 138554572406908) (lf 2214846491) (lf 2214846491)) (node (lf 2654292) (lf 846751502105542664) (lf 2654292) (lf 2654292)) (lf 13429788191944845590572) (lf 3162439)) (node (node (lf 11745419399) (lf 9150422824656682041388) (lf 11745419399) (lf 11745419399)) (node (lf 14430150867) (lf 1062926485121794060) (lf 14430150867) (lf 14430150867)) (lf 16712114357) (lf 107212988088350))) (node (node (node (lf 11208302727) (lf 131954483036212) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675520925874) (lf 1071955126732570632) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862815) (lf 1153024867290447932) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345)) (node (node (lf 10671562903) (lf 136355549110392) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472891) (lf 129749620490291) (lf 139101174472891) (lf 139101174472891)) (lf 131407277777123) (lf 3490077)) (node (node (lf 999887088878043286) (lf 1008905279020367900) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127556839325832) (lf 1071931485487497224) (lf 127556839325832) (lf 127556839325832)) (lf 13503584176538449985582) (lf 3293521)) (node (node (lf 3959808045) (lf 9150422829054728552500) (lf 3959808045) (lf 3959808045)) (node (lf 122609976533143) (lf 9445795892225754628108) (lf 122609976533143) (lf 122609976533143)) (lf 113643749955258445950943288) (lf 126456924602470))) (node (node (node (lf 6198790635083801870468) (lf 1026927930309902400) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362543157) (lf 1044933529236733964) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 1153030364848586822) (lf 70925010329681) (lf 70925010329681)) (lf 141304358904001)) (node (node (lf 828750302635278472) (lf 125353990062108) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341791) (lf 1153052358504087662) (lf 4228341791) (lf 4228341791)) (lf 1621361843598295080) (lf 3260715)) (node (node (lf 10625756967207516209176) (lf 1117010363385823260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925339) (lf 693631313797922828) (lf 1925339) (lf 1925339)) (lf 17248952559) (lf 3539303)) (node (node (lf 7315365933) (lf 9150593969139103825978) (lf 7315365933) (lf 7315365933)) (node (lf 6376104027) (lf 990876586591518746) (lf 6376104027) (lf 6376104027)) (lf 16980598971) (lf 107212987154460))) (node (node (node (lf 918828891648401546) (lf 136352865214584) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094124059) (lf 1071941381091909658) (lf 4094124059) (lf 4094124059)) (node (lf 141302345474209) (lf 1071984262045827152) (lf 141302345474209) (lf 141302345474209)) (lf 3195139)) (node (node (lf 981886983751221386) (lf 864790094165835828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11806492703664705601592) (lf 8117261021547782684680) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9150666052578913616040) (lf 3522875)) (node (node (lf 1008911880453030032) (lf 7084387486198430908456) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 778319) (lf 846753701128798220) (lf 778319) (lf 778319)) (lf 2056371) (lf 3252619)) (node (node (lf 12953444525) (lf 1008923977697722454) (lf 12953444525) (lf 12953444525)) (node (lf 51133398294557) (lf 891800692518862880) (lf 51133398294557) (lf 51133398294557)) (lf 139105067180253) (lf 131954482855966)))) (node (node (node (node (lf 1597603) (lf 878307492130979886) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 1144052859924365436) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 9445732852826087604256) (lf 1826911) (lf 1826911)) (lf 141304358887615)) (node (node (lf 14295670937) (lf 1135030264486920288) (lf 14295670937) (lf 14295670937)) (node (lf 35738221912093) (lf 1062952874139287612) (lf 35738221912093) (lf 35738221912093)) (lf 893029) (lf 3293455)) (node (node (lf 6375612447) (lf 1117002668952191000) (lf 6375612447) (lf 6375612447)) (node (lf 1468220762757849094) (lf 8707709954294892953608) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 139104127590573) (lf 3293511)) (node (node (lf 1384489) (lf 1080987067414741036) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 8560280119092047478796) (lf 1744981) (lf 1744981)) (lf 16443547861) (lf 107214464483380))) (node (node (node (lf 891803995751907463) (lf 878307492936286266) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1515687) (lf 846775145632071692) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 8781641074365243818044) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590881)) (node (node (lf 10671546503) (lf 1135043458626453624) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 130853897093200) (lf 139100905971885) (lf 139100905971885)) (lf 131407143526599) (lf 3211553)) (node (node (lf 999903581552459926) (lf 131953878056988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 876635) (lf 8781641045777941495816) (lf 876635) (lf 876635)) (lf 140203773452463) (lf 3244381)) (node (node (lf 163834346455084) (lf 9371810779537410097204) (lf 163834346455084) (lf 163834346455084)) (node (lf 9076798001593970114710) (lf 720660608143589402) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284712) (lf 139651064135806))) (node (node (node (lf 7379454317793767399558) (lf 1116999922857476160) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825541145) (lf 1062926485860220940) (lf 3825541145) (lf 3825541145)) (node (lf 8657838173) (lf 8781650087062056714310) (lf 8657838173) (lf 8657838173)) (lf 141304224751809)) (node (node (lf 50031738724379) (lf 810734804009386014) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 7305541231908302716936) (lf 12953575611) (lf 12953575611)) (lf 128108608430249) (lf 3391797)) (node (node (lf 106113677910161) (lf 8412490003615593103390) (lf 106113677910161) (lf 106113677910161)) (node (lf 15906611405) (lf 8781343810401557757964) (lf 15906611405) (lf 15906611405)) (lf 17248952553) (lf 3178861)) (node (node (lf 15906218125) (lf 1008916280579457088) (lf 15906218125) (lf 15906218125)) (node (lf 6376087579) (lf 1071941381092147226) (lf 6376087579) (lf 6376087579)) (lf 16846250171) (lf 123158389325852))) (node (node (node (lf 148439304486918) (lf 1008922877850550356) (lf 148439304486918) (lf 148439304486918)) (node (lf 855787295844221082) (lf 98417028759584) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589668512) (lf 1153052355081388112) (lf 140752589668512) (lf 140752589668512)) (lf 3547567)) (node (node (lf 51129505521691) (lf 1026922979286351930) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197744801) (lf 8781343808202534502408) (lf 141300197744801) (lf 141300197744801)) (lf 8255299691) (lf 3350935)) (node (node (lf 6778363945) (lf 1080989266169593896) (lf 6778363945) (lf 6778363945)) (node (lf 16040845519) (lf 8781496932788888633356) (lf 16040845519) (lf 16040845519)) (lf 9224480056518695862450) (lf 3539321)) (node (node (lf 12953444497) (lf 131956697792612) (lf 12953444497) (lf 12953444497)) (node (lf 68725718556701) (lf 8707755003485306273824) (lf 68725718556701) (lf 68725718556701)) (lf 141304224522429) (lf 878300894658461736))))))
set_option maxRecDepth 524288 in
private def p22229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1db63a6876c9bc311dc185808d1bbf033c0bb4dd1819e37426eec3051ba536260ec8d889bb71a1434c804300fe0314089816e9ba700d46e9468d8f061a346ecc1d900d5375e17d81f10435375625884f29b87021c6e14dd3806e094a6e8cdc90145373e25984d29b9b0dfc1f084730879372e0e9806c9b93004402b4dc7893e13f46e2c31919ea144a6e1c06306c2008c03946898dfe1a226a1cd4300d101860d8805f80be00140304dc18b32182a6d2c02f1b5d32e611c856319721b921f1c3e30afd36166c2836f06e231c267fccff020e369267fcb6702022efa357cccb0d5d1bb611c87090dd91aa63c186a88e7b33fc39e4dbf8b7219ca6dec5910c1536ee3428db98f061a326dbc31106b935960328d64994308a465047418e821dac38845db8bb618aa6cbc5ef0a291b466cb86d09b6b009402b4db38bae1062141c22905ca0a0a6d8c68d0f061a146d7c0c7008536b611482829b5715fc6c6831306b91dce3b985629b53009c6d3c09701511aee3a886ba9b4b03f45ab4da3892e33626d0c4610805367e19d83a5071a100c6cecd770e611d863b087830e61366e6b1806a9b331d7c3c086d1037d33ae1d28cea99e7018c6794d218b6634826cbc7810e150a0611482809b2b09dc4914d9387c210626c8c7390d8b1bfc3624d8f9b1a0d7268fc5b31a3d3636286850b0afd362e1cf8cea9a970f846a54d89893e33626c3c49f0a25361662f8c5506ea313a62fc36b06d2317a6c1c49f06350c2623a83088c4b18942204d818c3a151a2ebc5d7050135fe189857e8df31e0c37c4d7d889a10126bdccdd0ebd35e606780588df71dac37d46958dfe1a5230cc5530c32151a361c76b0d8535de3c1873c877b16cc1de4d758e6235ce235838c9ae3111c1c64d6f87c2187423884409adb11bc1c64d6b8b36182a6b4c065012e25d26b3c4690719359604b83ed01e5358e34a86ff0e720e326b0c5b30b5e11126afc5b30b5e10ea261c2470af6130a6aec349068612ec2aa85448b7716ec2bf46ad8ed61ab2184c61d08810bfe17f830904a5356e116822b0041356622e846b1821355e22e8b9c8db301ac349874d0db206fa6aac5e50a29117e22f8d5508a211746434d5588be31ac2248c7288bf114c234845f18c506ce0d980d300b9354e0c78c988ecb11941c644438e9a1d92137c26f01ad10fe221834f087d1b8e2d782e70dc518ae2d7862a846f08a415c82369aa300ac1b68d4f80fe1a5e02186970f021a0a6a6c241047a04fa6a5c47308313526015806b0d1a1e0c34280429a8f0db46a2c06b1a871a5437f8739070d1cb639683409a830e1469fc3171a7b1c343984d3b80d61e2e1c286ef8d2a1bfc39c45c38b5a170a359c6ef0f161acc08744ef8b5a13ba343c7770d0d171e2d6826d09d2171a69cc5ad0b8d34de3c18760997b16b465e4d3584e632f2699c06505c2030409a4d3189d634a213cc22301ba09e2697c22304f134b60328d2b848208f409a47898f161e22694c5ad04e21702693c3df024203aa68ccd1900d5349618b8d238d321c363c1870c99d7346c03444ef89de33aa690c0c11a3f0e5c1de4d1d80d6346e18b8d198d2a1bfc38a4d178e361ddc34d46e18efa1b8268ac78b0ddd0aee03282bb19c1344e0818aee9a23128c2bf413b827608c2682c5ad04e23412687c5ad09ce170245bc5ad1a092266175854490b7226445b864510b534361738d0c8463088411847718b5e174431346cf8ee21b3a686c065050f08a42ee8286996f32dc118477b8efa1dea09dc6df0ef104de09b824b0275342e3468cff8f061afa383c2ed19fd19fe33f870697c32f845cf80fb182533fe03280c119fd1d563b887549a0f16b42c98d07047e1702684c5ad0b2e09a42e04d07890e131236fc7870dbd1b8e2ee862a8d031a0437182389a0b16442e04d03897a094a680c70105e933fe21c813e994708a46514833845216bc2ee857e902320440bf817d1065204640c8181102133f61138236994717746514cfb83a613f428a49778ba218a24bac3e701e524a64948975052625da670c2290bae0a122b4c5ad0b26339213fc22904fd12be2d68ce0895312a42b484ae99f317ec339841304e216542e24cf184de035c12781b4943727bc50d863714391d762cf84a6860f018c67842fd860e0bf4129467d8cfa1d7267bccd719b633d63b1870f8eee1c3a679c36119e3009c0394cef84da171a195c30f065533b62d68ceb84e2171a674c5670aea0eb2673c26f0172035a672c2710b89338e13985c699c309cc2e24cdf8b2616fa66ec7810da1336e24b831899b301ac33dc68f0cf61c3c18c4cd7892e144a66ac69119a71dac3a04cd1893e0c62667c1a5030d33360d28044999719f436c4cc9819e0282663c3190312331638986cb8e9a1b2a1f4c3e90afd1b4e3c186d299870204655ccab0da533061f6835c997f00bc0224cbd8b22170a65dc49b030d0fd61fa851699731e1c3b947178f021c5a65bc2390dba1e2c3714cb580660202653c2ed0ba2329a659c33d037d32c63458caf8f021a5a656c0cd04a51a9e3c086a699571e0c34c4ca98eca1d3434946c98eee1b221fdc3fb0b1617ca653c5af086e19343154ca586fe1522651c2e7050d328617385dd050528660cc84c6930728642668982993f02e41dd4c9d835e06ac1294c9b80760cb264cc4830969) (ReplayFast.packedGroup 6 0x2c5c0158a91152a156c73081cb00d61a2c3478caf0d0e1c3c0218317018a0e7c33a80910146001c0058d0f186a14141be84bb091a390a730c48f1cbf0c6438a86951ca939760e3806a9b3f044c0968d9f06ee30ba6f5c1a50ed637ac0224e5b98622ddc58b802b034a01143428e599b7239560e5806a9c870d7c29086011b6f17dc1f18db70afd38ae28086e69b7736ec0344a8f9c562dda3b1cb170ec6072c035868b0d1e1c5c343870f151d1d8e34c869b1b721c34343876300d538ae03d8c2b06e62c5c0178e55186a141419b854d039601ac3458caf0e2e32d418f81e5076238ac7214e57824201fa72acb171ca7072c035868b1ca332bc6874e4f8f06015a726c35f1c9717ec2904e49833e06c40c3849b1861391e33a8e458d1601ba721c373162e00bc2a284b1064118be17385dd0c5d34462528d10996732cc67c4d0f86f2343a549c34306a21492547cb17063200bc5478a9306e632d40f48cbf00860c846cf81eb03ce1dac0d1875b015e1d543724397872e0eea720c5050aa2149271fc55b095538f6282854d0a4938ee702873a995b0f5c20140d581aa32b271cc3b7018538b61eb8e2c9c6f1a540344e019af60c5a38ec49b0e3935ee38b870a8ed7126c18c4763997e1d2e0bf83188e3b0c64259870b0e2e0c8226ac0cf00ad134e215874b0e390c2626a817f09a501ee619830916ee07346bd8377185e0de461a876b185a0cf4700849f0876145c03d875f0ec619d4364870f0122062418d822f073e366601380a88877127c6cc85168507187421d40bf8bc20a0a05dc253017602fc0104e35995e01fa719c6ad0d3a01fa718c085195606fa70dc6c7030d386600880589af730cc27e8c331c3235ec1848b770116386c24f8e150e261c2c22186e70a2e0f5c7008c2e9c5f021c1834e2d8892100a660c37f198138ae1bf8c2e9c5300e40104e278d320202712cdeb0631099e1338cfc9c4738740df4d7b9af630d2710cdd300ad387e38583169af730cc27d830916ee022c70d81eb093e06fc6bd85129c3b1b6c3964e1b86122ddc0e3802700e138663b58c2c9c2f1d143a94e15874a0c6a709c08d0362086a708c1eb037d0c8e25883af06450c263b58c2d18660c2419e837906ee30d461781d31c0214543b18e0f8e1e382e1d283169c0317a47008475186d0c2661981d3061201ac3b58c331c161a2a706c3dd01d9382e61684fd1c15380e185855704350c2661981d3061201aa6c3c39f01450c266c3876b185a30cc0e984fd061138062f285e9186e0c2c2ab8dcb8c3a19ba066c0cd0f050c2634984430d2a14542f48c370e5a0f541eb8309185d361e3b58c2d186630d470084fb1b96040c5e581d31c061d7c6c34dcb9b9613ec3458e0b9c0638145e54e03825a380a702c3dd0dcd38066198c350ed630b47008e051bb138262d18cfc9c0b13ec349868b0886074c7024e0789660c82702c5150bd230dc23a8e03985e0f5c3734e018ed630b46198dd9186a13ec349868f08861a1c0e985150bd230dc185817302e202340628b171bff00ac0214dfd84ea070a6fdc1031aca2f2a6fccbcb1bef025c0794ddd85f637726dac0cf1b6937d61cf83169be70ec43c04df19b3e06c410d805f03ca0cbc0428033185537be69180849bdb0df46d9c4bb0a89367e58b8d85805601fa6b7c08d02da377402b4d53819203441294d3586fa0ca2693cd691795343e0158d0783d6020267cc02b0101326604b80a298bf177417382808f2304846938787800201fa3c2c4bb06551e0e0d481ad04a51e06019831e8efb08a46d9477786be33e23bac45d1b3d1dce1b383868c33143430c41b3804a06ca184c37f061118961bf86248eb716a46a947518b52326225ac5a9096916de2d285b68c2f169c30b46158b4e18523a6c4cb1405175e11485d68e1336141b38c5e8dff0dfc6b746f78e121bda352c77d0d491b6e37f86da8d631bfc35846a18dfe1a82375c7830dd5000e3c180028d8f1e0c36340938ea2024a35bc7510d6d1d163c387728cef1e1c33b472b8f0e1e12378c7870de11ca63a687908dfb1d3437e46798eee19e2393c7770eb51c6e3bb871a8dcf1e0437346758f0219d2392c7810e89158e3ba856286831ca41a047238e4e0d02375c72506811ba639583408dcf1c8c1a042398dd608e2372c6e904711a9637382388d471b9411c40938d4a024a33bc6a30125000e33b80028cf319e400146758cea000a677c073068e03ca65ac373196933962d68d348b8f198c2e349778b5e25da138c2711a1d136626c8d0692eb01944ba4ce38b5a338a66fc5ad19bd327e2d68cee993716b467240f580ca03d2078c06501e103de03280f681f3019407c432d861e0cb250cc30f1935189e2d78626850b08a4142462f8b5e18ba314c5af0c5103ce03280f2873b0c441ce407780c601da03cc06300f101c603180708b8b16b42e245c18b5a17022dfc5ad0b7d18b62d7862c898b16c426245718b622862263c5b1098d13062d884c086530c3c194448d862612320bdc22b02f501d6031807480e7018c03945698b66327a1dcc5b307710efe2d983be877716cc1dd44c38ae2130a273c4e70ad11dae6198de716ee018c045836100ee071c6e3474b8ed61d2a6f5c70d0d0937a6021868d0d09379e6c48c3287cb0df41ae43e387ca0f8a6f2c68d0d31378e1a1834f0829)) (q (ReplayFast.packedGroup 6 0x3bbe27c85e50a4d39e62828e7906b93a6674c8df69ddb0d5c2924eeb87ce1052774c35708293b9e23882829dcb3b2c1c24ee388d63b861b683850e663b7e3438e489dbb02440534edb821201a26d2c36708d6369476cceb107090a0e1bf82829c6b38d43414e599cb21cc276bc34119a6100276ac12d1bed3b4e2d684f09cdb14ac29285d31cd9391e0e58e469da319e43474ecf8bf611dc20c8ecd86ae1482762c36d1d8a0e12765c6a10e713b26373872e9d8f022c1834ec58e5e32bc6c24ec3822e01fa760c46507093afe3978382997f32fc3b98eb18d121ce2750c0031bfb19dc3514d9d8bf6104a6c7c71b0e651bbe3778068995336742044c2d88861cdc1c34beb8a2632a40354bcb8ee61bbc0354b17861e363a46accaf185d074e1f6813c80c33a8458b81d30112074c7508b17004623540308beb060e33cc038834706c630b40e38c3301fe13f424f8bcb0632025c38980f7199637f2750c06117d623540e98eb106c230b407f8bcb068e025c07b827506c630cc27e849f039a3a8275ec70d062d3ae628285469d67168467e4cc5998a0c6238ec71d08553a9e1d28ea6998b33140c34e1b833e085a6f3c48f1c7930d61b886949863386c3424c2b87ba368246ac1d31d660d846168c3117960d1c04b80f7074a37dc17288d5185602240e948d586c223546748280985f00cc6174c3183a63acc1b08eb8985f0dcc03f4c2b80c22fac58b802b1bce2c5c0158c2f1d66361403e837906e6079461a8c2b03a60d8c6198d5d1862336c38a8689199930be0308beb022e2f2c0308beb0226047c6fb83ed185d3ace75981d3004e01ce04480729d7704f412080b71cd53ae661683dd00c22fac1d28da10e7e1c3c18b4eb7811233ca75acdf508293ace58b8eb1805601845f581d3004e01e40ef8daf18663abe3428ead893e1c3418c4eab8d423792754c4fd0dd5363e1be8d8e9bd303dc6f480f29d4f0c5c3a08cac9d4b09642db4ea383d632d2750c1c31d3f1b4418c4e9d883210542cd85d30afd0b9e2ee82e70c51379e6f3869a9d370bc410d4e9985ca03da661c1eb1986384274bc08900eb077c03a4e9583d638c26d0c3a51b413a4e0ca848b02f53a4602980a29d1f044c6fb4e8d86ea1b9a33dc67b00dd3a1e1d48e6e995b113c6564e7b82261112733c09701ed381e1ae80f70bbe0a026fdc501037d2dde1b88e0683a72ddc0308beb03a630b4675c10919d536c60158db09bcf1a1c6d74da381a6374a366c6810d9a069a0e9c06117d62ddc6d18c2b061e379c1af8e8703a5349e655808283a7379c6d18c2b03a62ddc03486930d161a3c6658caf0e1e349c6fd80291ccd37ee1af830f1bf601fc73d800f1ccf399c18c4d6f861e35ba733c49b186201ec7334e8b8d861a72744c683195e37926f3cde716ed00f601e82529bcb0ddc08f807e9b472ddc6f283730066368c0308beb19622f2c1f3835f062e0e7c20d85f71bee025c07b82e50501368e6d1870a9cf30c4c7214de596ee37946194cb180660dcc08b80fb0f0b01fc658806883a701845f58b7703a630cc1af8785061e39e40158b17065e30c47418e8781f62f2c03283e7012e349c73d8df701ee0b942eb8281083614241cf835d062e0df43858c35195e07ac0414e8586be18041d5841a9d0701a4740c68f1cff1c3c3b54e7d8a0a33060328cc09a4f01845f58113022e349a73cc30f03a630cc1af806117d639e403480fb179601941f380971bee03dc08982e51cf601fc34c870d062e0e7c2eb841a9cf70d941bc835d0a0a30d273cc06117d61a3c343870f0632126c618832f1b5e2c5a3c2cb7703a630cc1af806117d630ac1b980330f0a1a646dc870d00d20c5c07d839f179639de1f38df7012e106c07b8de985ca175a1cec39d0afd32fe0d28cbe83a737946158de900562c5c19781d3186137a60308de518562fac0e98c31065e2c5c0638de89c93031c6ff4df98cf601a26f2c373006637943c24da3995e1e120e9c1d31b451e160308beb1bf601fc08981171bf101ee1be878480c301ec54a80609be3009c03c4d6f8a0a0f9254ac3630116077c03b4061800a033c0304a918bf632f2030c0051c922a440304a8f8b2e2a3a030c08d00c12a4600280cf1c9200141978c2b06e601ec5488a95011a06c42ad802500ae004405080a3073e168c18b8cfd0e1608f41828caf1ade044c6f84e49800a033c7244e7586ee04840414e698142168c0514e4998620014734808d00be126c7248b769ce711dc20c4e7189363362737c5091cdb141c2bf4e6b814238240514e69800a02345bb8c31066200e401280cf00ae126c724c3190e261b2c0e58e489ccf398461a4e658642079425885449cc70ec418f4e61839638462808e109cb70f8c2bf850906b91d8e24783188e3b1bac3a346958a021baa27ac3710e39001634a8b771cb601ec58b8763185600ac5488a95000a30d468786990d3636e4386868700d60c640bf8044800b156c282837d09760cac2a28011000a00f401d81f11aa6094c64e80a104d213d272bc19f008936ce282837d0a9a36ca6fdc3e107ce30bc5e58d9f86ee395a547c2690b850e7604c839c81570c8468b8cb4814b02ac00480a48d2b2ddc58b8a8f185a0e94675831702061c2c38a8bcb195e1a540358d9f1bf637dc61783d506ee1b9c0dc8cf8951f2ddc5478e5b00f6) (q (ReplayFast.packedGroup 6 0x134054809700a22fcc0308b7d08de24ac4a6405180a6014412a8c0b16de2f1c234810112990956179894101fa041c5ae405180a601445f382131e0a0b8417184f7140611045f28f47192500b62ce859b005a02920abc78b00d1045618783e4816b05146a8402d8b2218142fc85990c02167402a840d0b0217942cd86f902ce23e406284470ace02d4137847f06660ce45f3837b09be25e43608f0101720c9c21980d709e237dc12a8dad124a0e3439b87330e721ca434386c50c9205540ab85a705ba24a454e8b1f179e010c06e8115005a32dc4d949298b3a24b4106828e924b30cc55d8ab717ba24a407e8943128e252c492893b12920e8416e81150b9e063c4c6c48319711b064c68c33166a266476f86c0933305540ab811301fa37dc5ee498d86f617941c687370e721ca4362864902aa184473d497985e601847708b1e926b03ec03440b58b2218142fc85990c02167402a85e50b361be40b388f9018a111c05a826f17ce276c49a8941131a041c07e8979133213dc5d78da917c926664dc82a5041a26624c6c0c5163e25e4624898d09ed24d61798b1f126a2636106838d0e621ccc3868687063201240c0817f1319276e30285990c02167402a85e50b361be447c89db05e601824edc6050bf2059c2f285910b32166c300859d00aa103437c826f17ce15ac47c894113c6276c1e189dd0ad210cc6fb8c3301fa2f725f3c26b0619286605c83bc84df092c11e80d6816b059c2f286050b32166c300859d00aa1be413780b50152009c047493986f611fa47cc1671816059c47c8b0e89bf137c1378ce7143124ce3438733071923ae39986871bfd1be60b3804d0df22fcc6058d710e6236e4475808916de04046d38bc691d701a40448b6e8df3014c0268051018a111c47589330df2018249ac4f714063122499c061020e03f449a8da917b923ae02688eb1266041c07e8089126b369c5ae4933925602245be492b81f6369c5e748eb80a6014406284470df202245be88cb9ac601a237cc2f302ae1afc37c892b056624e44a3820902fa24ca159c17f03020aca02ac59d0c02166c2cc85f90c0a312c02a8f5b11d62f9c5a688cb00a6059c6138c97129e24d40c0892a919718042fc8be7169a3d6c02a8605189616742cd8599019e309c4658c97820e3d445db4be791d63d6c30085f918fa23e622380c511af00ac1b68ed90085232e46b88cd0302232a475cf5b0c0a18042fc859b11d62d3447c8bb7189607540628d4891f32d340628f0718fa0f841f3802b06da325c5f381211a9d23ae7ad86050c0217e447588f901122eda47cc0cf184e312c0ea8f5f1b3631f2475c6010bf23d6c0678c2700aa1814625859d19e62edc08381d500de1a3c38780cf184e0c647af88eb030223e27afc46b18f93d7666e81bc9eb716742cd80a49eb30d9c7abc46b07093d5622c838480ab166c2ce805501493d3e1b987809e9b0db46a148d386da0e1202ac6050c0217e42ce859b00aa234c5a680c518963d343418caf1e9e3d545db81070202309c5f381591ad13d567a88c2702ce3c1c1f083e718fa325c5f3836d1ea704846c24f5181fa36a45f34f4f818a2d347a686870e661a0c65786851b7201a45db8f4f18fa309c1b08b4d00560db46f28385192e111c1f084149e9f059c78383e107ce325c3c88be69e9b067c02448d38c0217e402a8b4d0c0a312c0cf80c500921a146dc8cf3176e075403540558c0a18042fc8c4b00aa01440678c2719e62edc08388d28c1310442cd86089e9710dc176862c9e9310c432a847e93170d8403c49898b4a098c05786a4926301542768336925b0a7c152829713650a3e4c4828f125a0a2c498428f93120a3c149898a9c6b00ac71a80449e8f048413b89629e8b11441c24989925e262414d89929b7f2c7c0808afc93c317e46df497993c6278426889789c4b38940214f439a7a0e127a0c36d01011a5e1b6802b0d2e02026ccc227045a36624fec5ff082d27e639783868f231a9c65783770f2127de25183e2923f12dc2a2491d805601f248dc91b13ee24741e3891e93ef0f2c1e489fc923727dc48d83d313f13cfe1b680829e7b00cc1b980849e7712fc50c4f3988a23cde1b4838a9e6b0db41c34f339a7a0e1a752c5871d493cc62d885af0a813cbe0158044940725ec4ff84d114053cb627d836b0dcd3cae3988ec09e53044c21e4f2786d23c943988f209e4b0f5c1b486ea9e471a3c6dc870f0e620c5c1c2839f088e105a20ec0330641105e20b834708393c8622e83849d2f008c74b4f1f8c2610b203bc1db00ed3c7618082189e37035472744078e82101a78cc0d1060a05da78bc3170e82100a78ac0cf004a0bec18083051cd6374c04a8e4e9e270d8c1834f1181a608cc0504e4f811a393a787c69300d53c3627e81c2863f00bc18f4f0b88ba0e946a04e9786c63a5a295c62d0c4e08f42b385c28a47148c1a4852a8bab0fb407a41938042356c0c982528ba7174c2ea835c9e13132c3a8407b865e00e403d4f0786c2105264dc6710cde164464d4beb89322faa782c2df1b593c0e2c583ff0be518562e5861485f318dc16982f89e03159c2b584310776092c3154eff8a7218b277ec36d070e3b2c0404efb8a0a149a77cc5d10c5535f61eb8d7c9def022c03b4ef587c20dfc1ae4ef386d60e1a652c61d19493bc65bb8d8f0ee5) (ReplayFast.packedGroup 6 0x3344389870b0e1e110c37387330a2e0f541c285e5088e0fcc6208361083116161bb802b00fe107c2c28bd30e621c342f98e0b188117ce0898d688b0b311c41e854986ee01fa2a1c11f132d14ce2a483510a8510a61b1807886970dbc73142bb8c5a1b8c17182c685432eec0908bee851b161426882610b6d09a617481f284071ecc10189cf100d080e4e3881904d20d6c1a58063051a080c29281cb1365080e4e38811051a10a44548261103209a43d9835b0696084c101885510460b3c15082f70e0a1c043bd87890a66211468682bb116222b429485830c2a16dc29684c90ac114ce3d982031046271c4dd428d938e10a44548261103209a43d9835b069617cc72085250a52084c10188551046191431d82cf031a22544588ca71a1a25dc3fa8845047a088c14685330902181c4de88108be710a44548261138e206413487b3114a084c101885510461904322863b059e063445688951162329c68685d10fea21143048223051a22042998f490786222a299c42911521ecc0a0816705ea1f2c4c48704885322941348a8f138e1ecc10889cc84d31ecc4e287b313a6272c422806504d20a142b3827f047a33f2134c7b3139227644e588450fc20a243188d0d11620aec45685cb0f660c0c42a82d313b6201c12d82f70e061cac78188810b461c043c4884b083e185441182150a66157c4518269115219b42c185f307e221b423d8161011a1fd419b8429064e222a4edc9cf0f6527663d989d3939a273e10888a4939b204440349cb938e20643d981b71046272610188a4938f1ecc4e2c20d114908c62c68230938713ac67649bf84ca26f62ce8cfc8cbf197c1368cbc937706dc40c42a185420a3445682bb108926e62ce860a936f1b8411849b580ca018c56c827715b926ce0e68bb693371734697499985d618b2425c6370c2f172c30b483d8242311a415c12f0262393a14ec83d10560a74425499786f2349c708469f86f21a7a4cac48f073e0c6a4c9c5cf0c2d26462cb8268861b0b8418649798d1632bc3498ccb196509a613485c492d309a42cb8cfc92cf0dcc26f49658ec2145221dc1cd0a0207ac21d49618c0e149a4adc70f0e452556187831114311ebe3d887af0041254e3258cbc929b1654257494b8c4204c4220474f8d421d3a4a4c2930e5d251e3988772928b1cbc3b9494380b213b402b494180d636e449ec7311de524ee65789f8926f0ddc7a949338afe36341898ef48efb1df407b492d8a6a1cfc0df469f8d3e0202495c03900b524a63978925995e3a8a47cc03316ed00c6018811b00fd1e2e08980c502e11e0672c838c8edf39a41d680a28d3f1a7c3a1c76d0a6d1d06309896e8e7f1b6c3b7473586da39641c346f986da00ac1c38eb100891bbe1ee811701d91ba634186c1995e341a324c30102ed1816095816c81d7076c038407d822e054c35f86bd0d5232bc041807d06760004075409b813604a407945db88963cda2d3c3471dd916061b5838885270dcc149456b8a0a0d7c77a85db06b914667998cda89bf00cc65787171cca0202200c4fd03a209dc1f2c6e90717332c786422f99a21c4c6658443093e073427e8cc71e1a145c11782750bca0b22152cdf300663aac390429787ba03fc07542938e2e32bc019878100fe0ebc794426f805637aa12ac35f06ae146420d4165805e0c820acc3170e8210020a3c4051c6e1d0a064c73f017f1c3c18a40558bfa148a026c3e108e2367201ec03b007900b6234838a800b1814300859d00aa013405f859b005a029406280cf000a0564064816508d2051c1f08ed506da235c1c28dbf0ddd056612a8b1e800b01342cd859d014a033c30280bf00ce0564002424b82021e420acc04d0b36167405280c9019e05640b280c50c0a180402a802d017e092c0a383e11daa10541a1844117ba3284080893d128a0a2c49b424b966a092c1f08ed500562f7402181011b75095623488d6817f180402a80bf04aa11a45cb42558c0201342cd859d014a033c05f8ae9018a235c5cb41478b3a166c2c8856b07760954137829b1392270c1e189c4817f01342cd859d014a056406480cf005a015430085910ad63c1c6d483e10776092c0a380bf1686048457e424b88d2114c6374147818a166c2c880bf0496051a137c9eb13ca0f0c4f3424b80560484021893318dd051e46b8bdc817f259c4b683c312d1002e00d800b014d02d60ea806c809b00b402a859d0c02166c2fc8605014a0314026841507c20f9c05f8bf318862f3c22d811904aa03ec5be80b502aa1b0c39a8f3700c102d65f98089163e02d403040bf8b3a159c13780bf028e092c4dd82091e0a263c14b89b484970a7c4e3820d131d051e2b3829b05260a940a389cf1b5a277c125823d00a6035a0a3c2091e0a265205fc59d0b22159c1f280bf028e26f414f89cb041a26420a3c2091e0a264414b89b6817f0a6c14982a5017e08247828996817f274c05f86e312ca27d40a3842718350f962ce85670c8a18e41f28293054a137c2c086e313a208344c9458193e608344cd44df97ce3c1410982e313b10f961f28be704260b8c4e643e5937e3be437182ed1366258406e8147178d09be12a846d08a6306a12ac59b0b2215ac4ad89530ad20f0c4aa404d8c0a17e42cc859b0c02167402a802d0b2202941b083470686159c026808e80a311bc465404d80a6)))) (q (q (ReplayFast.packedGroup 6 0x208a782c36908a234ea776c06b1aeb36e46ba42df85be0adc2eb4c5d97f211bc62e4ee184ee04040764edf874a101c705462588e60f8431242c58bca0b1276cc4fd1db13afe1b58ebe8d2b1a543984ec98a023b2479c4ed992b6334276ac7331e713b4e2ff86729da326f405249b7936e1bca67ac31919ea145a767c5f317b918b6171862c9b8b127c0e68dc49267334438787331e8917e62fa85f91265177e2ef8284939b09dc4e64ebd82323ac61ef842c9d5703f4569c27715a53a363b98e898e621c3418b87330d0e1cbc38b8367063e0f144454e1786ce3c2a6aac9bf1cca071c6aa43938726385a73dc4fb0a2939961b0841a9cc710cc23f44cd8e8a1d4c2664e5d8e62396e1cf8ebc9cab334c6154e398796223a71bc3ad014d38b67a18cd09c43187423886709c37127c6bc4e0f893e229a6f9c22d044e029a6f5c3df080136fe01280cb012a028a119c0d3046602926ddc7731b5b34f43b54da79e162e825aecd6916b93676668870f0e663d626cdccd106ce3cca061c0cb012a030a6c6ccd10e26332c27e81cd037d35fe69e8cd09af313ec6e24d6387ba10026a7c3a51825349e1ee8d269a87127c3da4d2781fe100a68dc4430a2d10ae08c83df085503d61f380f48e3b0f5c227871c9a0f3a741ae4ced820e054a673c3e71ccd32e62338cb785e6054a659c107021a3012656ccd500dd329e18082ca992f0d1c1ab852684ab0d7c29182550a51321e1b5802c9897346c0374c498896118c5a34c4786ce0da45934c4183ba30de30385229867112c2318c1e97eb126c6624beb8b620cb25f3c1dd12c12f961af8e5a97a704246564b8186be14841ab8412939f0d0c4e74b77839e2c62591c9c510892b561eb85011d192b4e1ef811901d92b3e113822905912b1e116822901ed2af622c846f190d24fe13f893e95430c5c1c6cd3d07192a2e1b48f0a8eeb3b6c0848db90e621dd47604a778e62176a531c36b1e1528d619c832a9443159c2b984aa940711fc20c49fd8b66030412949f98b623b4a4fac36b1a8527ae1af86071a95279e3098918921b0cc448649e5938a1dca4f1cd3d0bb5277e0e289dd9c1e1b521dac49b115102f605e83b48c0b02343024059811a016215dc7710575265e0f58996854b0dcc15249db86be3b3a4ecc1d917d51bbe07f86ee929711d44a549d786e637ca112c0251e2100ee01d8e38812708940494677844a19da425c2d31095264e04580ea883b0dcc20e42d985b2264a4e9c37d1e751d6e23b89fc80ef0d8403b44cd899a1d6a4dfc3611be10af615e89be8cbb197467240b98172347a138c59304e1273e1a88526939b14040e149cb86da27264e2838692c30d7c4b049c7811a0c0410e49c59a7a0c622a1c1eb0a8526ee22b838893670cbc2638a8f09e1232e23588ca843f087c7304977816e04f2458c3e7083122b6303812a91530c643b7cd3d1de50ed605c83b50edd229673483ac91471c2c7054605804a201c06780591bba181244cc025019e326244ac2251c8d0ac644c8540825304a455e42ad87c211cc20a418986da3c2a094c1890252072c53141898252351c5314129957a04a40c4802b146a0224155c02300e106261b68129044a009c03c807106c2022c5638a8b0cea1cbc7604129844a088c0e38129146a00ac0c48a6303be2b4c78686790da906260e3806b044a3b42094c89514c6071c78788a315a604a4563835f112a298c1558aa1038e088c11086cb19961bf40c481c3037a123c27c81e5055a126c56742ad844608842ad85210bca0ab415882f1020e384c54548a3838e088445186930d96127c0c448a3912a397453142ab912a298c0e3822303ba2b4c786821f99963c3a094c89514c6288410f82ab021a04240818aa1151629dc0468301019e009404b816d1e22033409487831c410aae44a8a63038e088c110806f0d2636e43658ccb0dfa1cc40c2819f11462b4c0ee8aa105620aac0e181bd0bda0bc419e81e515aa157410d808d157a3b0454548a39996071c1118f0c912b071c11182211d2e2b4c786849f0daa1b240c4488b805e010a13dc36702c904ae1f3841a819b09ec09580f080b3222c02c80cd00b5222e01b803501aa1e0c02f4807804a35e2024c049186d1e2613985c28093012440343f5804a3742024cdb9009239545c040739e6a1a34398404980922c8c011806107ea31041b080728c130dec1ae43f580922c8c1fa8e9718950fd63048bf506da3cac27e836d1a6e1c340e6849f1b060fd437543f386d23ccc668404980c201245c0878907e62fd2440c3851d521cc2436c3a51c5901260248c368b0b00ac6ed40499e6a1cc43868317073e34dc1d28c410b0a105c2f28cfb18960d7c20a83e717a63cd4398870d062e0e946208db900d20e7c2c28417063201ac39986870e5e1c941ea83e1188e0da4228886d02fe0122436c0d9073e03141e283d1014a10ac5478ce101ba275a2c2cf350e621c3418b83a518821cbc657878917ea11cc2c28c4690ab0e7c68e484586d23d5241ec02b1bc9208e1eb840490330c446bf481180563a246d74789902201843c48e4890230db403045bf8b2a16fa403c7311e691fd60f28e1a8fc3151429982ed0a1a1f2e21b862a8f670fb476a47898d0e1ccc7ab434b805e0d2a380c1a50df118561b08eea8c1330dc1f9c36d152a312c27e849f039a) (q (ReplayFast.packedGroup 6 0x27e401280531be62f9404c80a7137a08fc4d941b386be156c0d8832f007213dc0d98d1d073e2a441478b80857f0234182428f8ab6225432e858e835f08f40f940d181a2024c0e587351a3a3d9468e806b0d161a3c343870f0632123c797819f0e2e156c0d783331e923e520d7c06b0d1632bc2ad8d0f1e6614146f681e512f106ae6248b3908ae2d02068c0930396019c068808f19b22aec2ad806705ca06ac0308cff00d61a4c345868f199632bc3538687035e2bd458381f584ee045c55b878701d106be1af855b1a923cbc0d785210a0a031c6878c0c835f067c6a480610ab617940638f928357156c1b68d3b1a3a111c1cf8b810bf60db469d80e308d611a458940d1839633640e5809315760d7c2ad82e519260184035868b0d1e32bc3878317073e03440d581af057e0a3c0fa8205064a106c76880c51a9228b451782ee864b01ac34586a706be0d5c1ea8521081a3cac0b98af502263b82177c35f157601ac347870f062e0e7c156868b0e4a105420d844719c23b440628d5302ba35241778b3115ea18441bb81211d610a3e2ad82e506be169c291841519c23b444de8169051d03462ad89f901a213c427b8333097212ec1938325195a0e741ac83571c850e761af8e85083617dc1ce4cad945a343c55f4c938126156c4ed81cb06be34741cf82ad18430db469d8d1d1e0a0f3c2348d49168d2aee1af855b03ba181c64b885508352ade19e81c292af06c42ad81dd138d0c1601280cf0362015c00880a1044e05c41d483ab06be156c4fc8c411f4639bc18284110a41231e1b58f768baf043465685098bda35f2172c35f19ce35a41728c410502175c284852081a3156c4ed835f112a03446728ecd1f0d22562ad80a512d22a3c3adc1dd00a9163e29084ff86ae106a15fcc4106be081c2d38523082a26f40b380a483db37cc05180150132390c5f283571d09024e0e5809303da362463a81ed1b120db40c48f051dda34ec68e8c891926308422383cf079a0e7c788808d019e231c32f8dde857b123c6ea41ed83da0afc6c48eed00d61a2c65782bd18a601ec10f8c7a857f009468e81b11b120e94633806b06da3bb43458d3b182a1c5c1e0808d1e9e24ac62d41ed83da347215eccb11d9e30ba0f6c1b1073e05c46c48d47181505c6012808d1ba1024e0e58d8901262d2463a80e39a3a35241b68f788127072c6c4809301c62cd47768b0e81c73524035868f1b72347438787310632031c1e788d31e1d024e6c480931a8e2cd2049cd891a9201ac015868f1b723474343870f0e623cbc0b8889501260af4347870f0632123c0cf839f1b721cc43458717018a02941cf83d1079e0f144698f4f18a6038c4b4875b151d038e27884f7064e255a049cd1d00d61a3c38783190b1e35243438f2f04be1a2c657802b1b1215546a38c7b15760de40d0849519f201fc33a81ed015e0e4411c86a301261d1407184ff0dcd05c6035868f0e1e352468e8db90e62362455b8171057b382c1e788d318cd05c61cf80c5014a36e4398868b195e00ac6c48dbd057e0db44698f2300fe111c15e8170857f32bc03386751bfa01fc1bb8c6f03c60afc7884dbd8d1e1c3c18c8db90e621a1c3458d89091e3cbc0cf839f0e2e32bc01583cf078a234c7a78c530cea37f403f891d1f360de40f28301061636f463d4dfd8226036c7d44ab79a9201ac34786871e5e097c3458caf1a3a00ac6c485551a8e31ec55d8ab706f2068467c807f0cea07b4057839101b637f26d8cdb100d13eb610b82fb03e53eae2f684089f5335a45ee4fa7812e02827d2c3a518c90ca619783289ebf033c012805f1ebe015a7d1c0571bba08727d0c7150d1236ba3fac70b0e2a32bc34487f49f3f1c3c3998f349f3b37fc1b688d300fe031422381708a53181c1af85288feb3cbc3fa8cf88adf15bc1d64d139a262c227cdc02b123a01140f2819f04293e666578f978e5e00b278fc37907be048478f4c378ab630da7b7c60704a9368e012805b1b46017a3b0cf6f0ec2321a7cac3a518993e4e1578bbe9f230dcc1bf84de9f1707bc7c54f8f860608727c6c70f0e6635ca7c5c1f104a53e26083810916313e1e65e85c30b2a106a7c2cd851f07052c4694f8186da1462685cd0b00d13dfe13b8f0c9efb0c0c10a4f7b818e35227bcc3cf1a753dde2358d3a9eeb2b540868e449ee72b5445146d18da237ea7b8c5e505853dbe2f58e7a99eb127c67a4f6d9d123bca7b5c3770dcd3da62218e7a9e7b079479e403d807a0edc196451189f614426e4c5af0a650c16067802502ee0c141028dc91cd53d9e0d68e6a9ecb0e945974f479ad22f7a6dec37d09763574278854506ae14346de841a9e770db479a8ecb01053ca61eb8b1a9d373cec63442af82020aba37ec49f1e8d0abe03786930dfa3ca413b81e51d360aba7b1c36707053d863878733190d33662478cd88ce316b42d786709ebf00e41984f2b80d600ac345868f195e1a1c0218045018a067c7954f5d89f633da7adc08d065e00e44034f578e2e275a701c1e5033e380a69fcd3f070d3d5634d8f538e36275a7a8c5d718be19ba7a4c4f309621072495c32f12553d1e27e8cf49e770e9479bc10d18953cce1d28c688c3f07c430f85329e5705d410d811303ca24720b8c11302e13ca613b81011eba391275ac70d1d693c4623984169e1f127c6054823889e) (ReplayFast.packedGroup 6 0x3adc5a0404b94ba091412480d9026a045c1b68229009606ec0478a2311c2361406f8ea90d3106ee08b836d08d6234c3f7873101be3aa2025c2450492036409a81170faa23243eb808f0096249a03ec90f048a0924114822714f2074c06c81351196045c46d807d0376077430382c8837728fc13b87ee80fb045c1b68229149a119407f88c900fa248c13b8a3f03ba1fa43f5895c80fb0f7408b897300fa1bbc356869d068206e4041407d838e0f7407f8229044e06ec0db8e0500fa1cec1788f710809236e465811706da0914124824701b204d4114808f144623846c282770d4228fc0ee88db037606dc46e81f30a0a15444b08a4d07ba1cb2465c0fb11951fbe11487ed11c2258c3f7804a92bb012c4ae428f995e1a9c14741d394f22a1448740f1848a0924114822d01e2074c56342c38bfa0b0a542ca850452339c1b68245048e092411d89a303963dda542cee304520db439a8a2314722934032876511aa1cbc5208caf0066379403f8a510226175251ec4650eca235c0138731018a1c346fa8df2921f28f44878a8914f3077c0138428921f2d0401180890a1e15dc2b6857d19e603ac54283ad14f2183c1d285ef121d2fa61cf8df2947b1cd451e4be584de024a567c607159d2f4e1af8d6e970339543484ad3845608b41878e2891ab0c3c01c8ad291a30d9c1c2804f91aa1cba025c04b009e356a466c229044e233c466828b11a12d0611d8249044e08b401380d701412cee1f38ac695a700946ad4abd839e3dd2252c4a517c92aee6bf8844956f3ca458c4a91854639ea13ec09704fa03da51dc1cd1af11886339866f0b7a18841294a2f98d6113c63949f9816a335420449f783a2386a4e6c4a513ed06fe0e481be937b009c075499d9ed21c4a458c1c91161263e0ed822e90370c0c76944df86be137a1a5c81b069501d61b18074904707244e6476995aa1cec411442f9cb221121b8c3710c26114c1d8842e8e4f11ac07d8156861314d418487270ed124b6280892c90371c6c76a48139026060440d4971931e25c40c0899c830f07340c346af83a23dfa074c6af01d1085e0ed8216936707347ae476f8ede33424d2c70b0ed5268e51d8a3904a525e60e48b7492e7072451f48ed88de0e0a458ce9f1bf522561b58369175521565bd80fd16d91e1e4d18973099e2692368cad50e5d197e185847702ed168638682548b1f0e945e9457983ba15e2005c4ab0b42167c00545798aba3e3a279c6d10ed5137e30388b0881b119455e439d88ce318a04cc3a90132028a1c6cd13021203ec57b435986be1052193c59f075a15e425540ed81da0cfc0e1432585e611b40a941f580d61a2c3538caf0d26332c0fa4305873e05c215fc093055f072c73842ad833e135a14bc03309e90a3e08b8787052d099e1c6876a84ab0c6418b848f073e0952125c18111d906be0c9819704a5038e10a823f035d034e0e7806081a300ac38587150e1e32bc34487331f39024e0e5809301a2034c66c80e283db044c79e40e383da34740718fa51a3a3bb46a740e383da038c62082e500d61a4c3458ccb195e1a9c1258c0900c22f6c08381f4849734741cf836d1a76111c5c085fb06da01ac6dc87311dda00b461141ed83da038c68e8fa5019e00941b68bcb1a760624223808d18b211a4228821f007232346408c8b00ae0c2c30e8c9a83db038c42a8c4106be033c0b880a5035a33f44de8ecd1d09038e2a88d47043e31da069c1cb19b203440e580d300d61a3c38781ed06da038c69d845d167507b67058c648367099c05140d381a2072c04980d303662ccc7bd8c088367038c7768b0c81a701ac3458caf01a615446a38c771a1e2cca069cd1d073e034c1af82ad00d61a2c17289db184231b4030824b17b5034e0ee8f6e81a3034404981cb01a633640d9828f055e0c1415f8061196601bc345855b036207b438b841d096213c46578373196a079410d865f1d463a6c28284df06861482182c28f036606c42ad806b1a3a1a2c1cf8717057e3e5420e84b109e613c4029889485df25a405342bf979606247768bf8855f0a3c0d981b10ab607743ad852300d634743458caf0e2e0abc7ca8cb5083a079425882150cbe13c2157c06b1b721cc45e588d303123172147c07b1a3a351c10f8f32836706c42ad89f9036507b67ca8f37189906ce04681b1004a033c02b8029125601ac68e868b073e32bc6f98ddd1c26079465a808106da3e52069c1cb19b2024c06881b106be072c0d980d3057e156c1728c4100d61a2c65781ed0a0a14842f2828f06e600cc5e584df00c20dfc7c982af1bca2f62147c28f1dda01841578bd4851f2fa41578bbc83db01ac3458caf05de2f2c7518c0d19622f7a069c1cb012603440d982bf0ab60b94620835f036200940358d1d0d160e7c38b828f03f207b4069805309e613dc2588a91083a148428282ee83db3474035868b0e2e0e7c4fc8067060a07b419280331796107403084b119fe13c472389691db90c96035868b0d4e019c1928eed00c22f546278cff15a50c965fb8f0517f507b61af85051be60f841bf85451cf212dc00c81ec860b01ac34587171a3a0e7c34782ef0066107425884f112d2029c048867885df01ac3498ccb1cc231547768c00851f156c620835f0362148c54985251c820d6c1aa8507051e13cc27b85710cbe0852147c5fb0c02))) (q (ReplayFast.packedGroup 6 0x249a497cf2d1d7d249e3c8868b1269248e61a8730921f0a4c3f5c35712cd12e60e68e10873712e4246439987360e6407b41e186c607822c3c70d0ed504ee2c3813b1d491fa63f58a1b0fd227ca482cde51d9621123f5c6110fd51f561af87d491ff077461b48fd88ca30ca164c47305910c0e04b8e9885870c0c161475b8aba1d6a312c1310c49030e01a80c2872f03041cb48f5809629fa478c0d1157123ae0328e068eef19c43bb48e786ae3a7230ac461074a0f7478b40d981b201821c8c72f1e89036606c88ea85930f8478340d986da0e1c06c8bf301161cc43868e0b11e1036647a8b1f01b20b245e740d981b22fcc23588d301b22fcc3978caf11ea2c7c0158ec51bca044c6b2804281b3036447a8b1f153e2a741b6802b0c2a111c1c28ec511ae1cc43978733015e1c346578687062e020402282db0342068c3518679072219da30ac8f5163e00ac1b6808b1bb61c3418b839f0c2a239a47bc09707da044c07948f5857e2df4044818911e333cc61e48ef822625d2475c2bf16f9239e0c48c3c91cb00cc30e837f0157151c2a081e5096202aa3ebc36d0fad010e0308043031230e2021c06100862de44738f350e621c3418c848f11ca31141b685191886351c0e3835f1c81239e021809316f123960218b7903960184021894116f1010e03080430866310a021ce97008523866d68386894b128c25247f5897e1232021c7f511c2023c0a0806116f22c6c015836d15322a6c47287310e5e1ccc6dc8caf0d0e01a467c807f008a010c16d818d015e097c35286b9024e036c00148e38aba238a472cf3500c1238e2fd8c970fa923863fa88e101162fba470c0611dc62c6a46fc1eb1df9237647583868feb1fd446f8c4300c20db46c48b7906c2237246fc06106da0d7c46ecf0b187123367798e510e5d1fd658d88cd11ba071c030836d1276343c62285511c821fd43b1474b8d0e1c3c3a58f2e91bb23745bc8d4700c1237678988cc91b730c479748cf805601fc7c18dfe919b310c03084339f3e33421cbc433072d00260048e1891970b0405348c9819e05b202cc02500b1216e54780a08fdf14f417586288fd7286c3f587e98c761fa23f5c63313e11fa63208a1e87df123c294427d87de09f23ebc451070a363c4eb47d58bf639ca304c3ed00ca0c3c30447659956071239dca210a4107860f08df08db704b44ba447588ea372a307c30f0b4f0cc43d4456f9c1600ac7d0404d86be0132245c19509161312269c117185d0ec61bb83b109a63d3a266c26d0b2619942e144838b52120c26645658aca15ba283c57d0ada0eb2246c507091915261f082831a421bfa03bc08b00ed100e0158548858316542e142058db6070a0ecc75f19ba3c32039c07301a1057e0ec89d9067a351207cc0250c1d03ae264809281a3100c06880eb0936024a075c4031cbe03460258229044e03ac068830103ba0b02068c48f01f21f5c51c80d1091e08a451f897304ee331c47788cf0a3e0aa448040d1809608a40468a2306da00ac18c870b01a232bc33a8301041201fc070897301b624ba07cc04b152a03e402540eb8096091c122823b0492057c0ef80eb134603e607c8a5106d2169a07cc3ed01f103ae07581df03ba28fc114822704ee23d447f818111ce081447e829b1199169e59d8f0b149903e6114822d01f103ae0ef87d5038e012c04681f90412288c1b6802b01d6330c53240eb86da15dc122850501d60d7c7268a6b0b4e18ac52885330a8e115c258837d11a6290439787170839169e535804b0ada08ec1f084730b8600b442d8e89022a2902125c37f1b01057e0258247048a1d943eb87d50b4e148c549824b011a288c1b6802b02be08540f281f30102390434c835f0e1a1cea0afc04b0aee15b4122822706160c040b5815f14d625cc306897106be115c7208a510c521102125c2270496087418089728fab15442ad87d514c91f5e54a804a8497239412588f08ecb012c54a876514ca39041af80ea8ecb012c3b28a95144606c43eac3b514ad1d960cf86f88e77382c52644178c0e105a393c9291de51bbe282835f1de91af60818df88c1f089c1168cc8810f021c78944038096089c116840314660afc52e80231991100e20182bf14b90d06114822703b60d02201c04b01160db401584030e161c543878caf0d121ccc03f8043070a044c062844702dd100e18b839f1b310b0e114822703ba0b0a1eac1cb17950d0618082c081f304b407c433b9b22054a147c33b1e2d01f6114822711ee23f414a89048097243c03e804a83a7018c0e9404b86da012c393804b1aea03c46ec8a74809715ec2b6804b051e018c1a0860f0d7a02240118ad307aa00a40198d5b155a12b46a143d586da32bc03f81131bca0f5453a8d7f08050f56114822d01f20f541f686e709fa2b2a35ec04b051e0d040788a73147a289a307c72f0682012c07884038eca29ca1a0c0df051f012c1148a3919ce03ae0c48a4c80970db402580eb149a08ae147872f0ec903ae122824901b204d407541d380462b4a075c063022e0db42bb856d045608a4113822d06820224011879711c2237c010802900fe32bc397876501d6183c0e98a968683045c1b68027059228c423280ff07ba0a3c35e873b02a2100c0628be88593045c1b68d85195e1cbc6b941d3852a238a025c0df009506ee0ed89be81bf) (q (ReplayFast.packedGroup 6 0x1f1450c887c8efb0c0c3be4a5d8fb220fc14c88608197032c01d432980720ca2528c5810e5e28f66578a3783d63cfa516c06507ce2f4a4ffc4731bbd175609685d49347118c7d5494982161422414c94911a50eee1dd86090779209e18989a28c9734ac18642438ba21644325860a847f18cc2e58f02847b08f411f823b0486090478d47239052190441340bf817e1c8a4edc0af05a21a020d3c18f034d26ee13885228d671acc4cd49ad993e246a314c0dd0c51001e00a8007014113162718330833315040cc85468917122c262831300411b36167818d04b61b324d5c5050a9a1502233c4671f55269e1d483ab1b55261e27e81cd19ed25863038960930b11d427f496192c211d44ff498186d226ea4b1ca0d141e19044f4495f8faa15644e689da92570f8c6834901838e16823c5c78b00fd23ee2a88efa91e7090411e813c91bb181c4ff48d587c211c42a484128fd7076c03c478789fa073428945d38ba635aa35dc60712c214840e38cd88c530b5c69781270d761bd22e0c3d706ea3b5a202cd770dd63bbc202442983be10a22bec3611d8d15ee1bf870b0fd6130a02ec039065e01722bbc6530c5115b62e6827889871c2c38782930e66111c7b1447586ae3a14743425f88e2260210bc02b0e961a6c7a0415f88ea097c5778e9711ba097c577815f178a06c40448e97178e386c5e485551b1a087c0f282171775057e12f8aef02be2f1c74b847589862d420afcbbf04be2bbc1b6838702be1cc45a88d37011226f46798bbb1782108627e81d11b2d097e23a8bc7177e00ac12f8f411d5a1a6212fcbbf08ea2f1c5368a6f093e0db401583191c4a1c2c38a870f195e1a24399807f1e5e234c16d80af031a097c35286b9024e13f42108f6a8ac3123c4e444758ac2130c5a881df06c62efc4b18bc50ab6258c5e2802b08ea3d0434c86d30e1a384418c8de7179111d60f281eb179214146d98e3d177a123c18c870b084a11d44b3456189862d440e481e11775132e0ef89be89871cd45df44b38a0a15445f3447586fe2f0a1c5c37f0a9e3602160c26d0cca0b0205dc2e901750d062ca8788858b17643b8852685170c646918f40845b06c449540df861611d206bc4110759012e11480d1009628b406b8be5148d035e11488f1009615b411d857d0492089c11683631d8e037c01380d71c6d091e6918d82848b074410f422989fa371210fc49f09fa334467a8cc70e260a541c541fb8396087a0f1c1eb1b19074e0e58bf48097012c06888f11d2e291c0e580730af615b4123823b01d62acc25585c509363314101819f09962354262404b8a1e15ec2b68245049203e402588f51b12291c0e98373095a127c0e680f1026a29c40f1811700c2076c4af41f38bde03220e9ca4703a62a9a0f1ca711ac6037c55741b58dd6389a03ec1c71c2101ce039807d0a1e03440e581c9148e0784030407d80e607344784073836a01f403985770ada08a4113837903c6291c0e98e97154e23c40f981fb0416076c03081eb125a12cc559855f1586182c2f5828a83e706d403e81e3148e3a5c478807314a215ec2b68247048a28f424f81f303d626120f1c0731cc2332c34981e31bb223c20f1c1e300fa01cc0f5824514a2091c0f9856d0476156c2ae8ab30b822b0c2da898683c701f40398e6119ba1d7c36a870f0416078c478855b0ed62aca0f1c0670452089c2878cfb058a078a0dac07d00e606d45168e53148d0a2e4d689a7051626aa0dac07d00e606d42ad8e1b11e106d652884c30af615b4123823b0682170451e81b50ac2077c559849b0f0d15861a08a510ac10d06039855d15663d74478407d80e6386c068407394a201cc52e8a3680e7294455f807d00e6299203eca51157e012c04583411546034428785770ada08a4113870115a2157c56b860b0bd623cc47d890104160a2c03e4a5d94a22afc068804b00e629946e1834115922a8c2f786fc94af12cc438413b84b204ea528c5511b8e23c2315ccab1e8115d621c82ed018218ac2ba83be81cf039c7864a4d80563892267c4cf1229290668c831a89a313440104a3f87da399a51ece3f095927fe27f896091bb07345e3461786da237214bcb85052e2e8a213cbe1084e2d6c0848bc4884f2f8407f810316d909e616b827885bb109c16e86168fb71f6c3ee80208e9b1d344ff4a3988a23562519caf715c6040458c4a1586860d1c22044ff869213fa500ccff00c12156500885516b528065008bcd020e2f12500c10101f62fc24c1c5ad0b5e19a2489c41b0901133e26789128e9b1d3450044cb8996260c50a4a3187861eb2513c3c10f59288e0908ec4943f362406c4a1b9b1e3d3a509cdad1e7127c608f844f07ae0ec24a0c12112811d261b98f4f11ca0ebc1ab828286e30dc47a9874893b3024c5bd40ab80660dcc055469f83d61a7a212c36d0e161c3c65787170e6630bc7a78425070925164b3894480bf0cc402f49a3891200822ecc5d90c4d0a3e1d2828f1e1526061af83e10bf610624bfc46519523b02027c36d022e013c1c3497586923ba24b9c9d71af633424b8ccab03791d9e2808e948a2f1dac64444d1891205ea102c4fd040a145a064c3a50192102209cc0b7086e04e2265c4d112fe132c4c044d189a2133c5094205840a1d9a115c36d0455258e0d28bf492bb044c22388d092831144762492781f6) (ReplayFast.packedGroup 6 0x327c2758803151e060441740a9809221743ff884c8093006405486110c6e22d402487ff10f102a605488c30032051440f82f1117e063c45786af0306224c293830f07960f0c19887d3110e13b404f87eb030220ea0c7c01905e20514357814500320bc4293830f09890516054814510f2139453741458152051445d4149801a007452b4145815205142748878828b02a4684887909de203c41d40b189d216fa054c0190c8602a40a281490162227c54487ef0ace34c412b40b1829202a40a2823904e208d43ff853b10f6060c3f785670b9217743c48d311006219443787c310ce210c438825b031e162c05885ab071e088c166898c846b09c411a88a684e300642c98789031a012444187cf030624920a4c0a9028a00640a4827104720a4416780490ffe21ea167c355069a0c3c0c188131e961f2c2e482d1059e13640c6854485a30d3453787ff09ba1f82167c52d10ea200c432886f10ce210c29c858b071e088c2418870852313bc43d87cb0ace34c443a42718032190c148425784e2095a0a4c0a9028a0064321814905232a244e1829104af095c0c6889685230064544827189d221aa12bc8051a12062e0c08830829302a40c5814884730c442ca87e70759063627084aa8293051400c83130622012441287f703060b3c44785ab046a229c138859310161e24419825b031a1f3c423814904460a444ed8d00846b21d4277880b151e18320c5c0a9028a1ffc3ee4145803219043f24139827214e429e87e303221c8a09cc18b0032149c189830f098e1f8c0c8818f0e4607f43f540a980321904178800d003a0a8c1a08527103e22d454280a901421f4473480a3046a053442482cd02721fec17684371dfe08e209cc31101ba1acc1f883ac815300641a0881f116a2a14151864102721fec0a280a905a2027c41c825704621b7c38182f481530514151800d003a02a4442823507fe212416680dd0d650d06006801d072e0d042b6ca8f01510e5e006801d10b508e63f186810b52006440f88b5150a0bc4293839f05461904189831107e20eac419884904460b342b6809f0fa209740a686b301ba1fec45983970a7a224439180b1032208e435b8111036e34722b6c2a3001a007441c80a104ae08c436e8d150ada1fec09cc2ed02ba04e2340c5a9003222d440f82f10a4e190418883ad19d2168c78087ef10722244391822104ae08c416781910dba1a0405987fb0f970bb43e54a97878a219a544c8bb0c86226a11ac3130622328411a8832950b0d4c00e80f7102603ca45ac8b50c8218ec461416782ce1e92539c5af0ba201cc40c480d8b360c441d6480990de1ffe18784e906611ff645388370302202c277887483070c44187880c82fb1ff40be87ff030620223fec17d0ff91f9e00c8353068a003400e87e7083619043f28a578682216a492c3c5111d237e45c88bd0c6622ea467c019001a007405080a902d20d0426a48a19b8213c241ac3410151204e21b86e28ae31f3c1e888828a770c4c187853b0ae105f6409817d02fe20d244fc8a1118618f444f48a18c8618dc450481f903e22fc322889e9183003400e80a681af166c06b48b5918218dc45f48b38032207c32086371e962302445c01910c2217c319863f10c63d2c429485980ae0cca414c3c3109d207e32086431139203e4578181101d203621883b8900316bc2e888188e471c8c40f47eb8fd6203a255c3130b2612aa3f1c7e311691fae400864110191f8e459864110b11abe42688770c8221e2306c181106d149e45d88b90c82217226ac89b117618fc45c4049917a18dc45d4019861e012400c82bf171d130e36986ae898309dc0764049857e0122240c877043f0f1c43340798f860f4c43b404f86220c3c3dd83d3078e1e4c50c87ac809300640248b6109aa2dcc0278b9a8093006426a8b7300922e6c23580788297007c0068013003a1eba03cc019173617cc4684049803213545b98ba508c20d4c1a682a5175a2e6c24088288033052c00c8c7d068a003403c81c703b6087c024401994e60c3c0a58c570626022400c855b0aa231e419a84c114ae31fa00cc14b061e077c0f08ac3158a315c1aa8345062600641a685250a4e123c2cc8db70c1a1744055831918fe2494385414b8fc63a5c0ef87eb061e0db40a58b2d11be1c2c38a870f195e1a2439988ce82971f8c74b81df0fd6237c019890506a60d3438587150e1e130c65786890e662d1c6178f630296222a46fc7e31d2e077c0068075061e0d541a28319091e14942ad8211066a205c0bf88028fd70c3c26a8355068a300c589802b0fd60c642478e410a4a30a42ad8ef118451fae26a830f18060d4c1a684250986307a3f1c345001a1fac02481c9061e29cc04487e30666205a3f1ca73041a1f8c46f81c714e60834104885d00920c3c0a78145043e234463048df89aa309c26a830f1b36300a2d3c3cb10a1135615f84d5061e022c5cd8b8f0066237c15f84d501160234576830f17362e3c1378bb3177215541a68355128913561a28307057e13545d985a70ed529fe1b688e08b4f29fc2d344d5801a004c26a8a7094ff0c3c5c78353069a10942618bac89ab06c426a4a7589c61ea22d3c30f14ea13242d34a7594e6024c5cd4a73868a0c1a538c30f06661ea2537c30f066129b643389550f8529ae43f888514cb0c4418783d3078e))))) (q (q (q (ReplayFast.packedGroup 6 0x21e4054818f0cae21d20c7c879015205f443582010902198c43a417d90ea05f44018211009d05f60be887704c2007c0068013003a063c12088790152199c32a884d10f61f6c16985cb015218c42c1831305460bdc38287030ef61cac2db823f0be21324432850f0eb909062cc8256831f05f443b886f031e090406b88788483098400f800d0026007405486310cce1954146884d10f61dfc169867f05ee082e15187da831f05f443b886507860f44536417d86220c3c330818f015221e432e8cbd0f8609041de8a96809f1ee40be804f04b21ea2027c20b009d09663dc830f0662003400983331286255412c40ad844e16742bf405b840220340c6404f8f7202b400c805b0cb6013a12cc7bb14621eaa12bc3130a3a12b2056c0ad04b21e9412b87b084b3016c2c887b1015a1e9402d863d0f7229cc3df42578c8a1eea107c5911001082e02d80d78622035a0c5c59b100102b63dc805b062602b42cc851d14ea129a056c0ad0f6a05fc105879a82fb1ffc3d440ad8f32083c3dc405b815a05f4006801314e2015c02d87b912aa0964330825709d226441358a27100a062c44b426b82fa00340098a7100ae016c3dc825909d225343d542598f7609640be8a71003e007400680130f5e015c4aa83c70f5909660be800d002629c402b8955015a016c3dc830f0cce0cc426482590f4a02b43de82610f721eb43ca82a30c62160c2db87790e5619543df823f07961eac3c9813b013e1e7a131c3110b460eb212cc17d0f31095e2c9800d0026016c02b84e5095d08e640e82a7106d08c62d685af0cd504fe09f888e844722ac3e683cb111905f60be87b882d729ac0b583d1079e22720b5c7c902d61f420c6c2230f8e06343e24223844606341e4887e844722241e7887c844308040cec221033a22241e9889084431f243e883c70f8d08061a98311069a0c3c1dc83bd018211020fbc311061e03041df419d87960f2444e418d878a0f043e4417d82fa183a027c01f001a004c00e804e82fb13b43d4404f809e1eba024c049015221820a2c0a9028a230a07cc0f91e2900f6124803c82d70f3453240cb812a032a06fc55701bd05a631a82dc82cf009c64c40a98bca02a20b1c6710c41056e1b988e4807b090401e414b8692239a0a4c35f11c5050e07f8614827311c42a4400b8912002a087c10b197102c607c8604815b1ef4054c0a9003202c405684d50426007c0068013003a1eec31f87ae815b04e405480ad028609ac100810f061e24c4009801f0662136c0ce833300a611fc1888a1900e605143df85af05c610dc06182528287043c09c80a9041e0034009830f0426216209cc10f061e0ccc09c87cf021e014c3dc41398272051445e81831c7104fe1e587ce827302c445c410f90ea043c05440b1815202c43ff810f84261ea2058c0a904da05141aa834d10ea29bc27784dd09ca2a3c2e18567117a0b8c2bb854503ee05f2054c0a900320124056885f0c7e214c058847e81bb04840af40b18092006442f863f10a602c44168259044205144318431086e21443f8810f107e173414a80dc821f02cc024885f0b4a0064293814510c60c4c18885dd10660b9c3f7852d0a721c8c3f182db03221b943aa8f090786215c2cf884e81bb01240a288630032217c31f8853086e01243f8885f016220b412c858d031a1f62058c1450092218c00c831306222a3c42f863f10a61f640588833021e214409c84370fe203740a187c1013e20a209cc049028a218c0568a8f10be006431f8853150a04e409b87f082730c4418981450092218c0588833015a2a3c42f80190c7e214c3ec8353068a044c06e81430f82027c20d847c821f0c4418981450092218c0588833151e217c00c863f10a61f6418784310aea15a43f880dd02861f02058c049015a2a3c42f80190c7e214c1a983450b46244a056c049015a043c09c885310ba02c4139884d09d234e2058c85d0f8202c41e7884e816302c44264139821e01240568149028a218c0c1885102ce213c1e287c0821f02b40878149003a00340b480a2821f0c0408780ad12d2233a087c301015a09b4006801d12d2232c056830112d2084c0ad80ad001a007441a816e815b0064056810f047218fc0a281630295043e109816b09a902b600c82390c7e16940a280490626149c431885302721f041318231107e088c087888b05da10dc3e5852d0a7a14e42aa8551150a04fc2b387230fc6129c05682d50322215c37287551e11043e0248239003218fc42981390f82043c118c1450092218c37184310b4d04e600c82390c7e0124429814510c605040ae8a8519460372087c14101bb01243f8883f0b9a1f6452e827901ba1bcc37a86e10d6e043c1ff884f02721f0404f882d04b208c209cc2d70446051402488630032149c09c898882c7006431f825702820d4c00e816302d605a407987970f7e1e4c14382710f450a1e05782e30f72088c2e6829905ae09e431486f3083e26243168eff0a7a1edc0c8879c84af1f7c0b587948473012442f80190472095c26a427185c60a1a12bc16b0f7506364db8278828b05140248019031a18cc42f861111be0064319823984261eea11ac3d10fa506360a2804910c2006430888df04261ef20a2ca8f003205140c680a9099a1ff20c6c8bb0c6a226a0a2c18d101202a42e38144831f052443241458152) (ReplayFast.packedGroup 6 0x56e2828223120a1cbc5ce8f6302b611bc5d24227896e1232111c033120a259c1bf8b9c844311ac4948f6283030dfc79883e90275039e0c089c0814f039c053873516c9087e2a88213811e242a006c00d09a10846006892a841f00342e940bb801a02ea0d7c00d035d082e0068e7c8403003437741f7801a12920f3c00d0ad506760068ef4832700340c9419b801a23aa0cac00d198104ee006835c8043003401041278206057a073c13b01ce1a344a340e78276029c287836701ce1dbc5b88555024d04ee15f813a831b23f460c413b8276029c5b7818d03ba0d7c30388fb16e200cc1b38ef116da158447f418d814e06320c7c1cf1e09062e0e48e1082c315442828f9082770f540c580a716de00cc5b1813b01722dc42a881610a0a0d9c0ad837f16e6259c7cb413b80660d7c0e480a916e2154409d8e40831b385c5b4418b814e062c0e48e1717962da20c5c18917d902b613a8a3e814f029c679818b014e26f405380ad0312008c03a8a8715062fb40c68c14815b029c0568b05033606547898b0e814f02240568b05014e132c0c740a7815a022458280a7033707840c7cd9b161d029e04480ad16122c0c0c78b0f06da029a0cacb03145228ac0c6418f811202b45828195031e2c420cac36303be1544720848f063215ec2128b0a831f02240568b051d4607ac28086990da606fa0c6c72709fa074401983670ee63bf4398872f03ce34dc75487170a26145466b841d1e9e124424e87510bce0e4a0adc50502b5062e1b68f0b17f1056e2a7815a830738cc706417d8bc20a120b5c3a508ba3c5a0b4c5591c9905863eb8b6a824f049c668414f805e0f8437f8471029e0a0a022c72f008a1c5c2d4827a829f044c1d7807f1a2e0c7a0a2c5b11b9104fe0ed898a8277123c18c81278af610945b540f3882a25d46f1891f07c502ce0e480a8808b00bc1b387310e5e1ccc65787170d0e32d4617827b063e01140c882db0166068c35286ed0d721d5c25a84850dd63c941ee812681cf2dbc28c8b6c81af0f8477340ad9d1a02b205cc1c7015102b6056870117f902b605680eb16c902b60568bff14fa29ec05740b783b63df2057c02b06da1be430b83871dfa06840d187310e5e34dc3698caf00fe02bc16d86a3039a13f478685150a2617342c484930e8a000c1ca8ea8815b02b42aa83630a0a077c292848f139502b64668c00815307ac3158e10814f0e1c3988d37084101ce4df83e70091016e27e8cd10e261c2c66586e701ce19d2029c63108fd012604b80271cce03cc181813d11e602dc73482370141007e00683e7012e37a41818d6919e60d8401388eb083210d40b08eba803b0d7c4568e76803300340ca819b0041004e00682eb035d00360a780730032003402480130cde014c00f801d0b720d141aa805b0a4208c4188830f11e2206430d83b9031a00640398049003e00742dc831100260d141a984190759004e029801f003201cc024801d0b720d141aa805b001a1484188834d061e111c32880a7073e0eb42388477002613742a087091a820c3c05c40a7829e00343e7800d11060f1400c80730092111c029834506aa016c006852106220c3c1d280a7077211c462d8c6714363d8a053c00d111d014e006805b1c1d013e1b38f631b1e0c8200ec00d003201cc02480a90cd5003600f800d09d2004a006c30f00260cc4053801900e601240278013001a00747488052814f004c056800d062200744528013061e02b400c80730092016c18880a70cda11dc23883b90446006403980490ab20e7c2a9830f0e120c3c69f849f0173302c63782a518a5029e00c807300920d4c1a286550831016e00f805b09c6004a02dc01f014e016c054c01900e601240098673117202b40c1813e814f007c00c80730092016c33540798da2176a039c01900f2004c039800d003a02e41a983450832098a03cc07300320c4418782c1002602b4053826300f222fc3e983cb1126060c1dc8471028901e603982c100f222e4039801306220c3c0538263015211c41dc8079015a04fa053c079106e006403982c10026013c03c80a701ae082411c40d7917202a4318830f0662132409d40a7917601e6109804e80e7035c0398019029e01e405380a8829f02b400940d780e6003400e86530ad901e603c88be814f19640b5407380e600640a28665002602b43338571117101e611a888680e7004c027807902d60064006801d014e16b41aa8353044e165c40c85e3056a003400e82ee80b713940094053861e157c19a40198026003400e8053015a016c2d680a1003217d4547405b81ae004c05680730441014e009804f061e014c06b807300b5035e009800d003a02b406b80a2817302b4050407380260c3c039818b049208ec68f80ad12a6141c208819c815b013c03cc30f00a501ce009804f061e01cc029c053066501ce2d785d10032230200fca6f0025006618983110159004e43a8073031e05f400980190c9e083c024401982fa00644354013909a21ac43d8013003321dc03c886b061e0f3443280b9043d004e31e8019003e0034009801d0cb621e4105863d0032196c43c81690f1e19fc3c6872b0b96007c0068013003a0fec43281f705f2053c3ed41f784b6097440187c309d625320b4c84b02d2107c21187f303ee219a0c7c18f009e07fc1048821102e0b7c0db8842831f)) (q (ReplayFast.packedGroup 6 0x2884140406f808a060c5ab806f019b03ac055406f808a01840c18b5703aa1544282821f19fe057c037868b195e033210fc04500c2060c5ab81d50aa2141410f828305b5060e11c80ab03060b4c0228b91057b05844514183808a01840758b9317220dbc0908277020a00cc0c142398a0a0d7c15e819d06fe1544798804500c20b4c13b81c905ae33fc5b381170472134a16bc31d03221894199827f10810b4e02280610202034c03781610d150a0e1b98282857b0114030821f19fe0af402280d305a50af65c98b67057a3aaa169c04505a632c4603421f808a154416b821f16ae2f640698f5705b71a2c035421f808a087c0228061063a040446c8951011a0cda16bc04505ae03ac5ab42d78992024c022821f843e2e4a169c7911c890aae20286be81bb047c06e421f8066087a109c0971cd5060608d8180815701140558c65042609bc597421f9eaa367a109c0ab008a3a5c093cb91055e3192066cf9105a502ae18e8213024e0cd4049821f008a0b442a8804512a202ac081826f15e902ae2a8895103ba141404b87b3019a0b54385831706320ff41ff848f13f6281454982ab01550b566578967185e0d3c747421f80ce087a093c2130126084c093804505a202342a882a303ca32d42c38698824f011409382d180c2043474141278aa214140ee89a5195e259c617834f06fe2a4c089848f1bee37e41698126842701141098a791729084e1688213152a01141378ae084270c7416883350aa229e410942d3806601146f284d317b10b462a880330a0a011474b876b0e1632bc4b38c2f069e0dfc0898b931bee367c5ab42cf8066011465789671bca0dfc5c942cd93ae2e4a036ce8100d90b060cf81d2857b1ab434e84d28043019404b80208557193477c405f811a033c02f42a586be22b2149c1f103de04d417e8f5119cd0a46089811716b909ae282854f0a81095e312830b0ce2035c37f8e21025e16f47c589fd097a097211fc35f0a9e08fa111c3a70746120a00cc019091508861ed8222808b36ec0224191811a0a920a7c1010085015623b84de809f153c02a404583220d9c18e83d5009e050412b822114aa09ac0a78b9f1e421ecc5ad83dd124601120a7c26b0442095c18e83d5009e06441b383e108e60a445d8837f0526053c397802d17650a461f081911d121dbc6438baf0faa2eca135c22104ae0f540c8834b174d08861ea831d009e095c13582910ab601041b3831d066608843b9429183220d9c1488d9b1b4d0a467b6819106ce11cc6cd8bb50aaa053c1488f97176d0a461bf890e84d70f540c883670fae0a340c883d5063a013c12b87d704d6366c5d48bab0aaa012c1b38e891ec600b4223826d175909ae0c8876f175209ac70b8b9c84d7279424788ff04d6010a057c0af1741095e18e83d5009e064412b87d7174e06441b38ae7011a0a440c88d9b175e0d7c4f589d904d62ec42a8850506fe080410580ab1a1a1e8413b8b5a84af0c741ea804f055606441b382bd1b362ba42ad82571e162b8a12bc191063a27ac12b8aeb0a0a0dfc10080ab136a3434199884084af00cc0c889e5091e095a15ec1910fae2b92155c31d07aa0aac02742b59f322e92155c1b106ce0c1469f42a7844a374a152c0f913fd0a8e0ee8f1c852b07bc2de89fc85233c2c5cf428d9e162e72143cf0b1745013609c804c85070dfc0198caf0e2e020461781e5022615141918dcc84f314141c54271848a2f4203bc077152a03620c8c19104e209e213dc6a90da603b213cc067063a32fc02741919b36064211cc2490d31064618e8271014e08e4679808914f2064411c42718afa08e2076c11704ee03f4076426d8bf6260c4af4263834a236a11ccdbb047202244de826d1c2e098c6448245187509b6033831d04720d8c71782708473366c1368067063a08e40278a79197e2cf2136c23900ce0c74136423994f2098c18e833504f2385c53c8263063a3224045823884f3022c254849b121109ce24b8e1484e336ec027426d809e029c1b38dad1d81098e033831d0992013c1318ec706860d242aa894482370dfc08d426380ce0c74264804f04c609b41388e2f06c60624647427184da098c7468a79169509b61318067063a13240278a95011626f406c826b806602ca131c067063a1324027808b137a1c9c7468261019e06c41fa856501f205dc4ae816c84c30914590425d8aae3292128c2ed1d71046e1f5850d0275013e053804f02350936128824d026a35820adc1cd1e19013e296804e8237046c0ad80a708d635cc468872f0226045c6578ea304b335a45af425791fe02cc56e42498d521b4c076424186fe0f846af836100c6067428689a712e908fe2828e4a8237046c6ce80a68237056c08d80a71b4a3adc0c8c033120a2d0c23583e111a2044c08b8df715f9046e265815a809f00cc23588d11ec6013c08b811b0e621cbc11f870d195e0c5c65a83a103221d443a986770ce908fe4e28f58846b146c4c2415b82b608d211dc089047508d60c482348477076c1554235814e366c019890519063d643978caf09a608d46174239893e12a419a8908846f02cc06c419b812e0c0c0cd423591ee2f8a111c5030dd5056e70b815a84431ccc343802f1cae08d20adc0a704463a5c5cf855b0066056c1108ba2846b1cc4397870d0e2e0c6415e83208447029c53c8da515c5) (q (ReplayFast.packedGroup 6 0x2d5c24d811704062884259820100c20a1413b81c9102a1fb428f8d2d1d660a7469980d70c95032601d8013145a02ec02c807b01aa12cc06440d5972a2f6c4938c6c8193005401d8059002602ec516807b0aa2126c03080c901a6060a064cb5717263aac73f86aa81773a5c00a80590076004c51680bb017b12cc50040bb802a01645b3803b00f63a0c60440139d2e004c02c803b00f602f40648b9118ca02ec5eb40c9817a004c02c803b00f600540648b9517b6109c5c08eda8193004c06a80bd002601640a18b56817b016401d807b024e004c02c803b00f602f46758b94817b004c05e80c907da019402c803b06fa00e42828109021629240308df7004a025c0c981a88193126c6fc849b017a0fb401d8065002601641be80390a0a292423080c9004a025c0d481ad00c237dc0c9c22506063a4c099832d032610e42a541ad807601641be85ed17361874749826a817b004c02c803b06fa00e405e81091726047c1eb844f035226941bb8505195e1c94041842d03ca1844749854a817b126c6fc801300b23a9c5c940139d2e005401d807b00b2302424d8c0516ce004c35e815e802700ec02c801500f630245b38c050a0a154416888f515020df401c8065004a025c0d482251d260cb42a08545017a004a02cce9700b102ee07d8e8280b301641b6803b017600542828a7f035a35144e481c707dd06b603d8a2d10aa3d3202cc03b017628b403d8015032a01645ad81171ae61cc439c870d0d8a1d8c11f8bb3096621541928b7a832b0db44708b6c817700ec03d8195031202ec02c8b9e83530094010419586da00ec03d8015030306244708c12815715e4273866a810f3a4c010404f93c61daa01dc015010e00ec74b804e812b23cc186404f80062e0c5fb854d0a0a072c03586930d16332c353804f189e02541af819517aa03b435d8060812b000c5fb8b8303962aa45528c4d012a0a2408481cb00d61a446698693199611841d28da11482349c204833f07b60f6425084950db2070c2b181e90dee266a04ac00317062fdc626804f189e0184084806b0d22334c00183a51b42119c19f8c57012a1b62027c00300d61a4466986c30d1e1c3c08f858f189a12cc03081070122315c3b1823e80773a5c0018015010e1534282803b17ce013c0e5802e809f0db40538189015500ee00a8003009e029c282836d007606041af81a9035a03f40838b55032a0f9c04b8de9140506b61af836d03de082c7bb8b8f16aa35cc08b81ac83df0db47bb8b87171e047c6b981ad9b220c920d4c35f047e17ec24788d506da3ddc5918b868303000c02780a700060db401d80ab019b042c232828e81573ddc5c24087802a000c74b80ab010e12cc0668b8317aa314462681031d05033605380bb16aa08ac5c2408781563a5c00a8003009e021c5c1806117aa2fdc50081f4810f000c74b804f002a029c776808681573a5c00a8003015612cc0668b8318a22fdc62680d58396042403640cd8006029c04380bb83963bb2055ce97002a000c02780ab170601846288bf7020e01b2055c015014e000c04b836d010e086469d835f07ce111c3be4087971201662358266809f072c4bc403b9eee2dd200ac087002900a66328c790bae31b200ac02909660052014c029002a013c1be85050aa202340ee82a3138e012c79881ad03de1e0c06a803b0155013e03d837d0a0a153c79882c30a9e02340ee89c7009e06b43c14015802a00a403d803900c2023402c8093011a060204ac1e504f101665ca81c900b1006e24d89c51301005606684b30052143c068837d0a0a1544798808d007200940678db5047a06a473580150036025405d4181858236d2066c735005201ec53f8189173d00ee1be85051e6200f409783b7097e14fc01d8445002a0d1c64b8603030102ae04684790c9101660668bf4809f077402783271b7d00be0c48b848053000c01784c9043e1324049808d0aa20db40d88a43019e05c46da80f902da0e7c0148e13022602ac18b402f8aa214140178be700060afc5c48b7509360724662819f00bd00be0468551000600bc02c85b10b5a290c55584cf03a500be00184c9005e087e0498b82805f13240498957170a2dd40178b5503db04140b2402f92ae023401740598096000c19880591706314462681cb00da040c0588bd480b302342a881ed03ba06b402c41ed83da08660e5806b0d1e1c3c3b5818918b107b60468b8916ea126c0e48cc5033e375c6d141838cf6060c50041ad83e20bec10c416587ba05aa05dc0cf004a154407c816d017609447274161819e00947d3821304ca06b40b681ed043503360cf8db4815707946f7406f88e621a2017c0970a9a06c401280cf1132375c7348ce9075a0a041cc400394f201bc022802f16ce14142a8800317ce087c5c8402f8a0a15440018be7008a01bc5c882bd008a01bc282855100062f9c5c8802f16ae0b54451402f80de01145c985050aa2000c5f380ab06e6255c570802f172229142968d9f02421a6434d8e350e1a1c6c18c831702ca0884111406f8a0a15440018be70199000e001806f008a05845c8421f874a0b3c70f4161808a0e9418b870b0e2e0584166406f819a000e03780650a0a0d7c0ce821f008a000c5c9409188b632da001c03313ae1c6439080030d4202444778c2e843f01bc2a880eb03070f9c1728ce70606) (ReplayFast.packedGroup 6 0x1cbc65787311aee2e8c0878f27023e3cfc0ee81b9133d00560948b71182e2a3474b80151621043e5d1894916fd01be0b081531d2e2e8c5bf811f021601bc087416186d2115c0b0415386d2115c5908aeb167e0bcc085836303be0f5c08f82ab02a506361b48161870a1cbc657883c81d7078457540e183ba0e24398870d1882265446e40c988fe137a058c0c9020e342a042c1dd030501be39e850880db00a450882f10ee214ac4b1402f80062b040c14029942218b44f4400b952a18c4001802906be002c0178b9917262924309806f00da02ec5ca80e10936285c66f8a1c80df002c0178b9300062e64014806f00c22b84015845306ee14040f581c91c6202140898d6916ad00be0058003005201bc05880eb14a62eac021802f00da2b92075c00301d6115c03789810e621cbc369870d0e4a0c6478f848f05ca062c5a940eb88ae29a4075806d15d503ae76280b38226048412c40b181622eac0d58ba68163115c00d8bb113021cc4397870d0e4a1d8c78f82e516b501b604681b1019e03e46da8e1302da065c134402f805602ca005c0eb000600a4037818d00c20754017808d001631b43b5806d0e1604046578bd902c200940678213189e00e411e402f831a002c0178b30801700a40c6800300de01840d181d500062b0463b826f166e01b40808bdf019e0b9400580b1066200e40d4418d81d6000c07181fb031906ae7b0876a831b29fc64a40e38036024a070c5d90c4e1dc439d406f8c62181c5f381dd0602329c2ec8a8f0fd100a601480e1031a000c5c98b990c2601ba070c18d005218c40708c6301c6255c030845f0bda04341d289f881c706340708c6318da038c16840e181c2068e3098375034314040f58e610e7e14da037c08d00de2462070c18d000631a407080e300c106360148003031a2254037828d011a279c0c7c18917450636014800301c601bc0c681fb031232120c6c08d13ce2a2c0c78c3e80df0234318862d0c4e1dc44cc8e130ace01bc694821a81c700a4318895701c502161bc81211e3e1d3c04240a986f214040f581c91c4500a6054800300522b845c88b9917260f5c1bc802b0a0207ac0da402981d600a2054c0290992000c0c680930152064e0c48ae28153321c0548732831b04a40c640a980561d2c054418d81262bac5338ba3002a2eaa014c6310006038c0148631000606840c6402980c200a41378b2f16622cdc55e8ae0805300a40ea8b94831b1e0444a83890e621c343b581a315cd038e0c980e30602000c3b8818c8347024c5d38b9f14b2295400a40e3860207740c9800301c506860d5845708c609bc64041938006077418085231442189c66f87e8809b01340c986450c7a28720c9c04d13e618e44f740e39a0a038c45b418d88be11e40264183959e258201ec37b0079049e2ab861e824b0734102412386f21d9a077c45d051d03860e785d681ab029c5fb403b80760354070839d180d00ee01d8a2f181d038622d844d1809035623788fd08ae3042069c9910cd502f65088a0f0c6e27a2037c917122a1904481406b8b662faa014c0291729016617682e90a8d01365088a0d0c7627a201dc40d031900be1378c6c800729e4001401580760052009c90100d5000e0178013009a000c0758b82802700bc282837d009a153425d89ab056201bc5238013145a034c5ab800f002e34341968707096601640308b9304ee02f2009c06f005e2e440098ae1005601346d981e51c161c4c3858ccb195e19d42b78b6700562474040833d06ee07145c9827501c217545ab406f81d601360178013009a2b841378b94809b2f94009802f055e2cca017c013000601340178adf01d601ba064c11f020e0242017c04d005e143c06880130e6a01bc1be8505097615342a082b101a6003c1968707002e34345168ad9096601644da8ae5017b04843f640b581de0004042406f809a004c39a836d11c22b9a026c02f00261cd405a80bd000601345c3802b0a9a143c0688905014e01bc5aa81211d8a111c22b826d171d01be5c383e708a23a3c762404d800608040268b8f06661e9c234806f011d02f639a80b5000609bc5c440b58e6a00bc05e84bb06fa143c06889ab0a9a141415880d3001e005c6d981e5145a12cc02c80c906d200ac05a40c980862d64015821704ee25c47a040bd817a1cd40178a2d04de25045ad40bd8e6a00bc009855104de143c0688ba7019202f4015848f03ca0a2a069c5050a9a3cc41af813b03ce273411f40bd8192080400783e106fa1414798835f1d72151431184bf017a18042cf8339082610c469a40c98402005c007837d0a0a3cc41af85210c0217dc3fa80bd8afe0ecc19c8d3480b30df428285511e6236cc25d81f1135600f41968623193a3e2c1d98d1109e2089c2dd402f857e00bc009818915c60db40158059173a09bc5cf8db303ca02d67a08caf07210166015836d06fa01645cf8db3097607944d58f410c3a0ad202cc02b06da33343418687195e1ccc04081e504f2359c5d2402f8026000c0178189164a1c04049403b8242112c76240158056112c2ed8ec50e621ccc09181250e1a1a1c18b8f2f0746068c0d08ea080273a5c01d8013145a016400a80bd016902ee5ca85b5173502d605d803b002628b402c807b002a032406a84b300c2034c05a868b0d4e1a4c665806d01da2f6a06ac201172a)))) (q (q (ReplayFast.packedGroup 6 0x24145b7402f805a02bc0178003119a02ca017c0af005a02041b6802f0a3206dc2f9818e810300b41b680af02d2072c057804b016603cc25d855506fa02040c781e5022635740a28ded0a660d6c1ab850d0c221b8c07a89a70352106c22385e511a6235c39887370e5e1c343948caf062e054c1e886468353269c20a40f38aaa11dc185867113c20df404081e51aba37b430c835b06ae269c07940b3975602cc0c741698ede00be5d4818d1d8a044c0908b5c805b0afc0168433119a06a40018ee316dd00b6219802d119a00bc001826f176100be1378bae805b011421980af009623340168b8d000606e2016c3e108e60dec6af836d0102063c0f28113087a11041d98169005a1554017402d86da2ed45dc83591cba00b20b4c4730616157c37f861b13c22ed46888e6f02d1063e1b68ec51aa207fc6c241278dfe035c12e8127052900ee1a4803a807f12ec01f8020815f062405740b9893e12a419c8908815f02e405781e7036a000c015818f19a21c3c3998a3911a5079e00181b503ce059c0da898f0409059e1b68d65022635446c280c50d32396c0b34205840a0db424f8cd1149a1c2c3878caf0e663e12102c02b06da2fb40af81d700b506d61b680450006022c76381b519a2316c1378c891aba079404041b586da1c3c38687331ae2161205cc1890171063e60a8905190502e605780b9119a06d205cc433152a323c01580b903d102be15f8189031e000c5278a4b015d03860708b86831f2f94466818e810300ac0408ee500561a5c04081ff879e34920a5c36100c60674285837d059211cc6a5814b041e0ecc06b41f58d9a06120aec15d008a07ec56f40e59ae6130c398408383d613ec1b68ef30e621cbc3698caf1e5a0714072808283e311ac08b8a5083df07ac79d417d897615541b0837d00c633cc01389bf027e081c0fc8ded028a14cc1ab850d134e13fc4ba82430c9a228208ac17d0bbe04520f4c027011601c20f3cee31829072e0228b8708a2234c3978caf1b0a24dc0898d6916a906de0db8b5b14462e9a042c55b010906e60228b8a836f11445d341638abe11c417e8162836b3b8c60b41ad825a03d20d4cee316e1068e3c58dfe834318bc15d85fd058d065e06e8402831b11445d4416188a2355a0aec0451655055e0228ade81a707742fe855d01a60b2a058c30b1ea219ac0ae80b082a72eb449b8b60829f1d9451b414d87ba140470e8822828f0d2462f85408253022c4de41198bde127c6c181190e260cfc68d4119880e360a087c045170902d61ef8121016900a6012802882130ab46da40eb838e1bf2071ca1317650386225858081931a840f58e74817b125c27e80be816326442e28fa71a9902561b485188123037403f406f9bee0c0c6df813c807700ec4ba403588ee377c01a8db480b30e9470089d680a3011462d4035806e00d417f404d8a8a0164681403b87560ea4108402f9bda142c0a54029819e017200ac029099600a400a800b0076301c5c9804d00860bcc028846d005d014600a803b1726002c603804d0086041c034868b0d4e1a4c6658bd900a2014e0e784c080a3045c603404d802a00ec5588085005100ee0148015001618c4001803b00a211bc064804305e601340218bab005f041c017806880a300ec01480150016000c60e804d86d61584172403b805200540058003007601340218051020e03f45ac405180860bcc0288b5908de045c19d8d6c809b000c00a8029001600ec026836b08de0382026c1dd159a060a01dcb6b183a057c1b5846901c2053c0ab402994f2002c318847d00760054037805300de002c318847d00760054014804305e627a40268b9d021635b43988d77074a268a026c9110412073c4cf4029800600540058631007611f4037802903ba03ac0488959173a1844318847d0076267c1b58d6d12221cbc02681ff135e14c40db86e713aa0fe415b8a0e8123002c318803b08fa07740e5899e809b18c44f480bd009a0534672892080df002c00a8003183a301c5318c1080a7318c0848b9280532eac3ba8c84802b00a42658014805f1a4436185f319d9005600a80e30052002c0298003005e01840378091038e150a048c003005e0184037861305e60d7c22d8631058a02444f6406f85e6116c5cc810700d21a443618ced022604647a3402f8c62000c22d802f0c2611fc0ee80ea805f0774017402981c600540878061001618c423e845b000602c41b181df005231a430981c900dd024608f809512dd00a6318800300c20bcc22d802902163a5c0018091166d02c60718015021e018409480b1172104a6094810b0bda1da2094c45b000631a45cc83d7021617b40a34091823e20f474580908053184c014410f801618c423e80e308b6005400181dd01d6184c634810f03c22e62087c45b021304244ac40eb8c6200a450882f10ee226644b189bb0429038e00580150006303430980e31d2e2c1c0158003181a140434f40e380063034309837516ce000c0d08c0c80df0b144d0406d88ea04ea00ac01509960054071800b0c62000c037861308fe115c318806c80df0da422b8b710712241408f873900561b14575806f16fe0bcc048815501fa031412c8b5f004a23cc109406f94d2021200ac0e3001618c4001847d08ae18c400a861300d9005600a8457021e3a5c037818d01d5043e1b484570712) (q (ReplayFast.packedGroup 6 0x115c5a7403f805a00fc00181a900060afc56c83dd06da11740db403f805a010c01f4081857e054c7c08ae880fb0afc57582bf0ede2ba2021c3b5029500fe5758b3f15fe040c077402f9f1a334200bc03f005e007c00b402f808a00b40218003015e010c0018017007e00b40da8003057e2ba40e884fd06da00bc5738c2d19ad00be1be85550976339c0a3802e8087005c01f802d1ad2044c1b682bf15d624ec51b402f87ce066a00bc045007e005c016804b016601f4001802f01022c5402180d9012a05f458e4081800601140408af31652311c6f58b268103000c0408af915fa02540be8afa810304dc1b08063010203f408b81151b2902060018b0f02fa0202017c07d0006012c0168017007e02cc1b0806307c2067427c802f160603641b68d731a7e1cc41cf8d371aa900be0318361033a13e400180450136057c5798afd01ca0db40e88b01005e23b204dc06306c2067427c8003008a026c07e80b116520db40e8800184ee0002058c0fd0161000608b82490d323b0c00080e9038503961f0837f049a11c406b86ff0aae18741db83b3026a17e409540b1800633cc4df817d041a0ce44a8409b80060914587407d805a005c01f80b3008a01f407280a715e62cac0588b1480fb01f45818af11642010c22c83df125e009c21480d880fb01f404d8027085203ca04dcb1101362c2a072c04b005a005c01f80b300fa039458181f1164101f60af8aff1ae61cc4369807d137d03961bd83e1049a039407580f3937e071c0798261169503ce1b5846b070a09ec39840eb9622020c58740e586c2018c1f080c9827204ea059c0b30006005c01681b500060afc56c8adb01ca2ba2059c02d002e02cc5818af115ba2c8405ac935022e28f434540b3857e2b6456d8aeb016309dc08b80b2815f2b7c6c48b28807f00b401f8189015e000c59e8245163102be59f8b1914f227dc59e4081930e2c3201fc017005a00fc57180810006063a040cae316322c240578b3e807f005c016803f01020afc56e40818162000c08582bf01022ba201fc017005a02d45818add1f1200fa05ac02d019a03d456d40b38a0207ac0a740818bde0db404040b1857e2b6a04ecd89161d02061d2897e807f27d459f87751621005e016803f002e020400f809d057e06d41228ae881532b946c48b42813b0f9c3ea80770006027400d849b11522d3a03bc09300ee054a04ec73515c9020601f857d0101026e13b809a8103005c016808115e2010c0da836907be000c590850101921cb2040c017005a0afc040409b87be0da428081eb0e5a1a8435880b481032b6457283df06d209dc0408ae903a213f41f2408195ca0f7c1b480031d922baa03bc55b02d1005e01f83e108e601dc00b812d035a1b6c04d809d18be2854220843f06a20eea03bc03f005a012c0548a9500ee0d840408d4b1642179421d40a9807e11cc1f0802d036a000c1af8b211d6a24f200bc03f005a012c00b850f015203cc1b082c90102071c6a5839f0bca09844ce83168153005c6c4803f005a012c0ab8d8903a22b6413b80a909fa054c0ec8cd681530dec56c827708e60f8405480b115d618942aa827f04ae2bb423489d481630dec27e81d115b209dc0f5876103822bb466e830b1296157c3af827f15222742054cad904ee0f840548aeb0c4a155449f40a983a22b6413b876115da252c2af893e802f00fc2be803f005a012c00b82bf15d1005e1af847307c20d647428d4b0bee000c0ae83a906be0f841bd8d5f08ea15fc00b813b0946121c0078a34802f0dec6af813b0afe005c101839b0936054a01fc02d016600fc06c836d01522adc76c40a9805a00fc05487b315e102a6016803f06da2c641ee80b31db2036201fc165016600b407581cb039e00fc2f78ec7068e399c13a849f024900fe5a183d701522d2c5a1808b004e3b1c04b8343068e0d246f48cef1cce0c0c04d8c5f0502159c2b9803f1692006c5a68557016100fe2aa81990a8205ec01f41cb83962ce457b8b3d06d237aa0e5c245039503ae3d9802d0166059407581cf848a2cf2075c1cb0bde03ac0f441cb83da2bf20b2c0b3005a06a40da81650f660afc572836d08960f5c0dbc88115d106d650f8adc82cb00b4059816503532b8c0c7cd891679059615f816481672a54059416583da2b62059c02d02ca000c3d980b315c62bac03cc07915c905a600a8aec8167000c1b6816901662cfc0868b208167351469f8b7707ee02ca0b4c06913ea36e459f8a7716890596016816502cf0afc56c41658006059c07789f502ca2b8a0b3ca330206041456e415381262b9a0a5c093032503be0778b3e82570b84337406d86be0f9c036812a827308d44df4049804e0c1c0388347009103d608680ee81671a5477940af839e231a016c02d015e132c77180b3005a02bc4df81db0afa01cc0c780dd0542091460d40f386c23bda002c9a71cca17943058cf5000902ce057802d0996012c057802d016603cc0e381db0afa03d41b0806302360dfc1f0824102ce111c238824d11ae269c0628e651372029207ac16701ea3b8c61240f580560db402d827081e700b44df80ae816700ac3b789bf03b608da040c3611a960b2423983e100c60dfc6af820f029604e2016c2bf005900be2f58964805b00b4017802b0166020400188cd16e224145d540b387e63b8c5b540819752) (ReplayFast.packedGroup 6 0x14b40678191011a03e432f8177172605b45cd80171e96184c486402d86f60f8409d4017802233cc5ca849b005a00c40a480bb002e2b840d284d70b0e1d6200bc01119e62e540168031029202ec5cd8a490a5a00940678017032200e411e80f900ae05b45c980151a7207f47a5861303d626c2018c0110936071c0ee80610a0207ac0df86d50d921c3c65d8ccf0636067c1828ae0805b004467989b3172d005e07c8dde80231cd400b80311d2e00b4001801106da00dc23583831396099c398848f17621aa436988ff0ab62dfc17281c901da2d7a016c735007a005c0188e97002205041b6802d07121cc439b872f0da61c343b68caf008200e4021855b065e14040f5818b146e071429a8537022e047c08e85cf1a5e12c4378832b0f1a0dec00a82d880830624087403d8e6a00441b6804508d60e2439886d3002e00c474b8aa113960e7c24780410ab606c447f803d065e13dc4bd896901cd0106008836d076a11ac1c4872f195e005c0188e97003a28dc08b8b5a80231cd4008401b93ba062a008c0110036005c0188e9716d6000c5b880a706da114403c83830e621c343b5831916da123c19781b10ab60b944bd80dd02fe265a00dc041002e3d6c1b6801700623a5c00d816100a1006e00b80411eb6005c0188e970006013c5d58bb1003601545dc404f802e00c474b836d009e0154071861313021cdc28081eb0e8501566f08016809f005c0188e97011a2e9c02781eb09e617ec2ae830b08ee071c10e8c970eed013e5d381ab1759010600b80311d2e01040278161036202341b683830e621c3418b839f07e9013e00b80311d2e0104001805517462eac0278bb080ab005c0188e97008201545c48b850ed634f40704055802e00c474b836d006613d45d38b9f1e4e112c1eb85db0e621cbc38687170e4a0c5c190839f0a5e2264216812116b5010600b80310082156c0058e9700ba17ec185823100a901765c787d71759015600b80310362023428780d10069010600b8031011a0db402081dd00aa181c2238f4304a901061988017011a0094067805f00123d9a008c36d0022010403b805d00f2005c74b803080bb00441bd8017007201ac018850f01a20d7c1f0805d06da00441bd801700720104197832b096201dc0188329076601ac28780d100062dc40f5892d03922d8c2ad887300f901de7ad8016808300441b6804100ee060203ccf0b16d101de0088041002e00e41bd806b0062143c068835f07c2065402ec063019101061b6801700623a5c020808d00720dec035850f01a2009406780811056032c3c182fb02ea111c028c3830e621c34021c76b062e0e945cf404180f2005a008c36d0062005c0538e97008201dc00880378062000c1434011802e00c42ad81b1011a000c01280cf1b6a004401b80431f5a0872021c1c71c221b543878d87062d01060188003002e3a5c1b680411e160a5c5cf4041802e02340214031857e024c219803101b2062400b823b002e10cc0288d730e621c343978caf17421dac1488baf1e7e01ec0f58bb48063024c066846b0866005c6b987310e5e1ce4363870d195e1b140288025006202241168cf30a2d00c600b802506da00c4219804114b6297c5d0876b05222ebc79f81b100ba03140a8815505360a7c0fa4051802e10cc0288eb70371024e15f801701360224049409b802e10cc5b7808d01270db47858092812b008c4c9409386da10cc00b8093182a02541c187310e1a1dac18b8c89073e06c41fa40958866005c223846919220c2c6ef409386da10cc00b809307061cc4386876b062e0e7c04a8cf316dd02566e18baf036205c2049c017086633cc5308b6f03220632041c6ff01ae0304238861d0aaa19a40b184bd024d02067af801680f300e41bd806b032101de00b8dc3008a290c0c84043802e033c239819113fe0cc42d9865f135900fe04683011192033c098882b00220a9a01ec18b16e900be0218478805b11742358b68802f005c01681bb007d00b60168079007a2c24017807680f301dc1b6845d1c5901de016807703122cf203bc03f03c2005a01fc03d002e00b401f807700f2020456d8ae515762ba2040c079013a36242178b4280f3181c0ee80790006168439888451de62d1203cc60703ba01e203ec1f711fd01e658583690b421cc47a24077805a00f401f808f032611ec51c8093120e132419c403f807a005c016803f00ee0afc56d802f15d101de30381dd0006168412f87311de62c446b68b4e807f00b401e803f031206a201fc003007e0fb46fb8113031207bc59f403f800600fc5848ae315ee02d459f403f82ce0f740b580ff071a2b6a01ec017025200f4016803e80ab07743038ca70c92027c20b404383ba06842fe855d01561d6a01fc045057e2b7a01ec0170252005c016803d007e000c15f8ae906da1ecc49980a8807f01f4021805513d601dc1b6803e8087010c5718aeb0f6601e2021c7b303ba0c040d0836d01261324069803f9b5a010a01ec02d002e00fc0418003057e2b641b6803d01520f7c22881b6807b00b400b803f0106000c15f8081009600b400b803f010618942398a2507e20c040a082890992155425d8257007a2bb464e846912fa27a44ac8a0b0222096c0d386cf0d69020e04a82bf02ce2bac0418ae8812b181c4f581dd02920db402185a10e61010e7798385168a))) (q (ReplayFast.packedGroup 6 0x4dc4b58cdf12d9006e03d83e71ad201bc181801f027a0eac50480c113a6129a00cc97300f1003615f807908aa02e400b8497001a11fc0088a0d19be281a006c2bf002e0094005804b001e00641f380971ad201bc006830311e6103c1d589770b8a028440d8cfc80330afc05c8017092e01e41bb8455001e01b4005804b015604dc1ef83b1006e0df400c874708563af41d78611018613f420080bf00c20e7c2ff823309fe00d200ccea901710036012806507ce025c6b4806f060623cc09e83ab0752374c12785c5162e0064198800d0e99003e15f800f0062020403e8089137a02ea007c2bf0062003c00d80410286013a020c089137a008c04b804907da0c0c07b82810ace33a40d98da880370e9404489bd0081003e15f8001018a0e9415f80310172003c03c837707ae27c401b807b017a005a007c1430156003c00b82730e26332c00d8a3e801f050c05583ed00f600dc1d2803306e6003c123807e806b3e2c2a34031806201f401a803f805602a2018c031074a15bc04d803f0083018408580a2807f076c2b7822f013500c62b780b0805b17b4049401b84ea056a007c113022e37dc055400782360f9c03289a71dd500060fd8007000200ac1bc80d6800f001c000802b06f200c2000c00f00020e9400d804514f2026a00dc089137a006c0304001801e000404c8e97011201f44de89f700c1003e0208379007e00b40588461074a011405c855b00be01840ee850103d6019c055808f00f2047c02c85c10e3a00dc2f283af001d023e51f827513bd017e00d802c808b023c6c1404180be02c40228339093602641d283150e2629e4221809b0952253c28883f900810266000803480bf017c04c8e97011226f46798061014a0e9405684610216031c04e849b06361c4c665818a818f127c0f940ad93ee0212052c9f700f9026601f802d074a0c5c0a187130e1602ac665850103d62b540e280ad00f1019e71d8d2680bf05040338099152a017a033c067007d02660a0809900ce001c05280c91ee60252052c099152a050404c8067000e0de406c808b018e1ecc05240d98132032609481410132019c00384fb00c217bc0f481c719e9031e4de8060814b0534027404d828a013202dc1cd00b502461bb80908147075c08c40538202014a00fcce3003d004e6dc8012806300c4705404186f213ec020403f813207ec057402f86020094046803f005e377a04cc1fb00bf00b4705870b00be2b5403c405f9c161c2c1bc87b301560f74715404192b6360a007c9cf065100261af80cf011a197c00f802501320cc402f83810772201c004819f1236003c051840b027611d40e98040807319f401c8108803f34242df80a48003001c0168001137e076c00f400186f2009c4df813f038e077c0308245009e1404000402d805a0202000c0fd000102a67578dae805b001c016800b0152156c0368997038e07240c180608153078c05c408f8e26332c25c406d8226045c6b480aa805b00b400b8141011e02c419c80c7034a231467888e8805b005c24d802d147602e2016c01709360de4064800b02820364030860703ba036c01c81eb0306157400880e1096200b403284df127201b2016c0a908da004430380c9001605040558117005a0372070c501061224b206ec0a90a5a01e423f813705761d02016c35f07c20dec6c9841b065a16fc23a8e630ff200b206dc1dd002e002c01b88f903061c7c2ae867d0022373a06cc017093607ac45840d78dd23922003c00701ae014454a81e300f9035e0408007800e02bc06984cb0109034e01380d1827e02ee1228060800f15f40034011802202ea066c01118f5032e0088c7680c3004403040c98022291a062c011173102e60088b96816b004460640b380222afa058c01115c102be0088b66815700445ab40a980222e6a053c0111581027e0088a80813b004463a409b80222cd204ac01118dd024e0088c7c810b0044605408180222e4203ec01118cd01e60088b9280ef00446034075802231c2035c011166d01760088c6880af004463f40558022303a028c0111809013e0088bdc808f00445ef404580222cca021c011181101060088ab4807b004462a403780222e0a01ac011165d00a60088b06802f00445ca400b80222922003c011002e00a4570800700160044239802b06f200d418089eb172e33443858715195e1a240d1403580221ecc5ab847307c2291c524806113ee2e5c1af855b06b23a146a583a90bee34447368ce103f207ac13b89a8800f001c008800b806a00445238a490ab6257c0054007805200445248037002211cc57087b316ae0f840158a471492018400380c513ee2e5c1af855b06b23a1420c839f075217942fb8d111cda071c0c581230daa1b5c08986870e1e19e437d8173008e0c6c06d82f10565001e008806108e63c641f08a47149205bc32f812f13ee2e5c1af83591f0e11d4704803d000e00b201ec3331a3e246a01bc085006b078c5cb400b80162e6a014c1b10052004404681b11b86291c5248b83019e064401a80f902da2e4c5cd811306e100c6360870a802f004400b8b91180a00c40088a95011602e463340318022005c6028b9100460254046807500c2091463340178022005c5b38c09137e071c75b8b0703be302c24c8262802f15f40088379172a005c570802b0dd2333200bc0111492) (q (ReplayFast.packedGroup 5 0x312004c0010006001c0028e97018a02cc053800900ba00bc1d28061021a075462540099d2e0314067808d0166029c0c8865f00ae00542ad80cb0ed6126c2da800900721c4a003c0030002003406640038006001c002808b001a004403e8007000a004c04a87b3009e26f4030800f0bca002a009c007000a0034008807d1c161c44669871319961b2c1d283d7089221b40ac802700e2071c4de806105520a642f68185037a380c0494011800a001c0458cf3000d003e1ee81051dbd00360028007025202ea005c0df0059001e15f8229017100160008005016a0014001808509fa0034003800b00a2382c38986cb039a33d424f82451b1a061c2f4806103ca067c2aa80b700a90036002800b0086000c042805104e61c4c22184970f0d002e0028001016a002c4df81c700c60d84006819d09f20dfc1f0811b0402001447a809f010a269c73285e519e90036001800d0056002c002808500ee0ddc039805b02bd0036006800b000a00a403b804300f6035401989d70e421a840398090801b003400580050006021403b8cdb0e1632bc0398196801b002c00280290006021401180d08017001400080b5000f001c00280031b120212003c0af000b001453c800b000e00340028001008e031408b80fb00d21a4c345869119961a9c6698c2b00ba0d7c1f0805300c2181c6c5841a8017001400680070002003c74b800a801f0314023892700e900360068a7900090036003800d000a0004062806b0ade39246d8805d0d0a041c009860700c10036006800700020314675805c801b001c002800106be003c006836506a235a408983e7018a041c3c28033007a18246c5806e801f001c0028001001a03c41f38e85060600946b48ce7012e0d4403280a700c2137c152827d044a10d41d48dd312ee15fc0508827057214a2006c3e7000a0d7c0038065000204ec00e80f1014e11d2003c003000b003c00280071d6e00040668001007e01aa005c00100d6204403a4007800a0afc00080c4800b003c02580070016018c1b0819d09f20dfc1f0811b004e33cc4df8241027e071c0fc820d08e20514002400b801e001c75b80d30136204404a4007857e02e4003803f0161001e00782bf0172012c006801100f600dc1b98033000e002c02d80aa80170dfc1f0800b1ad20c0c09980bb1ad2025c0328555004a08946e981af04a60084043804d02f21f8401d400780f600dc2aa800b08e2020c00387490bfe02ac38c84c300c1004605c8987002d001e6b48133012e11c4003834904960a4c1128f8a800f01941bf8006801b0afc007806d017201e422a8019006e01ec00b800d092e155c23f80110036) (ReplayFast.packedGroup 0 0x4001800900d6001c0028a9517ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22229 : (runProg 6 (evenMask 217) (s22229,get4 s22229 0) p22229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h71 h74 h78 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s22229 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4272,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1236 88),(R (R Z5779 u36 36) u56 56),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2350 u38 38),Z7459,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3201⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4598,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R Z1495 u85 85),(R Z6320 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7833,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3341⟩,⟨⟨Z679,(R Z4847 u8 8),Z679,Z679⟩,⟨(R u88 Z1646 88),Z6778,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u37 (R u21 Z2716 21) 37),Z3614⟩,⟨⟨(R u18 Z898 18),(R Z5408 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6991,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,Z2946,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4384 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5946,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2386,Z7483,Z2386,Z2386⟩,Z3247⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z4672,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1515,Z6525,Z1515,Z1515⟩,(R u34 (R u18 Z2561 18) 34),Z3390⟩,⟨⟨(R u7 Z739 7),(R Z5038 u56 56),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6837,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2800,Z3651⟩,⟨⟨(R u18 Z992 18),Z5493,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z7024,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R u121 Z2981 121),(R Z4002 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4474 u36 36),Z141,Z141⟩,⟨(R u91 Z1381 91),Z6066,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,Z7722,Z2432,Z2432⟩,Z3277⟩,⟨⟨(R u91 Z557 91),Z4728,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1547 u78 78),(R Z6624 u104 104),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2641,Z3471⟩,⟨⟨Z777,(R (R Z5138 u36 36) u78 78),Z777,Z777⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6873,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,Z2853,Z3746⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5613 u36 36) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2224 44),Z7301,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3100,Z4080⟩⟩,⟨⟨⟨Z193,Z4548,Z193,Z193⟩,⟨(R u27 Z1403 27),Z6092,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2448 44),Z7795,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3307⟩,⟨⟨Z630,(R Z4772 u8 8),Z630,Z630⟩,⟨(R u91 Z1585 91),(R Z6723 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2684,Z3566⟩,⟨⟨Z812,Z5236,Z812,Z812⟩,⟨(R u101 Z1940 101),Z6931,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2906 u104 104),Z3811⟩,⟨⟨Z1141,(R Z5711 u36 36),Z1141,Z1141⟩,⟨(R u101 Z2304 101),Z7384,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121),(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1241 88),Z5840,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z2355 u38 38),(R Z7464 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3205⟩,⟨⟨(R u88 Z391 88),Z4624,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1500,Z6338,Z1500,Z1500⟩,⟨(R u121 Z2523 121),Z7837,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3359⟩,⟨⟨Z686,(R (R Z4862 u8 8) u36 36),Z686,Z686⟩,⟨Z1651,Z6787,Z1651,Z1651⟩,(R u101 Z2734 101),Z3620⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),Z5431,(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7005,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2951 57),Z3880⟩⟩,⟨⟨⟨Z88,Z4416,Z88,Z88⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5969,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2401,Z7488,Z2401,Z2401⟩,Z3259⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z4682,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1519,(R Z6571 u104 104),Z1519,Z1519⟩,(R (R Z2590 u82 82) u98 98),Z3443⟩,⟨⟨Z751,(R Z5077 u78 78),Z751,Z751⟩,⟨Z1813,Z6853,Z1813,Z1813⟩,Z2804,Z3666⟩,⟨⟨(R u88 Z1021 88),(R Z5528 u56 56),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u74 Z2150 74),Z7028,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4504,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R Z6072 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),Z7727,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u74 Z592 74),(R (R Z4751 u8 8) u78 78),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1551 u78 78),Z6666,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2647,Z3491⟩,⟨⟨Z783,(R Z5143 u78 78),Z783,Z783⟩,⟨(R u101 Z1892 101),Z6878,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2857,Z3753⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z5635,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u44 Z2230 44),Z7305,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3105,Z4096⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z4562 u36 36),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1424 91),Z6096,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),(R Z7806 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3311⟩,⟨⟨(R Z639 u5 5),(R (R Z4789 u8 8) u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1596 91),Z6728,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2690,Z3577⟩,⟨⟨Z822,Z5285,Z822,Z822⟩,⟨(R u37 Z1960 37),Z6940,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2932 121),Z3821⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),(R Z5734 u56 56),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z2313 101),Z7435,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3172,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1246 88),(R Z5849 u56 56),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2367,Z7474,Z2367,Z2367⟩,Z3211⟩,⟨⟨Z406,Z4640,Z406,Z406⟩,⟨Z1504,(R Z6502 u104 104),Z1504,Z1504⟩,⟨(R u34 Z2547 34),Z7841,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3376⟩,⟨⟨(R Z697 u10 10),(R (R Z4885 u8 8) u56 56),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6791,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2774 u38 38) u56 56),Z3637⟩,⟨⟨(R u27 Z954 27),Z5440,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u57 Z2074 57),(R Z7010 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2973 121),Z3891⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4444,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1330 u10 10),Z6006,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2414,(R Z7708 u104 104),Z2414,Z2414⟩,Z3264⟩,⟨⟨(R u27 Z522 27),Z4690,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1525,(R Z6612 u104 104),Z1525,Z1525⟩,Z2594,Z3449⟩,⟨⟨Z760,(R Z5091 u78 78),Z760,Z760⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6858 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2821,Z3690⟩,⟨⟨(R u88 Z1034 88),Z5585,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2175 44),Z7032,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z184,Z4524,Z184,Z184⟩,⟨(R u91 Z1392 91),Z6082,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2440 44),(R Z7772 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3296⟩,⟨⟨(R u74 Z603 74),(R (R Z4757 u8 8) u78 78),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1559 27),Z6694,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2662,Z3517⟩,⟨⟨(R Z799 u8 8),(R (R (R Z5153 u36 36) u56 56) u78 78),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1896 101),Z6917,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u88 Z2889 88),Z3763⟩,⟨⟨(R u21 Z1104 21),(R Z5659 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2239 44),Z7351,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121),Z4112⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z4572 u36 36),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 Z1429 91),(R Z6262 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,(R Z7810 u104 104),Z2464,Z2464⟩,Z3315⟩,⟨⟨(R Z665 u78 78),(R Z4807 u8 8),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1606,Z6768,Z1606,Z1606⟩,Z2695,Z3591⟩,⟨⟨(R Z826 u78 78),Z5320,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u37 Z1970 37),Z6944,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2938 121),Z3830⟩,⟨⟨(R u88 Z1183 88),(R Z5748 u56 56),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2329,Z7440,Z2329,Z2329⟩,Z3180,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4346,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1251 88),(R Z5863 u56 56),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R Z2379 u78 78),Z7478,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3239⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4658 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1510,Z6513,Z1510,Z1510⟩,(R u18 Z2554 18),Z3384⟩,⟨⟨Z728,(R (R Z4900 u8 8) u56 56),Z728,Z728⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6833,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,Z2781,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z5454 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),(R Z7014 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2977 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1377 27),Z6038,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,Z7718,Z2427,Z2427⟩,Z3270⟩,⟨⟨(R u91 Z548 91),(R Z4712 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1531,(R Z6618 u104 104),Z1531,Z1531⟩,Z2623,Z3463⟩,⟨⟨Z773,(R Z5121 u78 78),Z773,Z773⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6869,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2837,Z3696⟩,⟨⟨(R u21 Z1046 21),(R Z5598 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2217 u108 108),Z7036,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3089,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z189,Z4536,Z189,Z189⟩,⟨(R u27 Z1398 27),Z6087,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,Z7783,Z2444,Z2444⟩,Z3300⟩,⟨⟨Z618,(R (R (R Z4764 u8 8) u56 56) u78 78),Z618,Z618⟩,⟨(R u27 Z1566 27),Z6715,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2675,Z3524⟩,⟨⟨Z808,(R (R Z5174 u56 56) u78 78),Z808,Z808⟩,⟨(R u101 Z1902 101),Z6927,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2896,Z3794⟩,⟨⟨(R u18 Z1114 18),(R Z5704 u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z2281 37),(R Z7372 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3142 121),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z4584 u36 36),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1470,Z6306,Z1470,Z1470⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7814 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3321⟩,⟨⟨Z670,(R Z4831 u8 8),Z670,Z670⟩,⟨Z1629,Z6774,Z1629,Z1629⟩,Z2700,Z3599⟩,⟨⟨(R u65 Z872 65),(R Z5363 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6987,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2942 121),Z3859⟩,⟨⟨(R u88 Z1230 88),(R Z5765 u36 36),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2339,Z7455,Z2339,Z2339⟩,Z3196,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z4276 u36 36),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u88 Z1237 88),(R (R Z5783 u36 36) u56 56),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2351 u38 38),Z7460,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3202⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4608 u56 56),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1496,Z6325,Z1496,Z1496⟩,⟨(R u57 Z2490 57),Z7834,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩,⟨⟨Z680,(R (R Z4855 u8 8) u56 56),Z680,Z680⟩,⟨(R u88 Z1647 88),Z6782,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u37 (R u21 Z2720 21) 37),Z3615⟩,⟨⟨(R u18 Z901 18),(R Z5412 u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7001 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 Z2947 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4398,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5954,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2388,Z7485,Z2388,Z2388⟩,Z3251⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z4674,(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1516,Z6526,Z1516,Z1516⟩,Z2568,Z3403⟩,⟨⟨(R u7 Z742 7),(R Z5061 u78 78),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R Z1791 u33 33),Z6838,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2801,Z3661⟩,⟨⟨(R u18 Z1003 18),Z5494,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u34 Z2122 34),Z7025,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u121 Z2982 121),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4476 u36 36),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1382 91),Z6068,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,Z7724,Z2433,Z2433⟩,Z3280⟩,⟨⟨Z560,Z4732,Z560,Z560⟩,⟨Z1548,(R Z6626 u104 104),Z1548,Z1548⟩,Z2642,Z3472⟩,⟨⟨Z778,(R Z5139 u78 78),Z778,Z778⟩,⟨(R u101 Z1889 101),Z6875,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2854,Z3749⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5618,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u44 Z2226 44),Z7302,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3101 u108 108),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4552,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1404 27),Z6093,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,(R Z7803 u104 104),Z2449,Z2449⟩,Z3308⟩,⟨⟨Z631,(R Z4782 u8 8),Z631,Z631⟩,⟨(R u91 Z1586 91),Z6725,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2685,Z3572⟩,⟨⟨Z813,(R Z5248 u36 36),Z813,Z813⟩,⟨(R u101 Z1941 101),Z6935,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2929 57),Z3813⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z5714 u36 36),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z2307 101),Z7385,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155,(R (R Z4176 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4300 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1242 88),(R Z5843 u56 56),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2356,(R Z7465 u104 104),Z2356,Z2356⟩,Z3206⟩,⟨⟨(R u88 Z393 88),Z4626,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1501,Z6341,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z7838,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z687,(R (R (R Z4864 u8 8) u36 36) u56 56),Z687,Z687⟩,⟨(R u88 Z1652 88),Z6788,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u101 Z2738 101),Z3632⟩,⟨⟨Z936,Z5432,Z936,Z936⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7006,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u57 Z2952 57),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5971,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2404,(R Z7697 u104 104),Z2404,Z2404⟩,Z3260⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z4684,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1521,Z6588,Z1521,Z1521⟩,(R (R Z2591 u82 82) u98 98),Z3445⟩,⟨⟨Z753,(R (R Z5078 u36 36) u78 78),Z753,Z753⟩,⟨Z1814,Z6854,Z1814,Z1814⟩,Z2805,Z3668⟩,⟨⟨(R u88 Z1022 88),Z5530,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u74 Z2162 74),Z7029,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z174,Z4506,Z174,Z174⟩,⟨(R u91 Z1388 91),Z6077,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,Z7731,Z2437,Z2437⟩,Z3291⟩,⟨⟨(R u74 Z593 74),(R (R Z4752 u8 8) u78 78),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1552 u78 78),Z6678,(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2649,Z3495⟩,⟨⟨Z784,(R Z5147 u78 78),Z784,Z784⟩,⟨(R u101 Z1893 101),Z6881,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2858,Z3754⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R Z5647 u56 56),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u44 Z2233 44),(R Z7345 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3106 57),Z4098⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z4564 u36 36),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1426 91),Z6098,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2453 44),(R Z7807 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3312⟩,⟨⟨(R Z640 u5 5),(R Z4792 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1597 91),Z6729,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2691,Z3578⟩,⟨⟨Z823,Z5292,Z823,Z823⟩,⟨(R u37 Z1961 37),Z6941,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2933 121),Z3823⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z5735,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z2316 101),(R Z7436 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1247 88),(R Z5853 u56 56),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2376,Z7475,Z2376,Z2376⟩,Z3219⟩,⟨⟨(R Z429 u10 10),Z4644,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1506,(R Z6503 u104 104),Z1506,Z1506⟩,⟨(R u18 Z2548 18),Z7843,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3378⟩,⟨⟨Z724,(R (R Z4894 u8 8) u56 56),Z724,Z724⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6792,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2776 u38 38) u56 56),Z3639⟩,⟨⟨(R u91 Z973 91),Z5443,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u57 Z2076 57),(R Z7011 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2974 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u74 Z1345 74),Z6018,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2415,(R Z7709 u104 104),Z2415,Z2415⟩,Z3265⟩,⟨⟨(R u27 Z531 27),Z4700,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1526,(R Z6614 u104 104),Z1526,Z1526⟩,Z2600,Z3451⟩,⟨⟨Z763,(R Z5096 u78 78),Z763,Z763⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6859 u104 104),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2824,Z3691⟩,⟨⟨Z1035,Z5587,Z1035,Z1035⟩,⟨Z2207,Z7033,Z2207,Z2207⟩,(R u121 (R u91 Z3041 91) 121),(R Z4026 u8 8)⟩⟩,⟨⟨⟨Z185,Z4528,Z185,Z185⟩,⟨(R u91 Z1393 91),Z6084,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2441 44),(R Z7773 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3297⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4758 u8 8) u36 36) u78 78),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1560 27),Z6701,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2668 u36 36) u56 56),Z3519⟩,⟨⟨(R Z801 u8 8),(R Z5158 u78 78),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1898 101),Z6921,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2890,Z3786⟩,⟨⟨(R u21 Z1105 21),Z5660,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2242 44),Z7352,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3136 121),Z4116⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z4574 u36 36) u56 56),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1430 91),Z6270,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,(R Z7811 u104 104),Z2465,Z2465⟩,Z3316⟩,⟨⟨(R Z666 u78 78),(R Z4811 u8 8),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1622,Z6770,Z1622,Z1622⟩,Z2696,Z3593⟩,⟨⟨(R Z827 u78 78),Z5321,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6945,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u121 Z2939 121),Z3835⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5749 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2332,Z7441,Z2332,Z2332⟩,Z3181,(R Z4216 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1252 88),(R Z5869 u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R Z2380 u78 78),Z7480,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3240⟩,⟨⟨(R u65 Z443 65),(R Z4660 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1512,Z6515,Z1512,Z1512⟩,(R u34 (R u18 Z2557 18) 34),Z3385⟩,⟨⟨(R u7 Z729 7),(R Z5013 u36 36),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6834,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,Z2788,Z3645⟩,⟨⟨(R u91 Z982 91),Z5463,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2100 121),(R Z7015 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2978 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),Z6040,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,Z7719,Z2429,Z2429⟩,Z3271⟩,⟨⟨(R u91 Z550 91),(R Z4716 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1533,(R Z6619 u104 104),Z1533,Z1533⟩,Z2626,Z3465⟩,⟨⟨(R Z774 u71 71),(R Z5127 u78 78),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 Z1879 37),Z6870,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2839,Z3742⟩,⟨⟨(R u21 Z1051 21),Z5601,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2219 u108 108),Z7296,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3093,(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4538 u56 56),Z190,Z190⟩,⟨(R u27 Z1399 27),Z6089,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,Z7784,Z2445,Z2445⟩,Z3301⟩,⟨⟨Z619,(R Z4769 u8 8),Z619,Z619⟩,⟨(R u27 Z1570 27),Z6716,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2679,Z3525⟩,⟨⟨Z809,(R Z5175 u78 78),Z809,Z809⟩,⟨(R u101 Z1903 101),Z6928,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u88 Z2898 88),Z3795⟩,⟨⟨(R u88 Z1135 88),(R Z5708 u36 36),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z2284 37),(R Z7373 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3143 121),(R (R Z4150 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u7 Z319 7),(R Z4588 u36 36),(R u7 Z319 7),(R u7 Z319 7)⟩,⟨Z1476,Z6313,Z1476,Z1476⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7815 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3322⟩,⟨⟨Z673,(R Z4836 u8 8),Z673,Z673⟩,⟨(R u88 Z1640 88),Z6775,(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u37 Z2703 37),Z3602⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z5378 u36 36) u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1995 101),Z6988,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2943 121),Z3860⟩,⟨⟨(R u88 Z1231 88),(R (R Z5770 u36 36) u56 56),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2341,Z7456,Z2341,Z2341⟩,Z3198,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4288,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1238 88),(R (R Z5784 u36 36) u56 56),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z2353 u38 38),(R Z7462 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3203⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z4612,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1498 u85 85),Z6326,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2499 57),Z7835,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3352⟩,⟨⟨Z681,(R Z4857 u8 8),Z681,Z681⟩,⟨(R u88 Z1649 88),Z6784,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u101 Z2729 101),Z3616⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),Z5425,(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7003,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2948 57),Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4408 u56 56),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5956,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2389,Z7486,Z2389,Z2389⟩,Z3257⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z4678 u56 56),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1517,(R Z6569 u104 104),Z1517,Z1517⟩,Z2578,Z3408⟩,⟨⟨(R u7 Z744 7),(R Z5062 u78 78),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1797,Z6850,Z1797,Z1797⟩,Z2802,Z3663⟩,⟨⟨(R u18 Z1005 18),Z5496,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z7026,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4490,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1383 91),(R Z6069 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,Z7725,Z2434,Z2434⟩,Z3283⟩,⟨⟨Z565,(R (R Z4741 u8 8) u36 36),Z565,Z565⟩,⟨(R Z1549 u78 78),(R Z6628 u104 104),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2644,Z3475⟩,⟨⟨Z780,(R Z5141 u78 78),Z780,Z780⟩,⟨(R u101 Z1890 101),Z6876,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2855,Z3750⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5625,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u44 Z2227 44),Z7303,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3102 u108 108),Z4088⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4556 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1421 91),Z6094,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2450,(R Z7804 u104 104),Z2450,Z2450⟩,Z3309⟩,⟨⟨Z634,(R Z4784 u8 8),Z634,Z634⟩,⟨(R u91 Z1591 91),Z6726,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2687,Z3574⟩,⟨⟨Z820,Z5265,Z820,Z820⟩,⟨Z1958,Z6937,Z1958,Z1958⟩,(R u121 Z2930 121),Z3816⟩,⟨⟨Z1148,Z5718,Z1148,Z1148⟩,⟨(R u101 Z2310 101),Z7392,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1243 88),(R Z5847 u56 56),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2358,(R Z7466 u104 104),Z2358,Z2358⟩,Z3207⟩,⟨⟨(R u88 Z396 88),Z4628,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1502,Z6343,Z1502,Z1502⟩,⟨Z2537,Z7839,Z2537,Z2537⟩,Z3373⟩,⟨⟨Z691,(R (R Z4867 u8 8) u36 36),Z691,Z691⟩,⟨Z1655,Z6789,Z1655,Z1655⟩,(R u101 Z2740 101),Z3633⟩,⟨⟨(R u27 Z941 27),(R Z5433 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7007,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2953 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4428,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5998 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2406,(R Z7706 u104 104),Z2406,Z2406⟩,Z3262⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨Z1522,Z6590,Z1522,Z1522⟩,(R (R Z2592 u82 82) u98 98),Z3446⟩,⟨⟨Z754,(R Z5089 u78 78),Z754,Z754⟩,⟨Z1817,Z6855,Z1817,Z1817⟩,Z2806,Z3670⟩,⟨⟨(R u88 Z1032 88),Z5540,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7030,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z178,(R Z4516 u36 36),Z178,Z178⟩,⟨(R u91 Z1389 91),Z6078,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,(R Z7770 u104 104),Z2438,Z2438⟩,Z3293⟩,⟨⟨Z596,(R (R Z4755 u8 8) u78 78),Z596,Z596⟩,⟨(R u27 Z1554 27),Z6684,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2651,Z3508⟩,⟨⟨Z789,(R (R Z5150 u36 36) u78 78),Z789,Z789⟩,⟨(R u101 Z1894 101),Z6882,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2886,Z3756⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R Z5649 u56 56),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u44 Z2235 44),Z7349,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3112 57),Z4100⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4566 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1427 91),Z6233,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2454 44),(R Z7808 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3313⟩,⟨⟨(R Z642 u5 5),(R Z4800 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1598 91),Z6730,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2692,Z3579⟩,⟨⟨(R Z824 u78 78),Z5295,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6942,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u121 Z2934 121),Z3824⟩,⟨⟨(R u7 Z1168 7),Z5737,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z2317 101),Z7438,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3174,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1249 88),(R Z5857 u56 56),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2377 u78 78),Z7476,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3233⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4650,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1507,(R Z6504 u104 104),Z1507,Z1507⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7844,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3380⟩,⟨⟨Z725,(R (R Z4898 u8 8) u56 56),Z725,Z725⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6830,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R (R Z2777 u38 38) u56 56),Z3641⟩,⟨⟨(R u91 Z977 91),Z5447,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2083 57),(R Z7012 u104 104),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2975 121),(R (R Z3980 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4448,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u74 Z1352 74),Z6021,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2417,(R Z7710 u104 104),Z2417,Z2417⟩,Z3267⟩,⟨⟨(R u91 Z541 91),Z4704,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1527,(R Z6616 u104 104),Z1527,Z1527⟩,Z2616,Z3455⟩,⟨⟨(R Z771 u71 71),(R (R Z5117 u36 36) u78 78),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6860 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R Z2829 u56 56),Z3692⟩,⟨⟨(R Z1039 u82 82),Z5591,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2211,Z7034,Z2211,Z2211⟩,(R u44 Z3069 44),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z187,Z4530,Z187,Z187⟩,⟨Z1394,Z6085,Z1394,Z1394⟩,⟨(R u44 Z2442 44),(R Z7774 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3298⟩,⟨⟨Z608,(R (R Z4759 u8 8) u78 78),Z608,Z608⟩,⟨(R u27 Z1564 27),Z6709,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2672 u36 36) u56 56),Z3521⟩,⟨⟨(R Z802 u8 8),(R Z5165 u78 78),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1899 101),Z6923,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u88 Z2892 88),Z3789⟩,⟨⟨(R u18 Z1112 18),(R Z5689 u56 56),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z2276,(R Z7362 u104 104),Z2276,Z2276⟩,(R u121 Z3137 121),(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z296,(R (R Z4576 u36 36) u56 56),Z296,Z296⟩,⟨Z1447,Z6282,Z1447,Z1447⟩,⟨Z2471,(R Z7812 u104 104),Z2471,Z2471⟩,Z3317⟩,⟨⟨(R Z668 u78 78),(R Z4826 u8 8),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1627 u24 24),(R Z6771 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2698,Z3595⟩,⟨⟨Z828,Z5341,Z828,Z828⟩,⟨(R u37 Z1972 37),Z6983,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2940 121),Z3841⟩,⟨⟨(R u88 Z1228 88),Z5751,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2335,Z7443,Z2335,Z2335⟩,Z3187,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4356 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1253 88),(R Z5870 u56 56),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z2381 u78 78),Z7481,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3245⟩,⟨⟨(R u65 Z450 65),Z4664,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,Z6521,Z1513,Z1513⟩,(R u34 Z2558 34),Z3386⟩,⟨⟨(R u7 Z732 7),(R Z5014 u36 36),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1765,Z6835,Z1765,Z1765⟩,Z2790,Z3647⟩,⟨⟨Z985,Z5488,Z985,Z985⟩,⟨Z2112,Z7022,Z2112,Z2112⟩,(R u121 Z2979 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),Z6042,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,Z7720,Z2430,Z2430⟩,Z3274⟩,⟨⟨(R u91 Z554 91),(R Z4720 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1539,(R Z6621 u104 104),Z1539,Z1539⟩,Z2627,Z3469⟩,⟨⟨(R Z775 u71 71),(R Z5131 u78 78),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 Z1880 37),Z6871,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2841,Z3743⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5605,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z2220 u108 108),Z7298,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3096,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z191,(R Z4540 u56 56),Z191,Z191⟩,⟨(R u27 Z1400 27),Z6090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2446 44),Z7786,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3302⟩,⟨⟨Z621,(R Z4770 u8 8),Z621,Z621⟩,⟨(R u27 Z1572 27),Z6720,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2681,Z3563⟩,⟨⟨Z810,(R Z5212 u36 36),Z810,Z810⟩,⟨(R u101 Z1904 101),Z6929,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u88 Z2900 88),Z3799⟩,⟨⟨(R u88 Z1136 88),(R Z5709 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z2285 37),(R Z7374 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121),(R (R Z4152 u36 36) u78 78)⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4592,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1483,Z6315,Z1483,Z1483⟩,⟨(R Z2485 u104 104),(R Z7816 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3326⟩,⟨⟨Z674,(R Z4838 u8 8),Z674,Z674⟩,⟨(R u88 Z1641 88),Z6776,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u37 (R u21 Z2710 21) 37),Z3603⟩,⟨⟨(R u18 Z894 18),(R Z5399 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 Z1996 101),Z6989,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2944 121),Z3861⟩,⟨⟨(R u88 Z1234 88),(R Z5771 u36 36),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2342,Z7457,Z2342,Z2342⟩,Z3199,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4290,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1239 88),(R Z5839 u56 56),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R Z2354 u38 38),(R Z7463 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3204⟩,⟨⟨Z390,Z4616,Z390,Z390⟩,⟨(R Z1499 u85 85),Z6327,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z7836,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z685,(R (R Z4861 u8 8) u36 36),Z685,Z685⟩,⟨(R u88 Z1650 88),(R Z6785 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u101 Z2732 101),Z3619⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),Z5428,(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7004,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2950 57),Z3875⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4412,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5966,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2392,Z7487,Z2392,Z2392⟩,Z3258⟩,⟨⟨(R u74 Z509 74),(R Z4680 u56 56),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1518,(R Z6570 u104 104),Z1518,Z1518⟩,(R Z2588 u98 98),Z3441⟩,⟨⟨Z747,(R (R Z5063 u36 36) u78 78),Z747,Z747⟩,⟨Z1799,Z6851,Z1799,Z1799⟩,Z2803,Z3665⟩,⟨⟨(R Z1014 u24 24),Z5519,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u34 Z2134 34),Z7027,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R Z4500 u56 56),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u91 Z1384 91),(R Z6070 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z7726,Z2435,Z2435⟩,(R Z3285 u56 56)⟩,⟨⟨(R u44 Z583 44),(R Z4748 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1550 u78 78),Z6665,(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2646,Z3489⟩,⟨⟨Z781,(R Z5142 u78 78),Z781,Z781⟩,⟨(R u101 Z1891 101),Z6877,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2856,Z3752⟩,⟨⟨Z1095,(R Z5634 u56 56),Z1095,Z1095⟩,⟨(R u44 Z2229 44),Z7304,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3103 u108 108),Z4092⟩⟩,⟨⟨⟨Z247,(R Z4560 u36 36),Z247,Z247⟩,⟨(R u91 Z1423 91),Z6095,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R Z7805 u104 104),Z2451,Z2451⟩,Z3310⟩,⟨⟨Z637,(R Z4787 u8 8),Z637,Z637⟩,⟨(R u91 Z1592 91),Z6727,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2688,Z3575⟩,⟨⟨Z821,Z5278,Z821,Z821⟩,⟨(R u37 Z1959 37),(R Z6938 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2931 121),Z3817⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z5725,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z2311 101),Z7396,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3167,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4308,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1245 88),(R Z5848 u56 56),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2366,(R Z7467 u104 104),Z2366,Z2366⟩,Z3209⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4636 u56 56),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1503,(R Z6501 u104 104),Z1503,Z1503⟩,⟨Z2541,Z7840,Z2541,Z2541⟩,Z3375⟩,⟨⟨(R Z694 u10 10),(R Z4874 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6790,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2753,Z3635⟩,⟨⟨(R u27 Z945 27),Z5436,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2067 57),Z7008,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2954 57),Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4432 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z6000 u104 104),Z1307,Z1307⟩,⟨Z2407,(R Z7707 u104 104),Z2407,Z2407⟩,Z3263⟩,⟨⟨(R u27 Z518 27),Z4688,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1524,(R Z6606 u104 104),Z1524,Z1524⟩,(R (R Z2593 u82 82) u98 98),Z3447⟩,⟨⟨Z757,(R Z5090 u78 78),Z757,Z757⟩,⟨Z1854,(R Z6857 u104 104),Z1854,Z1854⟩,Z2817,Z3689⟩,⟨⟨(R u88 Z1033 88),(R Z5568 u56 56),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2170,Z7031,Z2170,Z2170⟩,(R u121 (R u91 Z3038 91) 121),(R Z4022 u8 8)⟩⟩,⟨⟨⟨Z180,Z4520,Z180,Z180⟩,⟨(R u91 Z1390 91),Z6079,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R Z7771 u104 104),Z2439,Z2439⟩,Z3295⟩,⟨⟨(R u74 Z602 74),(R (R Z4756 u8 8) u78 78),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1558 27),Z6693,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2656,Z3512⟩,⟨⟨Z793,(R (R Z5151 u36 36) u78 78),Z793,Z793⟩,⟨(R u101 Z1895 101),Z6883,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2887,Z3757⟩,⟨⟨(R u21 Z1103 21),Z5656,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2236 44),Z7350,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3118 57),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z4568 u36 36),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u91 Z1428 91),Z6235,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,(R Z7809 u104 104),Z2455,Z2455⟩,Z3314⟩,⟨⟨(R Z644 u5 5),(R Z4801 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1603,Z6764,Z1603,Z1603⟩,Z2693,Z3589⟩,⟨⟨(R Z825 u78 78),Z5297,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u37 Z1969 37),Z6943,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2937 121),Z3825⟩,⟨⟨(R u88 Z1181 88),(R Z5747 u56 56),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z2322 101),Z7439,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4332 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1250 88),(R Z5859 u56 56),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R Z2378 u78 78),Z7477,(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3234⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4652,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1508,Z6510,Z1508,Z1508⟩,⟨(R u34 Z2553 34),Z7847,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3382⟩,⟨⟨(R u7 Z726 7),(R (R Z4899 u8 8) u56 56),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z6831 u104 104),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R Z2778 u38 38),Z3642⟩,⟨⟨(R u91 Z979 91),Z5451,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2093 121),(R Z7013 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2976 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4456 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1355 u82 82),Z6022,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2418,(R Z7711 u104 104),Z2418,Z2418⟩,Z3268⟩,⟨⟨(R u91 Z544 91),(R Z4710 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1530,(R Z6617 u104 104),Z1530,Z1530⟩,Z2621,Z3456⟩,⟨⟨(R Z772 u71 71),(R Z5120 u78 78),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6861 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2830 u56 56),Z3694⟩,⟨⟨(R u21 Z1044 21),Z5595,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2214,Z7035,Z2214,Z2214⟩,Z3074,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z188,Z4532,Z188,Z188⟩,⟨(R u27 Z1395 27),Z6086,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,(R Z7775 u104 104),Z2443,Z2443⟩,Z3299⟩,⟨⟨(R Z616 u108 108),(R (R Z4762 u8 8) u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1565 27),Z6710,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2673 u36 36) u56 56),Z3522⟩,⟨⟨(R Z803 u8 8),(R Z5169 u78 78),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1901 101),(R Z6924 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u88 Z2894 88),Z3792⟩,⟨⟨(R u18 Z1113 18),Z5690,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z2278 37),(R Z7371 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3138 121),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z4580 u36 36),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u21 Z1455 21),Z6285,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2477,(R Z7813 u104 104),Z2477,Z2477⟩,Z3319⟩,⟨⟨(R Z669 u78 78),(R Z4827 u8 8),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1628 u24 24),Z6773,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2699,Z3596⟩,⟨⟨(R Z829 u78 78),Z5352,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z6984 u104 104),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2941 121),Z3854⟩,⟨⟨(R u88 Z1229 88),(R Z5761 u36 36),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2336,(R Z7453 u104 104),Z2336,Z2336⟩,Z3192,(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1254,(R Z5871 u56 56),Z1254,Z1254⟩,⟨Z2382,Z7482,Z2382,Z2382⟩,Z3246⟩,⟨⟨(R u74 Z501 74),Z4668,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1514,Z6523,Z1514,Z1514⟩,(R u34 (R u18 Z2560 18) 34),Z3388⟩,⟨⟨(R u7 Z733 7),(R Z5018 u36 36),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6836,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2797,Z3649⟩,⟨⟨Z989,(R Z5490 u56 56),Z989,Z989⟩,⟨Z2117,Z7023,Z2117,Z2117⟩,(R u121 Z2980 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4472,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1380 91),Z6058,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,Z7721,Z2431,Z2431⟩,Z3276⟩,⟨⟨(R u91 Z555 91),Z4724,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1544,(R Z6622 u104 104),Z1544,Z1544⟩,Z2632,Z3470⟩,⟨⟨(R Z776 u71 71),(R (R Z5134 u56 56) u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 Z1885 37),Z6872,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850,Z3745⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5607,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z2222,(R Z7299 u104 104),Z2222,Z2222⟩,(R Z3099 u108 108),(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z192,Z4544,Z192,Z192⟩,⟨(R u27 Z1402 27),Z6091,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2447 44),Z7789,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3303⟩,⟨⟨Z628,(R Z4771 u8 8),Z628,Z628⟩,⟨(R u91 Z1580 91),Z6722,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2683,Z3564⟩,⟨⟨Z811,Z5216,Z811,Z811⟩,⟨(R u101 Z1939 101),Z6930,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u88 Z2903 88),Z3810⟩,⟨⟨(R u88 Z1137 88),(R Z5710 u36 36),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z2291 37),(R Z7375 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3149 121),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4596,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R Z1494 u85 85),(R Z6318 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7817 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3339⟩,⟨⟨Z675,(R Z4843 u8 8),Z675,Z675⟩,⟨Z1642,Z6777,Z1642,Z1642⟩,(R u37 Z2714 37),Z3613⟩,⟨⟨(R u18 Z896 18),(R Z5404 u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 Z1998 101),Z6990,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2945 121),Z3864⟩,⟨⟨(R u88 Z1235 88),(R (R Z5775 u36 36) u56 56),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2348,Z7458,Z2348,Z2348⟩,Z3200,Z4264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22229 ok22229)
