import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38809 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244331) (lf 8707754990291166740488) (lf 155655)) (node (lf 1384489) (lf 1116985075893731368) (lf 1153030364848586822) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1116998270368809024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639781) (lf 1080969475765305396) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155211) (lf 3342685) (lf 8117459182130410602508) (lf 1155211)) (node (lf 3288719375) (lf 1008913531397734458) (lf 3288719375) (lf 3288719375)) (node (lf 134155184283858) (lf 6862945485923151052828) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 1112466082901360648) (lf 1728691) (lf 1728691))) (node (node (lf 204823) (lf 116561319952468) (lf 999920069864292366) (lf 204823)) (node (lf 93696104730989123072213014) (lf 1008923973604081750) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 8412490003615593103390) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 130853897093134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122058542669974) (lf 1008913529384468508) (lf 9445624768634053771300) (lf 122058542669974)) (node (lf 68723570810909) (lf 1035913685866692636) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913024035) (lf 9150368781461153497132) (lf 6913024035) (lf 6913024035)) (node (lf 141304224555201) (lf 140754065293392) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3506487) (lf 9445795890026731372552) (lf 1335443)) (node (lf 6789194545579406164104) (lf 1035935128222482476) (lf 1071978764487606352) (lf 6789194545579406164104)) (node (lf 1695883) (lf 1117015862554853472) (lf 1695883) (lf 1695883)) (node (lf 9298240007367613317292) (lf 1080981571198697536) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046286980775231620) (lf 3211631) (lf 9445732841830971326476) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 1008911878976176192) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 7084333436405832597532) (lf 14430150857) (lf 14430150857)) (node (lf 16980549861) (lf 98415686041612) (lf 16980549861) (lf 16980549861))) (node (node (lf 6862900449933387776138) (lf 711652313336627224) (lf 8707601877799440515098) (lf 6862900449933387776138)) (node (lf 1515577) (lf 1117015865977405536) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 1144046257351671838) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 98417297195044) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536032792) (lf 810734803673841694) (lf 990888681219260464) (lf 1297089473536032792)) (node (lf 12953575599) (lf 783718703803252776) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 8265006130714777223212) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293443) (lf 9445363544462503018504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 7305604284502109274124) (lf 4765048839)) (node (lf 3288703013) (lf 1135014320159031342) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 6862891440528599253016) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 1035953272043389028) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221203) (lf 3187075) (lf 90165322481678) (lf 221203)) (node (lf 106114751766697) (lf 117661167083606) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101141145) (lf 1080969474154692636) (lf 15101141145) (lf 15101141145)) (node (lf 8658034745) (lf 990868890009886732) (lf 8658034745) (lf 8658034745))) (node (node (lf 237581) (lf 963877532842246168) (lf 1153006175592611866) (lf 237581)) (node (lf 16711688377) (lf 1117019164512288870) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 8412499016312405999656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9445881518900173848766) (lf 1153019922709741616) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773348927599102173218) (lf 1035914785042776094) (lf 8191345257408394657840) (lf 10773348927599102173218)) (node (lf 8657575993) (lf 1026915282704957484) (lf 8657575993) (lf 8657575993)) (node (lf 1108016365720846534) (lf 8486511174787770613804) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326221) (lf 693629114774667272) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001325703) (lf 3244369) (lf 792710504258076684) (lf 92919001325703)) (node (lf 33538124849165) (lf 1035935128759353396) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 9297996766251510611992) (lf 6107603027) (lf 6107603027)) (node (lf 140753663541424) (lf 1080990369439334496) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1237015) (lf 85771571781660) (lf 120952453562382) (lf 1237015)) (node (lf 483379) (lf 963886877818667092) (lf 483379) (lf 483379)) (node (lf 104576584825608357357961242) (lf 1080989265364287516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 98418102239246) (lf 16980599003) (lf 16980599003))) (node (node (lf 14765236364) (lf 756690508633669660) (lf 8117360116132747804708) (lf 14765236364)) (node (lf 35738222026781) (lf 702645114417414168) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 1144024267790204968) (lf 6510338141) (lf 6510338141)) (node (lf 14167680481138641207360) (lf 1112511167039520838) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8412526040113757855906) (lf 878304193193394216) (lf 129749620490300) (lf 8412526040113757855906)) (node (lf 2654308) (lf 864790094165835828) (lf 2654308) (lf 2654308)) (node (lf 1007723) (lf 8265006131814288850990) (lf 1007723) (lf 1007723)) (node (lf 3244315) (lf 7305703361494888349704) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 999873890375827464) (lf 1106053)) (node (lf 31338833158153) (lf 1144006673658003496) (lf 9445723866517553774662) (lf 31338833158153)) (node (lf 745551) (lf 125357748519012) (lf 745551) (lf 745551)) (node (lf 139104396091597) (lf 1144024268595511348) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17985536013) (lf 3318163) (lf 9445624755439914237964) (lf 17985536013)) (node (lf 7449468943) (lf 1116994971498381370) (lf 7449468943) (lf 7449468943)) (node (lf 12618104419007622332438) (lf 8486258964412544385052) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 806241099449761800) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 125353990381668) (lf 1062971565098647566) (lf 12416393353)) (node (lf 1515671) (lf 1035945571368353878) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 6862999530218191224862) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 98416625942554) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6509813789) (lf 131951865454620) (lf 1071946878650286116) (lf 6509813789)) (node (lf 95509714830349899516968988) (lf 1144000076923781148) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 7084360466799689891884) (lf 15504007331) (lf 15504007331)) (node (lf 141303419248833) (lf 1071978769118249054) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9463472261) (lf 3178813) (lf 792710503452491788) (lf 9463472261)) (node (lf 828759099802173576) (lf 1116999921515298860) (lf 1153052355081388112) (lf 828759099802173576)) (node (lf 1794187) (lf 131956697333860) (lf 1794187) (lf 1794187)) (node (lf 13503584176538450182222) (lf 9371954901322555981888) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1216014783430647814) (lf 3342703) (lf 738675003700232206) (lf 1216014783430647814)) (node (lf 11215908654132681343016) (lf 1035933476740448320) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950551) (lf 900818891990007836) (lf 16711950551) (lf 16711950551)) (node (lf 16443547829) (lf 1112473779751305228) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539877081226) (lf 774702708119928856) (lf 792718202181648410) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 1144037463741677664) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976408625308) (lf 6862963506918730334248) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747966) (lf 1112511164757819428) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11208532131) (lf 864777999202385950) (lf 1153018270220517424) (lf 11208532131)) (node (lf 12819325087) (lf 109962438246440) (lf 12819325087) (lf 12819325087)) (node (lf 134155788370084) (lf 9298023798844391161900) (lf 134155788370084) (lf 134155788370084)) (node (lf 3547567) (lf 74770817335304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 8707556834106585333772) (lf 13355901063)) (node (lf 4094009381) (lf 878307492533633076) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 7084306412609045069848) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 1144039663100477540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161240211) (lf 3416479) (lf 1071946878649925646) (lf 14161240211)) (node (lf 132503030833297) (lf 125357748478052) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008923978503880856) (lf 1026930676673052700) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018041) (lf 999897532962947084) (lf 17249018041) (lf 17249018041))) (node (node (lf 6241361933) (lf 1026927927625547800) (lf 9445624763136495632410) (lf 6241361933)) (node (lf 9150449853405299277976) (lf 136355549110392) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 1080962877890134056) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 12013142076) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 99517145063587) (lf 1116999920575774750) (lf 8707863098672456384560) (lf 99517145063587)) (node (lf 141300197695665) (lf 1144008873016803372) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 8486529189186280128556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260687) (lf 8781343808202534502408) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110510650499205) (lf 3359063) (lf 8191147079233580695564) (lf 110510650499205)) (node (lf 97318390243469) (lf 1116999922052169780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1144046256949018648) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 9298276029010826690656) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 92368641548328) (lf 140746078781454) (lf 5838725143)) (node (lf 1466515) (lf 1026937272601968724) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 9298194926834138529820) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 135802974158862) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080563215) (lf 878297595318222876) (lf 9445525689442251440164) (lf 2080563215)) (node (lf 68723570860085) (lf 864774701003046936) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 9371954888128416448552) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002305) (lf 1153057307581481030) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113757855876) (lf 109964250382376) (lf 1062970465587003452) (lf 8412526040113757855876)) (node (lf 1468229559387799623) (lf 1135006071808557108) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040943843) (lf 1035937877135769646) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 8707655911099364409352) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 8191345235418162102280) (lf 1597573)) (node (lf 3825541129) (lf 878304193461829676) (lf 8781713137456840015942) (lf 3825541129)) (node (lf 1695949) (lf 138551888052348) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 1008916280176803898) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293082253) (lf 3309929) (lf 1071933684510752780) (lf 95118293082253)) (node (lf 131404458762415) (lf 1144016569262653498) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134423) (lf 6641602571436743295004) (lf 14430134423) (lf 14430134423)) (node (lf 8389566517) (lf 98415418146824) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437539397651) (lf 16107724944) (lf 1153051255569743886) (lf 32437539397651)) (node (lf 1466519) (lf 1144031966183538774) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 8265006123018195828766) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 990890334647713818) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362313753) (lf 1134992877333479452) (lf 8781641061171104284708) (lf 4362313753)) (node (lf 8523358271) (lf 837756401773658142) (lf 8523358271) (lf 8523358271)) (node (lf 7315693667) (lf 1080962878158569516) (lf 7315693667) (lf 7315693667)) (node (lf 9482770506746634698944) (lf 6493884492663606050824) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 990868890009583628) (lf 1006706695)) (node (lf 7181131821) (lf 878307492130979886) (lf 8781713149551467921500) (lf 7181131821)) (node (lf 14832738445) (lf 131956831551590) (lf 14832738445) (lf 14832738445)) (node (lf 132507192090855) (lf 1144030867007455316) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 96766755176584) (lf 3506547) (lf 84667764260878) (lf 96766755176584)) (node (lf 1369129474381414440) (lf 1116998270033264704) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868569) (lf 900822190524940316) (lf 16711868569) (lf 16711868569)) (node (lf 1040503) (lf 76969840893964) (lf 1040503) (lf 1040503))) (node (node (lf 4093878299) (lf 878304192119652376) (lf 8781442897289941483546) (lf 4093878299)) (node (lf 8120639529) (lf 131956697751652) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 8412490009113151242280) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 135801497845808) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 954849991749959710) (lf 8707755012281399296048) (lf 1351717)) (node (lf 17114325151) (lf 131952670801960) (lf 17114325151) (lf 17114325151)) (node (lf 7449927779) (lf 131954818514988) (lf 7449927779) (lf 7449927779)) (node (lf 3227913) (lf 999873890375286792) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972293469052934) (lf 3342663) (lf 738667308729532428) (lf 1188972293469052934)) (node (lf 7315365933) (lf 954870335466537012) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 6420241640352802766872) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 136355549610104) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3557007385) (lf 3383707) (lf 96762392346638) (lf 3557007385)) (node (lf 132504104607889) (lf 16107765899) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 1135017067730141212) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1062926485860220940) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241624093) (lf 1116976279800709144) (lf 1071941381092147226) (lf 6241624093)) (node (lf 94905178124558541550665754) (lf 139654083993726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 8265006128515753967656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023611969) (lf 122057803939900) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413531813) (lf 1144021518340046878) (lf 9445804919216218685488) (lf 99517413531813)) (node (lf 140750441922736) (lf 109962840899630) (lf 140750441922736) (lf 140750441922736)) (node (lf 8120999977) (lf 1144046258291195948) (lf 8120999977) (lf 8120999977)) (node (lf 3195157) (lf 7305649318299359805448) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110512261177481) (lf 3539287) (lf 891789696731414540) (lf 110512261177481)) (node (lf 96768634421388) (lf 1144021519816441908) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043744303020015894674) (lf 6862900449926877265948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 1117024664285020260) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 107214061830190) (lf 1062958370958917646) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 131955623551060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 6862945487022662680606) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 135804450734094) (lf 2072701) (lf 2072701))) (node (node (lf 6375858207) (lf 878304192388087836) (lf 999889283538452516) (lf 6375858207)) (node (lf 35738221977645) (lf 810733704497758236) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 1144046258022760488) (lf 15101321437) (lf 15101321437)) (node (lf 141304358904033) (lf 135804450734160) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745435815) (lf 963877533915988008) (lf 1071978764487606332) (lf 11745435815)) (node (lf 118211393167559) (lf 1026922979286351930) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930565189677) (lf 1144024268192858158) (lf 59930565189677) (lf 59930565189677)) (node (lf 3326241) (lf 74772159889416) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 8707863076682223829000) (lf 1597575)) (node (lf 101716705222821) (lf 1008900883859898412) (lf 1062970465587003472) (lf 101716705222821)) (node (lf 1679499) (lf 1008923973939626070) (lf 1679499) (lf 1679499)) (node (lf 9298240007368016167084) (lf 1008916280579457088) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6346382602072256233604) (lf 3260781) (lf 8781641047976964751372) (lf 6346382602072256233604)) (node (lf 130854635831471) (lf 954868683447631936) (lf 130854635831471) (lf 130854635831471)) (node (lf 122609976631495) (lf 8264916049926136627228) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 1152996279987888136) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404369013426366930962) (lf 138551552508028) (lf 7305649328194964455450) (lf 10404369013426366930962)) (node (lf 1368215) (lf 1035951072684589152) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 1117002669354844190) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 1153019921233346586) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1297071879068287000) (lf 756691608145297438) (lf 9445732855025110859812) (lf 1297071879068287000)) (node (lf 4228243487) (lf 1008893187614048286) (lf 4228243487) (lf 4228243487)) (node (lf 827429) (lf 8264979109117012951084) (lf 827429) (lf 827429)) (node (lf 3195139) (lf 8117197971152999383048) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1152998479010840588) (lf 1543626759)) (node (lf 1342130966965370924) (lf 1026927929101942830) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 1135043455203901560) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 131956429357152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11812348040) (lf 3408249) (lf 1153006175592333326) (lf 11812348040)) (node (lf 132503030849705) (lf 1144019867797536832) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711852233) (lf 900825489059872796) (lf 16711852233) (lf 16711852233)) (node (lf 2089207) (lf 891811141905858572) (lf 2089207) (lf 2089207))) (node (node (lf 6241361947) (lf 109964250251288) (lf 990876586591354906) (lf 6241361947)) (node (lf 12416622745) (lf 1135032463510175844) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 6862972514117985091624) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140203773386943) (lf 1062946276330856496) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 1008893187278503966) (lf 999895880608383024) (lf 55528894308389)) (node (lf 4362575921) (lf 810742500590780460) (lf 4362575921) (lf 4362575921)) (node (lf 6912794663) (lf 9298113870836938735660) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 6051225685288554807304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145138219417609) (lf 3293515) (lf 8191093036038052151308) (lf 145138219417609)) (node (lf 59926672416805) (lf 1008913530995081268) (lf 59926672416805) (lf 59926672416805)) (node (lf 184724396580942) (lf 6862999526919656341528) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363505) (lf 1144052857240010876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243022086335823890) (lf 3211649) (lf 1071953475719790606) (lf 1243022086335823890)) (node (lf 8855301943827497320592) (lf 138551888011388) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255168603) (lf 8412724189696705167388) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 84665818103822) (lf 8523833403) (lf 8523833403))) (node (node (lf 120956816408716) (lf 1143997877564981272) (lf 8707863086577828479002) (lf 120956816408716)) (node (lf 137451504287898) (lf 1144050654123114616) (lf 137451504287898) (lf 137451504287898)) (node (lf 9371950412022486253726) (lf 1035937876733116456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 108863664291910) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125905424130181) (lf 878297596123529256) (lf 1071965570347876412) (lf 125905424130181)) (node (lf 1728707) (lf 1116988374764159022) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 7084360467899201519662) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 8707601867903835865096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454313395251101828) (lf 3178845) (lf 1062926485121630220) (lf 7379454313395251101828)) (node (lf 129753983254668) (lf 109964250529850) (lf 129753983254668) (lf 129753983254668)) (node (lf 761941) (lf 8412426952121298173980) (lf 761941) (lf 761941)) (node (lf 2056403) (lf 1144050660901109880) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 105562781081664) (lf 122052099571726) (lf 14429708439)) (node (lf 1098979476296319140) (lf 1135023663659057236) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 7084324430306089467934) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889361469) (lf 135804584968206) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 104464276209814) (lf 109964250284060) (lf 8117459195324550135844) (lf 104464276209814)) (node (lf 68723839311917) (lf 954848892573876252) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668572) (lf 900815594528817196) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751841) (lf 135805524607056) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745419399) (lf 1026927928699289640) (lf 990900775847329862) (lf 11745419399)) (node (lf 127008023109831) (lf 1008911879311720512) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517228) (lf 8264979113515059462196) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3309861) (lf 1071931485487333384) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286727) (lf 3260715) (lf 8781541966586139164680) (lf 286727)) (node (lf 2751782921) (lf 1116999921246863400) (lf 8191345269503022563398) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 1135012668878323776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 9298023803242437673012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269899) (lf 3162463) (lf 8191246158425383026700) (lf 1269899)) (node (lf 7449485359) (lf 1026922978950807610) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 900812294920142876) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 98415417606152) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 204809) (lf 117660831580246) (lf 1062970465587003406) (lf 204809)) (node (lf 1515699) (lf 1008923977362178134) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 9297933719155262193694) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 140749501890574) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581552459926) (lf 1026906486276390940) (lf 990882084149657636) (lf 999903581552459926)) (node (lf 68723570745373) (lf 131951865495580) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 9297942734051098345516) (lf 15504023779) (lf 15504023779)) (node (lf 141303956250849) (lf 999920075568562268) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597587) (lf 3522871) (lf 9445804897225986129928) (lf 1597587)) (node (lf 828759099802173604) (lf 131952939196460) (lf 1153043558988234832) (lf 828759099802173604)) (node (lf 1794243) (lf 1135030261064368224) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 1080987068756918336) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 3244399) (lf 8781713105571002810380) (lf 43433863667727)) (node (lf 35737416622125) (lf 1008913531800387648) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868629) (lf 900815593455075356) (lf 16711868629) (lf 16711868629)) (node (lf 16980549845) (lf 76973800013836) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043492070650799079562) (lf 878288798956634136) (lf 8781388854094412939290) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 1135030260728823904) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 9372080983420424912926) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023825007) (lf 135800692539428) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1335331) (lf 878300893987373086) (lf 999895880608219184) (lf 1335331)) (node (lf 12953575583) (lf 810740301567524904) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156770) (lf 8486367059599694495788) (lf 134156258156770) (lf 134156258156770)) (node (lf 3318163) (lf 693629111150690312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 693631313797922828) (lf 10134560903)) (node (lf 4094042157) (lf 1144009972192886830) (lf 4094042157) (lf 4094042157)) (node (lf 7449731143) (lf 7084252369413516525592) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 131956697792612) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 3219847) (lf 990882084149297166) (lf 1812127763)) (node (lf 132503030833321) (lf 117661167542358) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950489) (lf 9298023790048298139676) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515448) (lf 990890333708189708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 499741) (lf 1008889888743620632) (lf 891797393983979546) (lf 499741)) (node (lf 12416524441) (lf 1135033559263707238) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 8486285992607378423848) (lf 140202833862875) (lf 140202833862875)) (node (lf 9408965512754617893054) (lf 1153018270221000752) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348927599370608674) (lf 131951999672350) (lf 8707854091473201627184) (lf 10773348927599370608674)) (node (lf 8657575985) (lf 131952939237420) (lf 8657575985) (lf 8657575985)) (node (lf 1108016365720846502) (lf 1080987067414741036) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162383) (lf 8117261021547782684680) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187370119) (lf 3260753) (lf 7305703363693911605260) (lf 110511187370119)) (node (lf 59927477723173) (lf 131953476067380) (lf 59927477723173) (lf 59927477723173)) (node (lf 5704933395) (lf 8265006119719660945432) (lf 5704933395) (lf 5704933395)) (node (lf 140753663525040) (lf 1117024664016584800) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 2080579607) (lf 107212853870620) (lf 122052099407886) (lf 2080579607)) (node (lf 1482931) (lf 963886881576763476) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 9150611967044938924060) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 135801497583630) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302559) (lf 878294296783290396) (lf 8191147092427720228900) (lf 1302559)) (node (lf 68723839311931) (lf 774702708455473176) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 1080980470076440616) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002361) (lf 1062958375723958342) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412490009117514285188) (lf 864783496760524840) (lf 130849266335804) (lf 8412490009117514285188)) (node (lf 21744091220) (lf 109963243552820) (lf 21744091220) (lf 21744091220)) (node (lf 16040960235) (lf 1080969475362652206) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 792708306576998408) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1062924286098538504) (lf 1138821)) (node (lf 2751766537) (lf 1144021519011135528) (lf 8707863110767084290118) (lf 2751766537)) (node (lf 876623) (lf 126457260146790) (lf 876623) (lf 876623)) (node (lf 139104396091565) (lf 8265006138411358617658) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147337511141389) (lf 3342687) (lf 990868890010124300) (lf 147337511141389)) (node (lf 61027123585039) (lf 1116999922454822970) (lf 61027123585039) (lf 61027123585039)) (node (lf 12618104422856248573974) (lf 1080956280014962716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131061) (lf 74770817638408) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165338640520) (lf 125357412974692) (lf 1071978764487606286) (lf 101165338640520)) (node (lf 2023609) (lf 131955757768790) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 900822190659158046) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 891811142845382682) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362330137) (lf 131954482839580) (lf 1153011673150914596) (lf 4362330137)) (node (lf 1564735) (lf 756691608480841758) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 900818893063749676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506747171700960) (lf 630578715562180616) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 76969840590860) (lf 11074084997)) (node (lf 828759099802157192) (lf 1135014320024813612) (lf 8707863122861712195676) (lf 828759099802157192)) (node (lf 1925259) (lf 1117018061578109028) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 1117024661869101120) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014783430770703) (lf 3359091) (lf 792718200033984526) (lf 1216014783430770703)) (node (lf 1369121227842879528) (lf 1035935129564659776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255833) (lf 8264952078723155656732) (lf 15101255833) (lf 15101255833)) (node (lf 16443416757) (lf 738667308125552652) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 783709907374686232) (lf 8117360110635189665818) (lf 1286173)) (node (lf 4362543129) (lf 1035953267949748324) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 7084324435803647606824) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 98418102337584) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235063971) (lf 878307491057238046) (lf 891809488611885104) (lf 15235063971)) (node (lf 17114325179) (lf 1008898685172187176) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 9371810775139363586092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 891787497707782152) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 8781343810401557757964) (lf 13356032135)) (node (lf 3020201997) (lf 109963243511860) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 8486258962213521129496) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 131956832010342) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 945853788618670227) (lf 3441021) (lf 1153011673150554126) (lf 945853788618670227)) (node (lf 106114751733905) (lf 125357748936804) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867253227672) (lf 1035937875927810076) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153058410315284664) (lf 1112511163147206668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241624093) (lf 1035911486507892760) (lf 990876586591518746) (lf 6241624093)) (node (lf 1531963) (lf 136355549569144) (lf 1531963) (lf 1531963)) (node (lf 122609976598687) (lf 900822191330246696) (lf 122609976598687) (lf 122609976598687)) (node (lf 70927023841345) (lf 7986610236) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130211) (lf 1134993976845107230) (lf 8781650074967428808752) (lf 125905424130211)) (node (lf 106115624272048) (lf 810743600102408238) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121016421) (lf 9150611975841031946284) (lf 8121016421) (lf 8121016421)) (node (lf 3293455) (lf 9445426594857286320136) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3408215) (lf 8707655913298387664908) (lf 92919001325701)) (node (lf 130304007577765) (lf 1135006071473012788) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 6346391615862070296604) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 9372063005305799114848) (lf 2056437) (lf 2056437))) (node (node (lf 84023517438318590189256710) (lf 107213659177000) (lf 108857020432398) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1026937276360065108) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 1117024659453181980) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 12013142030) (lf 16846250171) (lf 16846250171))) (node (node (lf 6375596055) (lf 810733704162213916) (lf 891802890870947876) (lf 6375596055)) (node (lf 33539064438813) (lf 711654512695427100) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 1080989266169593896) (lf 6510321745) (lf 6510321745)) (node (lf 141304358969585) (lf 120952453726259) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 3154452519) (lf 954855489308098600) (lf 1071977664975962172) (lf 3154452519)) (node (lf 1468220762757849094) (lf 864793392700719162) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16846282987) (lf 131954818531374) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 8781442887394336833544) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 8707854069482969071624) (lf 1138823)) (node (lf 97318121824421) (lf 864785695783780396) (lf 9445795924111591833670) (lf 97318121824421)) (node (lf 1679555) (lf 139651399680126) (lf 1679555) (lf 1679555)) (node (lf 130307497500845) (lf 1026930678686318650) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479126669) (lf 3178861) (lf 1152998479011381260) (lf 112710479126669)) (node (lf 104465417232550) (lf 1144021520219095098) (lf 104465417232550) (lf 104465417232550)) (node (lf 14967038151) (lf 6862963500321660567580) (lf 14967038151) (lf 14967038151)) (node (lf 7852564565) (lf 135798813491208) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404224882845128286226) (lf 136349106659448) (lf 1153052355081388046) (lf 10404224882845128286226)) (node (lf 1564839) (lf 1026943869671735392) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 1080969474288910366) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 999897533902471194) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509797401) (lf 1135014318951071772) (lf 9445723847825856102436) (lf 6509797401)) (node (lf 4228341807) (lf 864777999537930270) (lf 4228341807) (lf 4228341807)) (node (lf 893029) (lf 9297969755648862617644) (lf 893029) (lf 893029)) (node (lf 9482770504547611443392) (lf 630578718649188360) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 999876089398542348) (lf 1543577607)) (node (lf 7181131823) (lf 109964250431534) (lf 9445795936206219739228) (lf 7181131823)) (node (lf 15906480269) (lf 136355549151352) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735787) (lf 1144031966519083094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731932296) (lf 3539315) (lf 999883785980035086) (lf 9731932296)) (node (lf 97318524526737) (lf 1116999922857476160) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101239497) (lf 8264979100320919928860) (lf 15101239497) (lf 15101239497)) (node (lf 974951) (lf 98415686418444) (lf 974951) (lf 974951))) (node (node (lf 6241361947) (lf 864774700667502616) (lf 9445525683944693301274) (lf 6241361947)) (node (lf 8120639513) (lf 1117018061242564708) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 8486276985408123666472) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887615) (lf 990890336124108848) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528088969251) (lf 954870333990141982) (lf 8781541988576371720240) (lf 55528088969251)) (node (lf 9371810785588751483038) (lf 1116985076229275688) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913024071) (lf 1117002670294368300) (lf 6913024071) (lf 6913024071)) (node (lf 3260681) (lf 1062924286097997832) (lf 3260681) (lf 3260681)))) (node (node (node (lf 145137145552902) (lf 3162443) (lf 7305649320498383061004) (lf 145137145552902)) (node (lf 7315234829) (lf 963869285632622644) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 6641602569237720039448) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 139654084493438) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704491033) (lf 3408255) (lf 990888681219162126) (lf 5704491033)) (node (lf 7084346957107568115856) (lf 16107765955) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 1144024266984898588) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 1071955127001006092) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 1153006175592775706) (lf 51131384569869)) (node (lf 104466155454618) (lf 139654084452478) (lf 104466155454618) (lf 104466155454618)) (node (lf 9371954918371161194654) (lf 9150449844055423057960) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590881) (lf 129754385449020) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 95119098552453) (lf 774711504212951080) (lf 108857020432444) (lf 95119098552453)) (node (lf 1153027620231119024) (lf 963865987433283630) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 197918938923048) (lf 9298276000423524368428) (lf 197918938923048) (lf 197918938923048)) (node (lf 3227925) (lf 738665111048454152) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261243017) (lf 3391835) (lf 76971183144972) (lf 110512261243017)) (node (lf 129754184655012) (lf 864793392365174842) (lf 129754184655012) (lf 129754184655012)) (node (lf 1744981) (lf 900806797361922076) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1117024664419237990) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 107214464483380) (lf 1071965570347876366) (lf 14429659287)) (node (lf 134702591025317) (lf 131955624009812) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846119067) (lf 900812295054360606) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607261) (lf 122052099334158) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 52228882915343) (lf 864776899690758172) (lf 1071946878650122276) (lf 52228882915343)) (node (lf 35738221977629) (lf 837755302262030364) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490653) (lf 6641611587432091074604) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904001) (lf 122057803939920) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503532199) (lf 1008898684836642856) (lf 1153043558988234812) (lf 15503532199)) (node (lf 127008023060679) (lf 131953878761530) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 1080989266572247086) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178789) (lf 990866690986704904) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 8781650052977196253192) (lf 1204363)) (node (lf 97318121808009) (lf 1026915282369413164) (lf 1071977664975962192) (lf 97318121808009)) (node (lf 1695939) (lf 1144031962760986710) (lf 1695939) (lf 1695939)) (node (lf 8855504637150434525356) (lf 131954818678848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7526974222789667537028) (lf 3309933) (lf 9445723834631716569100) (lf 7526974222789667537028)) (node (lf 1071961176731410598) (lf 954870336271843392) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976533143) (lf 8486276978811053899804) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 1153019920025387016) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426501148690) (lf 139647641542782) (lf 738675006653104154) (lf 10404369013426501148690)) (node (lf 2023591) (lf 131956428857440) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 1144024267119116318) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606910172) (lf 1112485875990003748) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1297089471254331416) (lf 878294296917508126) (lf 9445795905419894161444) (lf 1297089471254331416)) (node (lf 8523341871) (lf 1026907586123563038) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1080966176693501996) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 8190984947447971807240) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 6051225687487578062860) (lf 2617368583)) (node (lf 1342130966965354530) (lf 1035923581135798318) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 1144050654458658936) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 1117015866312949856) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96766755176584) (lf 3424633) (lf 792723697592205326) (lf 96766755176584)) (node (lf 106114751783057) (lf 1144021520621748288) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295834777) (lf 8265006121918684200988) (lf 14295834777) (lf 14295834777)) (node (lf 2023655) (lf 1112497969007476748) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 954846693215076376) (lf 999883785980313626) (lf 33537051025421)) (node (lf 16711622837) (lf 1144039659006836836) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 900815594260381736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106334) (lf 1062947930162167856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 1008913529518686238) (lf 1062946276331094064) (lf 55528894341157)) (node (lf 70922862567473) (lf 837764098355052588) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563297027211302) (lf 8265105209906579554348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244301) (lf 6493947543058389352456) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432583) (lf 3342667) (lf 8707601870102859120652) (lf 84122371432583)) (node (lf 33538393350157) (lf 1026919680415924276) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 900818891721572376) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347121) (lf 8412724220483030745172) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1243039678521868306) (lf 3309953) (lf 1153018270220419086) (lf 1243039678521868306)) (node (lf 8855301943827363070096) (lf 138551888470140) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087579) (lf 9150593952646429409308) (lf 6376087579) (lf 6376087579)) (node (lf 8255135803) (lf 98416625664014) (lf 8255135803) (lf 8255135803))) (node (node (lf 14765236378) (lf 1144021517937393688) (lf 8781650062872800903194) (lf 14765236378)) (node (lf 1126004372998078618) (lf 1144050657881211000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 131954818482216) (lf 1843297) (lf 1843297)) (node (lf 14167680482238421467232) (lf 135802974240838) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 125906229502117) (lf 810740301231980584) (lf 1153030364848504892) (lf 125906229502117)) (node (lf 1859779) (lf 1135002773273673774) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 900818893197967406) (lf 893035) (lf 893035)) (node (lf 3227927) (lf 8781388844198808289288) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7379454317793297612932) (lf 3195229) (lf 1071933684510588940) (lf 7379454317793297612932)) (node (lf 1433647) (lf 963872584167505978) (lf 1433647) (lf 1433647)) (node (lf 958549) (lf 9371657643955939688476) (lf 958549) (lf 958549)) (node (lf 2056371) (lf 1144052859924365436) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 107215269789760) (lf 129749620490254) (lf 14429642887)) (node (lf 134152566751396) (lf 1135023667417153620) (lf 134152566751396) (lf 134152566751396)) (node (lf 68725987057749) (lf 900814494077648926) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 129749620252686) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122056462254230) (lf 954848892238331932) (lf 8191246171619522560036) (lf 122056462254230)) (node (lf 68723839311901) (lf 963856091828633628) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 7822203208151649861676) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 130853897093200) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503581351) (lf 1035920282600914984) (lf 999907975236288582) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 1026926277821235264) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 1080966177230372916) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326245) (lf 1152996279987961864) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286739) (lf 3309867) (lf 9445624753240890982408) (lf 286739)) (node (lf 26940786647049) (lf 1134999474403246120) (lf 8707854103567829532742) (lf 26940786647049)) (node (lf 13490512009) (lf 1144019868133081152) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823949) (lf 9371810779537410097204) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3211615) (lf 8707754992490189996044) (lf 1155085)) (node (lf 61026184060943) (lf 1035930178205564986) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 8264898035527627112476) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 806229004821676040) (lf 2007157) (lf 2007157))) (node (node (lf 466969) (lf 123154967126112) (lf 1071977664975962126) (lf 466969)) (node (lf 1564857) (lf 1026938372113596502) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 9371720695450234617886) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792886373586534460) (lf 806234503587856410) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080612377) (lf 1026927927893983260) (lf 999889283538616356) (lf 2080612377)) (node (lf 95507501207548606221221916) (lf 1116978479159509020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 9371729710346070769708) (lf 15772459235) (lf 15772459235)) (node (lf 141303956250817) (lf 1062970470351863900) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597603) (lf 3391803) (lf 693631310173945868) (lf 1597603)) (node (lf 792726454291169416) (lf 131954482970668) (lf 1071986461069115472) (lf 792726454291169416)) (node (lf 1925315) (lf 1144037460319125600) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 9150593972437638709312) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1215997190170861574) (lf 3285391) (lf 9445795892225754628108) (lf 1215997190170861574)) (node (lf 35737416622121) (lf 1026926277485690944) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 6862999529118679597084) (lf 14430150809) (lf 14430150809)) (node (lf 16980549813) (lf 135799081385996) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539944263818) (lf 756688309610414104) (lf 792718200839471130) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 1135030264486920288) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811278492) (lf 6420241649148895789096) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023726687) (lf 990890335318802468) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 303139) (lf 837756401438113822) (lf 1062946276330930224) (lf 303139)) (node (lf 17114341567) (lf 837761899331797032) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 1080969475228434476) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3416479) (lf 738665108095483912) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 8117261023746805940236) (lf 11208302727)) (node (lf 3288702989) (lf 878304193998700596) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 900805697581842456) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452495) (lf 1117018065336205412) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 3375485) (lf 999889283538255886) (lf 10403111059)) (node (lf 106114751766673) (lf 123158725222496) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711753881) (lf 9371810766343270563868) (lf 16711753881) (lf 16711753881)) (node (lf 17249018101) (lf 990868891822161932) (lf 17249018101) (lf 17249018101))) (node (node (lf 761885) (lf 1008913529116033048) (lf 8707755000186771390490) (lf 761885)) (node (lf 16711622825) (lf 1135033563021803622) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 9150368779262130241576) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105473) (lf 108863664209980) (lf 2105473) (lf 2105473))) (node (node (lf 10773348927599370633253) (lf 131954482855966) (lf 8781641067768174051376) (lf 10773348927599370633253)) (node (lf 96718788228421268288241712) (lf 1116987275252531244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108012517094375590) (lf 9298167914032467279916) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211535) (lf 8191047997842755108872) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261111943) (lf 3293521) (lf 792710505600253964) (lf 110512261111943)) (node (lf 59926403915789) (lf 131954483036212) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 9371810764144247308312) (lf 6107619411) (lf 6107619411)) (node (lf 1007733) (lf 1135039062526099552) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 86871083409438) (lf 129749620326414) (lf 5838675991)) (node (lf 1532083) (lf 1008922874092453972) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 1080990364875931676) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 12012978190) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595983) (lf 774704907143184412) (lf 8707655926492527198244) (lf 2080595983)) (node (lf 33539064504365) (lf 783709907710230552) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 1080987067146305576) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002353) (lf 1071965574978715718) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526037914533249156) (lf 878307491728326696) (lf 140746078945340) (lf 8412526037914533249156)) (node (lf 21744091220) (lf 1008905282241953844) (lf 21744091220) (lf 21744091220)) (node (lf 15906726115) (lf 1008916279371497518) (lf 15906726115) (lf 15906726115)) (node (lf 3293467) (lf 8117360100739585015816) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1071931485487497224) (lf 1204357)) (node (lf 3825606697) (lf 878297596391964716) (lf 8781650087062056714310) (lf 3825606697)) (node (lf 876635) (lf 16107765904) (lf 876635) (lf 876635)) (node (lf 132507057627309) (lf 1080969476167958586) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 147337511141389) (lf 3514795) (lf 999876089399083020) (lf 147337511141389)) (node (lf 91277957943850287122137102) (lf 1135009370007896122) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967038163) (lf 9150341751067296202780) (lf 14967038163) (lf 14967038163)) (node (lf 8389566565) (lf 98415417982984) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 126456924602470) (lf 1153043558988234766) (lf 1269787)) (node (lf 1564851) (lf 1135024763170685014) (lf 1564851) (lf 1564851)) (node (lf 139103322218715) (lf 9371783745845017919518) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 1112497969947000858) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813785) (lf 1116978478823964700) (lf 8191345250811324891172) (lf 6509813785)) (node (lf 4362592315) (lf 774706006990356510) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 8264952087519248678956) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700928) (lf 5682227753418909384712) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 891789696731037708) (lf 11074117765)) (node (lf 3959808045) (lf 1144008872681259052) (lf 8781650099156684619868) (lf 3959808045)) (node (lf 8634058124478226382986) (lf 1135032460087623780) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538449985582) (lf 1135039060378615872) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961593105864873598982) (lf 3391859) (lf 84666422083598) (lf 9961593105864873598982)) (node (lf 1369129474381430828) (lf 131954281373760) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868617) (lf 1080962877084827676) (lf 16711868617) (lf 16711868617)) (node (lf 9298276040562678857908) (lf 738667312688955404) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237595) (lf 810731505138958360) (lf 8191147086930162090010) (lf 237595)) (node (lf 8120705081) (lf 1035953271707844708) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 900814494748737576) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 891811144321777712) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235080355) (lf 109961767116830) (lf 8117459201921619902512) (lf 15235080355)) (node (lf 12819226783) (lf 1026913083681701928) (lf 12819226783) (lf 12819226783)) (node (lf 134156258156708) (lf 1008916279237279788) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178761) (lf 74772159512584) (lf 3178761) (lf 3178761)))) (node (node (node (lf 891803995751907463) (lf 3227975) (lf 9445426597056309575692) (lf 891803995751907463)) (node (lf 7315234853) (lf 109964250480692) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 9150341748868272947224) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 1117019164847833190) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3556974611) (lf 3539325) (lf 96761050169358) (lf 3556974611)) (node (lf 132504104607913) (lf 126457260105830) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253129368) (lf 131954818383900) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 1062926485121556492) (lf 2056315) (lf 2056315))) (node (node (lf 4093878285) (lf 131951597019160) (lf 999883785980477466) (lf 4093878285)) (node (lf 4094124059) (lf 138554572365948) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 8412553059507934543912) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 16576544828) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517413499043) (lf 1135014319085289502) (lf 9445732861622180626480) (lf 99517413499043)) (node (lf 1153027620231119024) (lf 837765197866680366) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040425) (lf 9150620983040286703660) (lf 6913040425) (lf 6913040425)) (node (lf 3326223) (lf 6493992579054663139336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 8781442889593360089100) (lf 92919001391241)) (node (lf 130304007577741) (lf 1135014320561684532) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 6420178592157042720796) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 9372081019704308629600) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 94567664803884) (lf 990900775847247886) (lf 10268893331)) (node (lf 4094107701) (lf 1035944471856726100) (lf 4094107701) (lf 4094107701)) (node (lf 16846151899) (lf 1144046257217454108) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 16576544782) (lf 16846119099) (lf 16846119099))) (node (node (lf 4228112399) (lf 878300893853155356) (lf 90165322678308) (lf 4228112399)) (node (lf 68723570860077) (lf 756690508969213980) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 1080990365681238056) (lf 8657838173) (lf 8657838173)) (node (lf 141304358969569) (lf 120958292295760) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6912548903) (lf 954870334661230632) (lf 1153042459476590652) (lf 6912548903)) (node (lf 1468229558850871302) (lf 109963646206010) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1126030764565946594) (lf 1117002670428586030) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244321) (lf 9445525674049088651272) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 8781641045777941495816) (lf 1204359)) (node (lf 92919941079177) (lf 878307491996762156) (lf 9445804931310846591046) (lf 92919941079177)) (node (lf 1794253) (lf 1008922874427998292) (lf 1794253) (lf 1794253)) (node (lf 139104127393965) (lf 1117002671233892410) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552868493) (lf 3195245) (lf 8191345237617185357836) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 109964048818240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038103) (lf 7084324429206577840156) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 990890333439754248) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404368998033204142098) (lf 136352529252472) (lf 6493992588950267789338) (lf 10404368998033204142098)) (node (lf 1564823) (lf 1026943873429831776) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 1026930676807270430) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 1062947928685772826) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092317) (lf 1144000076588236828) (lf 8707863092075386617892) (lf 6510092317)) (node (lf 4228341791) (lf 109961767157790) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 7084387488397454164012) (lf 7315693605) (lf 7315693605)) (node (lf 9482761497348356702400) (lf 7305541231908302716936) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 1062926485121253388) (lf 2617319431)) (node (lf 1342104577880981538) (lf 1008901983371526190) (lf 9445795937305731367006) (lf 1342104577880981538)) (node (lf 129757137707148) (lf 138554572406908) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735783) (lf 1026943873765376096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96766755176584) (lf 3252619) (lf 1062934181702746126) (lf 96766755176584)) (node (lf 106114751783081) (lf 1135012668542779456) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950549) (lf 8486340029205837201436) (lf 16711950549) (lf 16711950549)) (node (lf 974935) (lf 76973800390668) (lf 974935) (lf 974935))) (node (node (lf 1946378253) (lf 878307490654584856) (lf 891797393312808986) (lf 1946378253)) (node (lf 12953526453) (lf 1117018065000661092) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 1080958479843557416) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358756543) (lf 999895880608145456) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 29140078370853) (lf 963857191004717086) (lf 9445624775231123537968) (lf 29140078370853)) (node (lf 1581121) (lf 1134999474738790440) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 1144024268058640428) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 1071931485486956552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 145138219294726) (lf 3195211) (lf 738667310071709708) (lf 145138219294726)) (node (lf 33538393350181) (lf 963877534721294388) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 6862963498122637312024) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 1135043458961997944) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5704687641) (lf 3441023) (lf 999895880608120846) (lf 5704687641)) (node (lf 8855301943827497320616) (lf 136352864755832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869851) (lf 8265105201110486532124) (lf 6241869851) (lf 6241869851)) (node (lf 8523833451) (lf 1112519959240359948) (lf 8523833451) (lf 8523833451))) (node (node (lf 121506572230797) (lf 1134990678310223896) (lf 8191345245313766752282) (lf 121506572230797)) (node (lf 137451705688242) (lf 1135043454868357240) (lf 137451705688242) (lf 137451705688242)) (node (lf 9371954918371161129118) (lf 9371810772940340330536) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590849) (lf 140749501890620) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905692598437) (lf 878296496611885096) (lf 990900775847247932) (lf 125905692598437)) (node (lf 140750441873584) (lf 1008901983707070510) (lf 140750441873584) (lf 140750441873584)) (node (lf 197920146898984) (lf 9372062976718496792620) (lf 197920146898984) (lf 197920146898984)) (node (lf 3277077) (lf 8117306057544056471560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 6198790635083801870468) (lf 3440987) (lf 990868890009960460) (lf 6198790635083801870468)) (node (lf 1062946280693858444) (lf 878307492936286266) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241820755) (lf 7895918118056491204636) (lf 6241820755) (lf 6241820755)) (node (lf 2023603) (lf 1144046262183510118) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 102264246198330) (lf 1153030364848504846) (lf 10671546515)) (node (lf 101167217918116) (lf 1117009265149542484) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224371956933029675162) (lf 6420241643651337650206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 122057803939854) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606218076311) (lf 878307490923020316) (lf 1153011673150750756) (lf 122606218076311)) (node (lf 68723839311925) (lf 864776900026302492) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821471) (lf 6862972516317008347180) (lf 17248821471) (lf 17248821471)) (node (lf 141304358772929) (lf 135804584968272) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745419427) (lf 1008913530189774888) (lf 1153051255569743932) (lf 11745419427)) (node (lf 118210990497927) (lf 1135009370343440442) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441399517284) (lf 1144046258425413678) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195173) (lf 999873890375663624) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 9445732839631948070920) (lf 1335435)) (node (lf 101716168319113) (lf 1026927928967725100) (lf 1153042459476590672) (lf 101716168319113)) (node (lf 1794255) (lf 1026943870007279712) (lf 1794255) (lf 1794255)) (node (lf 9298240007368015970476) (lf 1144024269400817728) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7527046280383705464964) (lf 3342701) (lf 8707863078881247084556) (lf 7527046280383705464964)) (node (lf 130854635823270) (lf 963875882702389312) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798001593970114710) (lf 9150359765465805717532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 1152996279988445192) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 139651064135806) (lf 8117306067439661121562) (lf 87421711769747)) (node (lf 2023575) (lf 131956429316192) (lf 2023575) (lf 2023575)) (node (lf 139103053652125) (lf 9371954882630858309662) (lf 139103053652125) (lf 139103053652125)) (node (lf 1139548161054703836) (lf 98417297031204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089473536049180) (lf 783713205909569566) (lf 891809487940714544) (lf 1297089473536049180)) (node (lf 8523341855) (lf 1144001176435408926) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 9297996777246626889772) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 8707493781512778776584) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 6493947545257412608012) (lf 4764852231)) (node (lf 1342130966965370914) (lf 131953073414190) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 1144052853481914492) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 1135030264822464608) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 3449251) (lf 90163980304398) (lf 1204243)) (node (lf 132504104607919) (lf 116561655455828) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852185) (lf 8412580074508629049372) (lf 16711852185) (lf 16711852185)) (node (lf 2023639) (lf 98415686582284) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 954870333587488792) (lf 1062934181703024666) (lf 51129237069837)) (node (lf 12953526441) (lf 1144039662764933220) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 7822203205952626606120) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106302) (lf 1062946277069520944) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10773132750418941878306) (lf 1026907585788018718) (lf 1071953475720052784) (lf 10773132750418941878306)) (node (lf 8657575997) (lf 864785696119324716) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526599) (lf 9371909854331165917228) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 693629113432489992) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92918464454791) (lf 3178833) (lf 8781388846397831544844) (lf 92918464454791)) (node (lf 59927477755949) (lf 1026927929504596020) (lf 59927477755949) (lf 59927477755949)) (node (lf 22549364817) (lf 9297969744653746339864) (lf 22549364817) (lf 22549364817)) (node (lf 140753663541484) (lf 9298185950421209350228) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1243039680132513810) (lf 83572548526104) (lf 108856349261838) (lf 1243039680132513810)) (node (lf 1466419) (lf 139651399639166) (lf 1466419) (lf 1466419)) (node (lf 6107586587) (lf 9371954881531346681884) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 84670381506574) (lf 17114833147) (lf 17114833147))) (node (node (lf 120956816408716) (lf 711654512359882780) (lf 7305703376888051138596) (lf 120956816408716)) (node (lf 35738222026805) (lf 1144052853146370172) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 1117002670025932840) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680482238421270592) (lf 990900781685899334) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 125906229436549) (lf 878300894658461736) (lf 120952453726268) (lf 125906229436549)) (node (lf 21744091220) (lf 1144009972528431150) (lf 21744091220) (lf 21744091220)) (node (lf 909419) (lf 7084387489496965791790) (lf 909419) (lf 909419)) (node (lf 3162395) (lf 9445471630853560107016) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454317793767399558) (lf 3244381) (lf 1152998479011217420) (lf 7379454317793767399558)) (node (lf 3288719399) (lf 963877535123947578) (lf 3288719399) (lf 3288719399)) (node (lf 14832804051) (lf 6346436651858344083484) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 129754385539180) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 13422952587) (lf 130849266335758) (lf 7895918115861830975622)) (node (lf 466967) (lf 1144030862913814612) (lf 466967) (lf 466967)) (node (lf 53332555767837) (lf 7895981169550786134046) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 129754385448974) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581552459926) (lf 954870333855924252) (lf 8707755005684329529380) (lf 999903581552459926)) (node (lf 33538661785629) (lf 1008892088102420508) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181475939) (lf 8264925065921484406828) (lf 7181475939) (lf 7181475939)) (node (lf 141304224686305) (lf 135805658841168) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503515783) (lf 131952670761000) (lf 1062958370958999622) (lf 15503515783)) (node (lf 7896134315035445444742) (lf 1035933477075992640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441399468076) (lf 9297996781644673400884) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3162411) (lf 891787498379329544) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 141839281831942) (lf 3326251) (lf 990866690986868744) (lf 141839281831942)) (node (lf 3288670245) (lf 1135014319756378152) (lf 8781641079862801956934) (lf 3288670245)) (node (lf 13490503816) (lf 123158725263456) (lf 13490503816) (lf 13490503816)) (node (lf 132507057823917) (lf 1135017069340753972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17985404941) (lf 3277151) (lf 8781541968785162420236) (lf 17985404941)) (node (lf 4228243471) (lf 131953878720570) (lf 4228243471) (lf 4228243471)) (node (lf 12618104422856248672278) (lf 8412471988117571960860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 806234502379896840) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893321) (lf 123158389719136) (lf 1153042459476590606) (lf 10268893321)) (node (lf 1515687) (lf 1026938375871692886) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 6862972508620426952734) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 806241100657721370) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4362330141) (lf 1035913685531148316) (lf 1062939679261327396) (lf 4362330141)) (node (lf 95509714830349899919622172) (lf 1134992877669023772) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 6862999537914772619308) (lf 15772475619) (lf 15772475619)) (node (lf 141303956119745) (lf 1112518865097424988) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 738667307118739468) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 1116987274916986924) (lf 1153051255569743952) (lf 828755251310133384)) (node (lf 1925339) (lf 1035953268285292644) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 9298167925027583557696) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1216014782356905990) (lf 3309935) (lf 9445804899425009385484) (lf 1216014782356905990)) (node (lf 35737416605737) (lf 1026927930309902400) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255881) (lf 7084360458003596869660) (lf 15101255881) (lf 15101255881)) (node (lf 16443547861) (lf 806229005090111500) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 878294296514854936) (lf 7305703371390492999706) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 1144037459983581280) (lf 8120639541) (lf 8120639541)) (node (lf 9298154428528259072156) (lf 6641602578033813061672) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747998) (lf 1112510065246175268) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 811043) (lf 878304192522305566) (lf 1071953475719888944) (lf 811043)) (node (lf 12819325103) (lf 864783497096069160) (lf 12819325103) (lf 12819325103)) (node (lf 129757741858980) (lf 9150449846254446313516) (lf 129757741858980) (lf 129757741858980)) (node (lf 3514795) (lf 792708304429236232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8191048000041778364428) (lf 13355786375)) (node (lf 7315267629) (lf 864790093830291508) (lf 7315267629) (lf 7315267629)) (node (lf 7449862223) (lf 6420223625954293252120) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 1135032463845720164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 3391869) (lf 1062939679260966926) (lf 14161207443)) (node (lf 132504104607917) (lf 123158725681248) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227720) (lf 1008916278163537948) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114361) (lf 1112510063635562508) (lf 16712114361) (lf 16712114361))) (node (node (lf 4093878285) (lf 1026904287253135384) (lf 8781541976481743814682) (lf 4093878285)) (node (lf 16711622809) (lf 1144040758518464614) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 7084360464600666636328) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841401) (lf 5369200691) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 95119098552483) (lf 1116979578335592478) (lf 9445723854422925869104) (lf 95119098552483)) (node (lf 141300197744817) (lf 1135001673762045996) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720617126) (lf 9371954890327439704108) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244303) (lf 8707556831907562078216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 84122371432581) (lf 3342673) (lf 8117360102938608271372) (lf 84122371432581)) (node (lf 59927477723149) (lf 1116991672963498036) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 1144024266716463128) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 1144046261780856928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 107212988088350) (lf 130849266171918) (lf 5838659603)) (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 9150620974244193681436) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 108863664209934) (lf 17114816731) (lf 17114816731))) (node (node (lf 6375596059) (lf 878296495806578716) (lf 8781442902787499622436) (lf 6375596059)) (node (lf 33539064504349) (lf 837753103238774808) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 9298167911833444024360) (lf 8657838175) (lf 8657838175)) (node (lf 141304359002337) (lf 1153030368271532102) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113556504708) (lf 109962438205480) (lf 999920069864292412) (lf 8412526040113556504708)) (node (lf 1630279) (lf 131953476108340) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1026930677881012270) (lf 16846266603) (lf 16846266603)) (node (lf 3326235) (lf 8191147077034557440008) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1152996279988125704) (lf 1335429)) (node (lf 3288670217) (lf 878300894926897196) (lf 9445732873716808532038) (lf 3288670217)) (node (lf 181426532859982) (lf 136352864796792) (lf 181426532859982) (lf 181426532859982)) (node (lf 139104127590605) (lf 9298023806540972556346) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720901) (lf 3408231) (lf 1062926485121794060) (lf 86321394720901)) (node (lf 131403519221927) (lf 1135014320964337722) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134471) (lf 9297915703657241051164) (lf 14430134471) (lf 14430134471)) (node (lf 8389566549) (lf 74774777135112) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 16107307147) (lf 1071986461069115406) (lf 32437673631771)) (node (lf 1466535) (lf 1144031962425442390) (lf 1466535) (lf 1466535)) (node (lf 123709890977949) (lf 900825489194090526) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 98416626106394) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092319) (lf 1116999920441557020) (lf 8707854084876131860516) (lf 6510092319)) (node (lf 4362592287) (lf 783713206245113886) (lf 4362592287) (lf 4362592287)) (node (lf 827491) (lf 8412526040109193527340) (lf 827491) (lf 827491)) (node (lf 9482770506747171569856) (lf 6051162634893771505672) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1105927) (lf 3326269) (lf 76971182768140) (lf 1105927)) (node (lf 7181033517) (lf 837765197531136046) (lf 9445732885811436437596) (lf 7181033517)) (node (lf 15906611405) (lf 1144039659342381156) (lf 15906611405) (lf 15906611405)) (node (lf 110621361574202983892762670) (lf 1144046259633373248) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 97316510998665) (lf 3424627) (lf 891797393312530446) (lf 97316510998665)) (node (lf 1369129474381430824) (lf 131954483134528) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430052505) (lf 7084387479601361141788) (lf 14430052505) (lf 14430052505)) (node (lf 991351) (lf 806241099718197260) (lf 991351) (lf 991351))) (node (node (lf 1946378253) (lf 878300893584719896) (lf 8707655920994969059354) (lf 1946378253)) (node (lf 3825541145) (lf 131956697292900) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 8264916056523206393896) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985951) (lf 98418102501424) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1017911383462019235) (lf 109964250300446) (lf 8191246178216592326704) (lf 1017911383462019235)) (node (lf 17114325167) (lf 1035920282936459304) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1026930677746794540) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 990866690986328072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293511) (lf 6493992581253686394892) (lf 1122313)) (node (lf 4094009357) (lf 954862086377865268) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 9371702677753190219800) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 1144040762612105318) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704687635) (lf 3359103) (lf 891809487940616206) (lf 5704687635)) (node (lf 132503030800529) (lf 126457260564582) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867118911640) (lf 1117002669220626460) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 1062947927746248716) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361933) (lf 131954482806808) (lf 1062934181703188506) (lf 6241361933)) (node (lf 8254890043) (lf 138554572824700) (lf 8254890043) (lf 8254890043)) (node (lf 9371954918371161194702) (lf 9297996775047603634216) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808577) (lf 135804450734140) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436579) (lf 1144001176099864606) (lf 8781713125362212110384) (lf 125906229436579)) (node (lf 140750441922744) (lf 864786795630952494) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121016361) (lf 1117024660526923820) (lf 8121016361) (lf 8121016361)) (node (lf 3178773) (lf 738665109706276872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187435657) (lf 3490135) (lf 9445525676248111906828) (lf 110511187435657)) (node (lf 130303739076749) (lf 1144013270727770164) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 6641539521041959993372) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1080990369707769956) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 95667176431662) (lf 999907975236206606) (lf 10671562903)) (node (lf 4094074917) (lf 1035944475614822484) (lf 4094074917) (lf 4094074917)) (node (lf 14967070875) (lf 9298275991627431346204) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 120958292295694) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6375596047) (lf 837755301926486044) (lf 990882084149493796) (lf 6375596047)) (node (lf 68723570860061) (lf 774704907478728732) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 1117024660258488360) (lf 8657838161) (lf 8657838161)) (node (lf 141304358969537) (lf 120954265763920) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6912598055) (lf 963862688562855976) (lf 1062971565098647612) (lf 6912598055)) (node (lf 12027736550504854511622) (lf 1008908580776837178) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1941613) (lf 1135017068938100782) (lf 1941613) (lf 1941613)) (node (lf 3277089) (lf 891787497708158984) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 9445723832432693313544) (lf 1335431)) (node (lf 97318121824393) (lf 109964250415148) (lf 999920069864292432) (lf 97318121824393)) (node (lf 1925325) (lf 1135023663994601556) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167116) (lf 1144024268998164538) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552966797) (lf 3244397) (lf 8707854071681992327180) (lf 112711552966797)) (node (lf 130853696299174) (lf 109964250579008) (lf 130853696299174) (lf 130853696299174)) (node (lf 14430036119) (lf 900814493943431196) (lf 14430036119) (lf 14430036119)) (node (lf 7852433461) (lf 1062947927477813256) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404369013426501156891) (lf 138548129915004) (lf 738675005310926874) (lf 10404369013426501156891)) (node (lf 2023615) (lf 1035951068926492768) (lf 2023615) (lf 2023615)) (node (lf 139103322218701) (lf 131954818400286) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975724) (lf 1071955127940530202) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6510092313) (lf 1144021518205829148) (lf 8781650068370359042084) (lf 6510092313)) (node (lf 8523341883) (lf 963857191340261406) (lf 8523341883) (lf 8523341883)) (node (lf 958565) (lf 900822191598682156) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 630578719991365640) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 1071933684510212108) (lf 4764803079)) (node (lf 1342130966160048162) (lf 1026916381881040942) (lf 9445804944504986124382) (lf 1342130966160048162)) (node (lf 1695823) (lf 139654084034686) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 1035951073020133472) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11812348044) (lf 3375481) (lf 1071941381091704846) (lf 11812348044)) (node (lf 97318524493969) (lf 1135014321366990912) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101239449) (lf 9150422815860589019164) (lf 15101239449) (lf 15101239449)) (node (lf 2040055) (lf 135799081762828) (lf 2040055) (lf 2040055))) (node (node (lf 4093878299) (lf 109961364463640) (lf 84667764539418) (lf 4093878299)) (node (lf 12416622761) (lf 1135032459752079460) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 6641611585233067819048) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 999897535378866224) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528357437477) (lf 963877533244899358) (lf 990888681219424304) (lf 55528357437477)) (node (lf 4362592305) (lf 783720902826508332) (lf 4362592305) (lf 4362592305)) (node (lf 7449927719) (lf 7896161321232462676012) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 1152996279987585032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972293469052934) (lf 3260747) (lf 8117306059743079727116) (lf 1188972293469052934)) (node (lf 26941055082509) (lf 1008905281906409524) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549241934) (lf 9297933715856727310360) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107185) (lf 1144050658216755320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704687645) (lf 3506559) (lf 1062946276330831886) (lf 5704687645)) (node (lf 8855234388183685070992) (lf 136352865214584) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376087635) (lf 9371909845535072895004) (lf 6376087635) (lf 6376087635)) (node (lf 8523833435) (lf 1153019920293822476) (lf 8523833435) (lf 8523833435))) (node (node (lf 10537353356) (lf 1135014318682636312) (lf 8707854079378573721626) (lf 10537353356)) (node (lf 1126004372998078618) (lf 1135043458626453624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 1026930677478359080) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 140754065293372) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229469349) (lf 783718703467708456) (lf 1062958370958917692) (lf 125906229469349)) (node (lf 1630403) (lf 131953073455150) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 9372080991117006307372) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 8191093033839028895752) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7379382255801213173892) (lf 3490139) (lf 999876089398919180) (lf 7379382255801213173892)) (node (lf 129754184654988) (lf 109963646165050) (lf 129754184654988) (lf 129754184654988)) (node (lf 696403) (lf 8264852999531353325596) (lf 696403) (lf 696403)) (node (lf 2056419) (lf 1135043461646352504) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 107214867136570) (lf 120952453726222) (lf 14429642899)) (node (lf 134152768102578) (lf 1117009268907638868) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810525) (lf 6862963501421172195358) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 122053777408014) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365592731) (lf 109961632899100) (lf 891802891542118436) (lf 122608365592731)) (node (lf 35738221912093) (lf 109961632940060) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 7084333445201925619756) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751857) (lf 129754385449040) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15503515811) (lf 1026913083346157608) (lf 1153052355081388092) (lf 15503515811)) (node (lf 127007083520135) (lf 109964048859200) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639370194860933164) (lf 7084387492795500675124) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3227941) (lf 1062924286098374664) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 8781713103371979554824) (lf 1597579)) (node (lf 101716705222793) (lf 1035922481624170540) (lf 1062971565098647632) (lf 101716705222793)) (node (lf 1925327) (lf 131956428898400) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 9371900858127027437632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980976582794) (lf 3162479) (lf 8781650055176219508748) (lf 7527046286980976582794)) (node (lf 1450033) (lf 963877535526600768) (lf 1450033) (lf 1450033)) (node (lf 15101255893) (lf 9371720694350722990108) (lf 15101255893) (lf 15101255893)) (node (lf 16712114357) (lf 76969236611084) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 878287699444989976) (lf 8191093043734633545754) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 1117015862219309152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 1080989265498505246) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609204256988) (lf 891811143516471332) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1297089473536049176) (lf 878297595452440606) (lf 96762392444976) (lf 1297089473536049176)) (node (lf 12953575611) (lf 774711504548495400) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 900825490133614636) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260675) (lf 8781280757807751200776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 693631312455745548) (lf 4764917767)) (node (lf 1417261) (lf 1116999921649516590) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 6641530511643681980440) (lf 5436465167) (lf 5436465167)) (node (lf 132507191861423) (lf 1144037464077221984) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 188435) (lf 3539321) (lf 891802890870751246) (lf 188435)) (node (lf 132503030849681) (lf 116561655914580) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950537) (lf 8486367050803601473564) (lf 16711950537) (lf 16711950537)) (node (lf 2039929) (lf 135799081926668) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 963853892469833752) (lf 1071941381091983386) (lf 51131384569883)) (node (lf 12953526425) (lf 131956831969382) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 8264925063722461151272) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881521099733975230) (lf 1153018270220443696) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348923201055662114) (lf 1026927928028200990) (lf 1153018270220681264) (lf 10773348923201055662114)) (node (lf 4362543153) (lf 109962706681900) (lf 4362543153) (lf 4362543153)) (node (lf 131407143297191) (lf 8412724198492798189612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293453) (lf 7305604282303086018568) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499207) (lf 3211601) (lf 9445471633052583362572) (lf 110510650499207)) (node (lf 59926672416781) (lf 1035926879670681652) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 7084387477402337886232) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 9298185957018279116896) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1243039680132513816) (lf 107212585435160) (lf 5369200654) (lf 1243039680132513816)) (node (lf 434227) (lf 139651400097918) (lf 434227) (lf 434227)) (node (lf 8255135771) (lf 8486529180390187106332) (lf 8255135771) (lf 8255135771)) (node (lf 16980599019) (lf 98417296834574) (lf 16980599019) (lf 16980599019))) (node (node (lf 120956816408716) (lf 878288799225069596) (lf 792723699739787300) (lf 120956816408716)) (node (lf 35738222026797) (lf 1144052856904466556) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 1135017068535447592) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238152835136) (lf 1112510067527876678) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 6641602578041397330052) (lf 837761898996252712) (lf 122052099571772) (lf 6641602578041397330052)) (node (lf 2654292) (lf 837768496401563700) (lf 2654292) (lf 2654292)) (node (lf 876643) (lf 900825490267832366) (lf 876643) (lf 876643)) (node (lf 3195163) (lf 792708305234821128) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793767399556) (lf 3277149) (lf 891789697402585100) (lf 7379454317793767399556)) (node (lf 4228259887) (lf 1008908580441292858) (lf 4228259887) (lf 4228259887)) (node (lf 16443482325) (lf 6641584557038233780252) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 806221308240166920) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 13423370384) (lf 140746078945294) (lf 1253401)) (node (lf 516119) (lf 1144030866671910996) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 8264916051025648255006) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 129750358917134) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122058542669978) (lf 1008892087766876188) (lf 8781541981979301953572) (lf 122058542669978)) (node (lf 68723570810925) (lf 1026906486611935260) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778806307) (lf 1080959579623637036) (lf 6778806307) (lf 6778806307)) (node (lf 141304224686273) (lf 140749501890640) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8486285992611741450374) (lf 131954482937896) (lf 1071965570347958342) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 131954281414720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091627) (lf 8265006135112823734324) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195179) (lf 8117459179931387346952) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p38809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc50084290842020c49d8a57127e1a6c365830506120d045238a7b0ea226c4537493f9036295c241801f003610a423886b70856007452d893f0d960c0c1828341148e29ec3a88a6314de1b74341873d0c6a162a49fc6b70cd61a6453d8a6b0e92298c53783a50e7a18d42e68a5e9277206c25f8a4a91571adc34d8a53060e1b2a40dc6b70d3e0cec36545ad8d6e16b4365869d1036130c25f893e90371adc2d686cb0d361a7434c866b1402206c455893b15f22ba43a48af115fa0e9439e86350b9a2bb249dca0106421adc2d686cb0d361a6434e88ab103619ac241893b166e1d2459d83a50e7e4b7c53b493b89061adc49d84c515b21d2456e83a525c924ee06a893b074a1cf44a685cd0c6a252a455cae5158a131454e481b91562b9440d8ac4915722ac3ab81972592131456c48ab95322a5440dc4c501aa4b223d5c7ab1156199a2d6c321090610a440d84b9097e0d1c1a08309060a1adc2108083157a16b496489430ea225644d8c6dd25ae1cfa2d6c0d50b5924de0cb8b1290370d1c1a0881b096a26c449b4a538b0617122e3c6350b8d26c654a81971589206e009800b068e01ec1a0881b1361205e46488169363020496d49a186120c140418178903703542d68a988d2f1ba439f45ad86120c14041818b02f226c21adc7ab10360c02190c6b70d2e1b2c1a3833b064212d42548ae10b5a294a190c6b70d2e1b2c1a38341064212b41ad43218d6e1a5c36583211342128c56049a18d6e1b2c19d83471342295c5728a9d81aa250a4d0c6b70d960d1c264833b06820c241828083153a291c496875101c629bc96789a0953b1adc365834706822a7455eca9901aa24ca54ec6b70d960c2418280830ea22a7407180d513624b3c57e4a9d868e24da53dca6b0eae291a34bc69f0d2e294c2568a4a8d2f1a7434b84ad096224fe49f8abc94ef03544a3493f81aa24da49dc9590e92255240ac01d00261cf439f863d0c6a125496846978d361a6433586b714022c14586869716021d5c3a48a9d16162c3c1d285cd0e7a18d458446978d3a2b8426185ad81aa24fa190c341068e0c8425184b506b72a7449f819716010c861ad834706820c8449d8ae1153212a40cb8ae486b70cec1a38341125a291c52984a9032e295a190c3210d660d6a190ca0106420d6e06a834706820c1435b8933129624fc254894325921d444a689590dba18d439e432183da16b41908697060a0c0c0418a7b06b61ba43718b0f0e962c3234bc3050606020c25684a9158a29dc3a8835b0dd22b722d6c341153a12b454a43218d2e0b7c1a386c706820c841c6835d0602206c3d5881505e203540d881b5037224fc494894709524b2430885ac9403280435b92eb13e649c44f192cb0d321b2c1a38197124949c697589f313fa1adc041801d00260d04365866b0ce21a1434d86990d3a1a7c4fb8a0513d6276c3a482df14120e9439f873d06b614ac31e863513be27ec0ff86d30d6615ec18f80e1092a27bc22f927124994bae009800b098612fc474807b25c14ba634c86caa5cf0e9436e92e5a5be1cfa521ca43145a08b454852e38dba1a0a970c08101654b7e21484210106007c00e8013001615449528178a5bb1aa417c52db8166237296cc0830102056296bc1790aa14b5605988f8a5a703f418f52d183fe0c7a967c54d0305491e1729246a59b0b9435c86e90d050be617182f8a59728144f1875713e54b264a189550eae24ca5aacb5516b21d2c55852c78eae2d52962c081016d4b0e468886885331b7439e4297852e0c4c14c52c181b6210c3eac8a50fa94afe274812285eb0b8c17a471f8e3e19ac38d52bd85ca1b8c1ac4d47865a0c9c6a352bb85ca0d4a6aac6a30e39169e35d81f70b12170a1eac5a70cda16b21e8c3d5060a0f426a9cd551aa21d346a94e779c5639dc3a58e78a5731a9c2d147758eea0e9439f52b7868608a295ac3c9078e0c7a448c49307f9174e42285d30f471e8c44852b3810209bc219802d01394ac644b92af916a2102956c33d0452202618983cc89171ad4245428d851a0c0440488bd103d0ffe1eb83fea5572d6458f875115614aa6134809ca54f0ba407a9248845707cc2e34225844a0c1c11552a581de03b42a88429004d4a8e0fd85830b852b364f385cf1599287e50f85cf13a54a8612b929f81120aac3dc88c310194a7646087fca537164c1f0529981121e763dd879d10820f8294bc5930bed4a5619a83cea5271ef4948c8a510fd4a3e2ce83e0a51b082c02a48058f462012945c3e103864a2642287f991121fe2943c4eb0d051ffe46187fea50b0a1405452838152495e92b87fea50313bc2165253a4a6022293fc03700a949f62ee8283046d49ee1038599037d49e627c85faa4ef01e403b8343044549d619f83d2a4e7121c938c66710d649be46488ac90932304424526d8bb617da935c301102a234440d5269843601e2933c7fd11821eda932c03d0151492e1d886dd2495498e0549261881608da92fc7b724bb23043e1525b91821f7292cc7df24af230c3e25255913622243df5253837e49463dd87f7916a1fda927c4fb0d1e1c02926c45f090d492e35c85490ece1cfa924c6bb03e60c7a923c3ab248b1ba41ab524383960764013524183f6172291fce730b9a35ba91ec49d01e6133a91dc09102c148e6191835d0789074e0e381d3004d) (ReplayFast.packedGroup 6 0x1abc2e78a3b150a2c240f58393060220843d3886f249a2bb42598acc9253234445b40fd8d721c6c0bf8a1f074a24a44958571125a1dd43a0867b0d9a2a5497d863525f2281434380fd129724943d2c5cf129503f607e8999072b173c4e040fd81fa277c2e78a8481fb038c19986af05c20e5407e89d713f607bc180881d10421e943d388ad10de279c25984a713d627bc22f86670b66122207ec01b0026173c56684b3094e2bb407e831f01aa0cd452f4a95950e02044878ae5016e0b14511c22d1445287e0bf8a1f169a1d545564a1f8e36287c54a8955156a062c49689ca952b05fc3aa89e30d724c0c2e785d10cee2a545548aa50c6a4a8c33085c105a610149704a1f82fe287c578c9170eaa23e250fc17f0592198c33086070c6a287c502ca050b9e2d0a50fc75525a2278a494c081143e24a45118ae111d924a61d2892915ca243c1d2892915ca4bec4774ae581022b945708a3c95cb0aec1e98a63860e0a4a494c71b1252298c5728083010212cc05b82d115e20564069898895cb0204009800b00f602c41688ad094c70e94495822d11e924b6041854902f5205635c801b00261cf439f881525f21524969492b81060b949224929943e0e944a692fb125624a449282a1125a0b4446e492d92522494041801d00160f4c19a89a103be24b449081b52176059488a4a1f874a287c11f894d25ae276c516c3350799287e1d29295143d26d607280e31369287e50f89db81020b1c4ed8276943f020c040815d14c603444c449db8102007400582c70c0e0794138471b82fe020400e800b15ca276c50f8a19145a1c6c56292f1074a0b1c13b8271079a181c19a81e48e37286451686dd1636182c38d4a2da5fe4bdc58d4a1f93b62b940bf87530e9a4c1c4e98a1f145a4b3c97e49d3940a274c4fe92f78c161c7a50fc17f0ea62b9450f8955010602040c981591321287e98389db15ca020c040801d00161b7450f8a2314f61c7c38c815f150e1844352898903ca2cbc531836703724bda50fd307074a1ae436e873d0c6a276c572817f0e3e182c50f530782fe1d643a689db15ca2b145098aad1572182c36e871a93b705fc4ed92ed260e2c9e55c8759164d4c1e0bf89db158a2b9498389f3163617445808b12a61320dc45dc8bd11754c1e0bf8ac50dba1d64556930593c64c0e35c85cf0ba22aa455293018c6a160c2e183130e79276e57289db02fd4bfe97e8b270e8e2c8a97ec7530e9a2d7297dc2bd25d54be600e80130c6a18f40ff52f196361d4c5a64a8d92fe1d344ca4a6b8b9e297a4edc23f0106020400e800b14f64bc43a9874d25ea29ac50289df14121c7c36e86030e32057c0f189f70d4a25844ed836b03764bda535c23f25e21d4c3a692f514f629ac5468a91074a4bea535c23f25e21d4c3a692f5003a002c96c92f9074a4bec4c8836b25fa0f3419a81df14d606d497b52fd85a2245a97bc08301024bda97dc6b90e3e1b74301873d0c6a173c2e88b2aa5f308fc0418081003a002c4ca8b5d06d61c7c30181e3167606dc97bd16f222e04f482852f5885610645a88b4d0e3e1b7430d92f38d421c6251ac22d14694bc61e88b1b05a22412516c74d16a20b1c5164ae595ca10642148ad50a414bbe0c689a885f70b8c17d4ae582fe11fc57252ed8e9a1d3c55052eb8c7a0a5a973c22d13ad29ee04182e514f54b960418081222e04d482852d18ba22a92967c08116a24b3c5164a7785c629da4a8d2d112a14b3e3058276a597181c0f24ae588521064041808102ae149457292cf25964b441e892d7032626241638964a5af24a4163894ca597020c040815725954b3e041808102ae0b8c17b8335259e4b463a687591572284c55686dd0c161c5a572c083083210a404081570a4a0074005823f15ca0b8c17d82f703c60cd4967874d0eb22ae455686dd0c061c5a967c943259e25fa572c083083210a404081570a4a2b94965ca57128603444bf4ae5847e007400581df010602040ab874d0eb24b4457292d725952b963858ae4a5af0f4404192bd0102055c38b92d7036a15bc8b692db86fa0d944b752d794c629bc32b86b9074a1cf2968c0830102055c492819312c14b3e0c88aa0a59724cc0c9897295cb17441ea89830326251a535ca570ea629aa562c95116461d5455049518ea61d6455a417f95aa05fa2d6c0ef06430ec40bc417f8642263456285ad14ce020c0bf8ae5163e064c0c4819512a2271c55880ef25930e8c0bc4ae5896e03444a8417f931a10a420c8083010214842b8817b138e061c572417b82f60c540bf4af58592198a562c3210b5a299c041808115ea05644c680d112a212dc58f8083010215b456252718d724b9a57ac3210b5a020c040815915ea299c06b898c961f066c586c7b91617230c3f54b018d42180c2d186770e2916b619085ad131a2b56041808102ad2b06352871890731ea441c45ad82560c8456a85ad085210640408ac10a4213044a8819115cb244c5a48ab115c30b4405b4ac186422b542d68af5010602045608ac5828204b48224ac189fa2c7c26080d312a12af61d283d2953b160c2d145ad864216b42598ad494f70e7c1a945ad86421aac17185ad14ef0cd417b4a01866a26c6355893f85c60bda49dc075080d16b655885ad12a212ec56a45ad832e2c7a190c5ad10360c8425c8a4a8643206c2d683210906)) (q (ReplayFast.packedGroup 6 0x28f605b88f893130c241828178925b020c51e491b810229cc4fe874b131224b405b891a931326245234a739312020c523857502f5299e097813320cd234646888ce9313299c1da80830102058c05b898894cf15c45338a6f94d6291e0408a4694d7020c535912d02ca4352535c08302ce05bc8554a6781060204496817b0ae602dc4fe874b1235297e5628ab094af136c0b9811494a70c541e94a4f81820452511ca19011127f604080b711eb020c0408a2311c205644fe88e511ea020c2b8817a907f230c41f4a0981062822525d2b107c127f604189fc948f02dc4724a438512474247ac083258a23d447c8a3d87460f4c184817891eb4b14041817b226610a421089ef0a9e03e40bc83a911ea0d348d44a3b822a28d692d87b6944f287c0434a23810644cc040813520dd287e1ef8a198f8220c44234a09875a0a4c18c8178940b213445a87c693fb44cc0b290da93f7497c05349f3a58a27bc49689e7098223f24f7c083003e00740058013084227ac0bd854d076205e49528905032e23724f5c8e5031e24124f3c8e503162372490c18f1241278e0c5819713712556591819712a9275e1d682929313056438d410f9312043c07e80830102275c2b8851902f6276c4a6871b91c21c6c47249db859e02da4ebc0fd1312276c96c89d693bf020c95e49db859e4b124e1c8f912261d3c48d49c183e617124c4c0fd021e2704556808313b615c428c817b138626224edc083010205644ed49c3830e270a4e0c9c107a1276e1698988938f0e844e349d785a623824e9c3150215271e0f882b505252706165890e93331adc9744991892615424c3c47d0d0525fe24084c68f4b0ebc31e81f10539043e07e810f05c60cdc3d2410f81fa043c4acc6b7068a4ba21cac3af0c99043e08780fd16362d243ac8395155a0cf44ca486986260c14114410f81fa21a44a8810f0852106456a852105a625fc4b987591319254619e83a5059a0f32434c0fd10d2253616683d090d32534955410f81060204087851b02b91b2e1898222872b2c6c3a68b50821f1a8c04192bd01fa00740058395021e1b7438b86cb1512299c4c683671692180c3058b3310d2289a365c6b90d95043e07e810f255624ae35b86cb868a1b2a087c0fd067a043c2a2c6b70d95043e19e84290842020c58f8a8914ce26345ac836716920b341e683a3138e1554298810f22750e56351892b01fa151438c871f0dba0e522a2c0fd0d4624ac19e8083257a02042a286dd0e16254453f8b1b059a0f3413b83a1146a28624a8c33d01021d345a882cd079a09dc1d08a428a8b1a8c4958083257a03f438b8545072b2a341ca8a570e9a29ba1cac083257a007400589510e9a2d4454882cd0c06182c1b392cf03ce0e5459d495181064af400e800b14fe0d9c4a8454581fa0cf435c83a50e7a0f3415a865705821512495c92b14ae1d64523492b929a1b7438b8083257a0074005892b14fe25fc550835d12a32c6c301860b03ce2c4c1ca8a189257020c95e801d00161d644a88aad12e608fc96d8603154a21a60f3839583764b920bfc92910d103f60bf89870eb21d34495839501fa25644c889991412173c2e88b471676160c4dac6a1135b180c2d14999867e26561d283ce93232d4456884af24e125664ac894c930f24ac1ca817f003a002c4f98987163626442e785d1162e2c4c2c186a10c0616944ed81de932324ac3d3898782fe0e544f9892b129a1b7458d86b90b9e174458b9301162525ee35282f892b32ab436e9304929b4bb4593492b82fe0e5456292ff074a03f4492c33f079d0e5656a839490330eac49547a98f5220623bac6b90dba1cea38dc18711f10e5607e84c112ee04b404182d30ae205ec26080810282411c812816f13590b4e0418081102903f60bf871b01fa0b4c3ba83950e8e249456a899101a62be21cac775072a2bf40698ad5132924962598ad88eeb25543a3895885a70b4c3ba894d01022b8446e4815828204b40a290448eeb0b4c38d877512961e9c23980d510291dd6169871b0eea24944a5c51925b124964bd87a701a2293a3d3c2e3066a1e9635282f68eeb0b4c38d851325b212cc4bb84b31402034452547158d76294a1cac4b315b90b4e07e871b02fe0b4c04180810026002c0ac839512e624cc0698a99096601ec96a43958102020c0ac874f12b206444ca42d3810615c428c817b05a61d3c4ac818b139d0b4e041817b12e624cc0c289a881fb1c6c0bf86b901fa1b7416983950ae21464496877513861c544b9818512650e560bf871b01fa0b4c1ca85490f4a1e9a40aca4f01a625aa3d3c2d30de21c840408aad121e02dc16292f48f4b270c38ac18b12990e5636e86b90e7e0eac1d789fd072a1a8438a86110a8b2a1c5118a3c872b174459742d3902a24b436e86b905a615c428c873b0c6a15143d28395031606144b945c78b9e261a169c815125a0b4c2a2c99912490b4e2a285c7102a0b4a2e3c7390af10b4e1d783130d7202042e785d10cc21974305860305a62b2459580b3080a171a2a2c815125a1b7435c892b0e7a1cfc31a863d0a5615144a58333136a26643d382e114e6062c4d2499993c6062c4cc4815925a1b7437886b9074a1dd497d892b0ae220544e992e713bd205635c87750a8a4bec1d2892b0a561cf431a894b136a0ccc3d382dd05be205419a8a6a8f4f) (q (ReplayFast.packedGroup 6 0x43fc12e83b90dee17e444c88a5105a050c2208439088a43e4271844321fa3bac7768431010210dc1c3834b069a42c40aa8cc312ea049c290842d01921a8c95148d9888a10e4205902f21f643fc12f86f714e62ae244bc131112d226e4208445087243ec4208443088a110421c84370816097446c85f91126226446088a50fba20b444d808108623bb477590f921fa138c56283b902c6050c57e838721620d2c0aa81270a4a008c064870f2549226e205825d11b217e444d88890f7e21042228439157240ba46cc841088611142208439086e1bc446c843121f243f427192aa91b3097442084450872236481752db8b264a6296ccadd10bd4b5e44a88c310bd210642091d3087e437296ac7af0fa3230c3e848d9828e2362969c31507954a8694b8a4b8b26292a3e9c8b50fa54a7e0608118a4ab1f748e8c8c1107921b645e886c86ab0b941aa48d981161efc444889b08164a5a420c8410de2236494f91fd25421bdc92a91d0a5a30664962c7dd11821fa292ad2010862138c2b9851f0a4a05542b984e3086e43ac22591ff158a1cc492a854ea53f210421f92c5253d2b863988ae0a58b4b1458b52cf8aee1492964c1a1258f219c3f8c8310fe14b1646c8431087a10fc42086f1086e138c87890f30dee43d42b992ab958a1cc4292851f0a9e055492ac0f902f20e8c92a52a5885a4a8e2f585e90d054a868fe86fb23f14a7e87886fb21d949c61dc819ca4ab128c3c751d1a3f611248754b17887e10ec87748d991b2102c58b843f23fa474483f4b17828643c446c840b205a2c5c0455245a45e47fc22391faa45f10f421d920ca3a32ae458bc7bf1112226c94b484190822c5c8e9512b848e17e2822c0c101b12d76041842c96b31ce42aa4b558cda19dc38e4b5185022eda5a6c7310c9d2d263718354968f0f6c3414b178486210458b828121d52c5e1dc840b055a20344618895162d2d0e14082ac965713bc2aa482b918620aa593c33f07952c8e1c387fd118220a258fc55f0a0d2c6e1078f94962f17e48fe4b0991320e1c558c8a51059236612e825b2109225e1a683868f8320c43e04841881610fc55888d921e243742fc8143113222941dc882d112e22d4420889511861fac0b18199071203541ef4afd8812293a57cc3c303391fbe45287ee95db20341564ae58ffa23044054add918621ea46cc43f087a2ac421d84370816236487990f121de43d486e8ac50bf243b444c88a510fe10242b58adc95c315d42aa4ac589c61cc42b985549563090c12391d691b3102c56285f9087e43741dd843f087643bc44c88a510fe225446188d9086e10242b7875d0e422ac456e90ec9563138c5584add8296141a56cc27b159b0f0c1564ac5887e43c255cc14701152ad6158881110c92ac62b88554955b1af435c855895531af435c854e9543104c208840511212a66187867f0b85174e2e983e0952b15bc9174a918b2a070a3f1c8a50fc52a26249854e950f0a4c3294a85840e4a8253fc2e905ce009a539d2550bf129be107929e94d705040454a678de217e2408c8891021297e433888108aa10242824a478036003421980a093df050404349eb8ad611724f3c08d24aa17da2abc8891135154e2ab841d0aa5278e20f84270aa118ce31d863308591a5e35c83ab0d2d1cfe35c873e939f0d1411442f785c60ce417b49cb81060d4e172835293732d544dc8ab50e8e2ae24dcc74f0eaa2d724aac0530f871f0c46087ac9297297c56292c7163d24b6578891290b7216c2074929907e217a48bc08911eb1154472c7c11062219a1a9c3a906a5237604487bb00aa1ec645a87b0919f0a4c0fd864882b323d4962891702b20f4446781590ed226844f748cfa58a23d448b88cf258a05643c0892d11c9233e9628a6b11ba233c0c48a670ae2241246eca6b258a056447a88dd1342245c3b483d091bb4b1447a894b122d233e96288e08e3724a4467415982b24b1447c4159a58a020c0ac817b08522554210871b0a9e26e446e84af11f926e60cb890493531f144a1c8c31129043e3a2810e8e37020405b808302b205ec47a89170aea043c4fe415992aa23d40ac89fd0e36250c4fe88f5085210844d48a6b0ab2020405b84ab13cd26a608789ca8e3705644fe8955085210842aa8a6b137226a43a889ce82b32554214842102b215544f741598106020405b89ef0e3615cc0ac495594fe23d404189e30eca1dc455a8b23031e25542d689ca93c727f447a92c5021e245a4a1c10f156924ce04183a301f205e2490c9211542278c4a1492193d6248449949eb832e4bba4d0c429010610842aa854f092a4b2248dc3a50ee60f4a47ac91b010202dc48288f513d623740c68a47134228f61d183ca93d727bc4f588f51236020437884290832020c51e84a50a3e056251ec42908424b7c1d2854e93df020c0bd8a6e93d7020405b891b0de210a420c88e10a4a299a47ac91b010202dc48286f10852020c21088f90eae27bc4f5819711ea1e3c0bd88dd0962153a48dc081123628f45438a6b14e62a142b88081016e4b644704a858102061405b88dc94e729cc2148a8714d610845428a8907a60e94546c4ab0ab12a2654289fd067a03f2543ca73148d2a1648d8081150a28f2533c0830102299c81e814922552a163c48a7f810202dc487435185c20d42539c08302f615d448d8081125a) (ReplayFast.packedGroup 6 0x49929e2c7c527871ee49e0c24501114efe1059381277b4c7c02a53b5885e16842cf93b4a77713c434153b9885e185c9dbc71325f31c2c98392f90d054ed698385250a421c2c4c353b3874e22529d8d2ff010d4e362f1826b27194ebe9209136a75b053c23c8a26a75705cc05353a988f2036a451c62b1142228c3ff884d24fa000c1f653a78e1a1a0a9d2c42f27471c4430b4b498f7e1edc402925d16914e8600180a8a73f11e41ef539d91b61f143dc808aa7371e5c9cc49b1866e26c29ccc7b701190eae1d586e90e854e5e2c185c2a72b1d8c38c539388964cca99dc44326754e46208841f0c354e3e2f1938d8cae186a9a6c44b26994e2e3f1840ea713163430d538789a614129c2c84727071f0404353818b320f829bfc1b707c14df692a9374a6f7000c0525379805a09a404c53778e62153a9bac0c126e704e408a5371a4ba029a9b7c7c5014d033e3fa883f0f32070c06783e4a6db02b492b8236a6d71a9c24053698a1221fc9a05255a4aa4d029b3c6f523c94d960d28236a67f4cfc41e53638b264d02940c45125014d860238026a6bf1bd42fc535d85024d6c3e280a8a6b7176c4105359a63e0f82992c28125064c929abc81d11254d3e9a78236a6ab21e42825353a62201d29a8c5f725624d029a7c80710b54d360189284a6970a2411b534989a6216a9a3c4d5022d4d160a7808ca68717e42068506a68311e41f2533f89aa207299ec4d5253d4cee2da83ec909f229c42753398056086c03a53378062029a99ac44f07f94cce0189331851202a2997c031015135fe1418d7ea65b1edc995d25d264d4ca62c983e4a64f0a0405553258bb64c8e1408238a5db1554954c6e907560d52926c451089a478c8e99245850a499291ec17314ae48e600080a6843f1764142862c842f085c10f831ea45f0a248f14b59a4ba02a25a4c0a9158b000c11b4aa1a4ba236e1409264919300c4463c2810151230e33992ec91831af491e48bd8872115a45ac45116b1224622688909167020495445bb8d6616ea243c6b5090d22c635a924c8d871abc36144898d6a1222395c6b10e551c9e35887268e531ac439448af8b963942178c2df05e1227e1c69238912b0b945a4485790ae4912446c0471541215e21c922e9077114456248279076209a418c8bd10ad1f6e45e87da905f20c441748079062201a3fdc8310ff51f9e41887e68fb320c43ec47cd90621f32410c8c310411e6646187988feb230c3fa44e1911a1382437c88d10dd2226464889490a7232442948839192231a412c8c9104921de44488da81d722d4075479b916a1e6a426c8b510992076460881c8f2f23043cb48759182227a439c8c11105199e459866690b322c43334857915e199a270c87709c1215643a84e090a721cc270440f90ae103a410c855081d207e42c840e903b214c207430190420c023edc81f06011e7e40e830081d71f6c07540078f3e001a3ccc799000d1e863d080068f371e6c00347978f2e001a95fc08302f54996222926493831aec4e042998d720a624a8c77312a1490604192be9a8f0cc46a3422b8d7608aa092c083024904860418120824f020c0934129810604a2201c3d708050fee1eb83fa8e771ae439d435985ca0d623a1c6b90e851cf635c873c8247020c091447187b211c204fc081013d028604080a08133020404c47418d721d02065c2e90195171635d85c495331aec92045c98d7617222e0c6bb0b81170e35d85c288030f5c20043fd87ae0ff22c5c3db0b1506be17381ae813b020404e409b8102026a24ec6bd093919d633a8a98a6431ddc4ac40fd8e8a03f2452c4730a41221e4528886947704d40608a3b01194c7e41f87aea63b113c216530789ce4c1a4c8c44d13214c6e208841d0a41229e44488a6a633176c12989e6a62f1c94316531584a64b6a988c04326214c4e1298088a623011418f530f8bb218b2986c3e1256217da985c07f08ad1ed641887b480ff217c3dc808680fb01f4004807ea4df1bec28341e98602199c937881c83c307a400781e0a60f13943415245a48a11042219220a60b05745b748d9828e2362981c8050fc92c2e17780dc90470c0441d88228fbf230c3ef487b83422c2c43d5139a27240fc0999074a27304bc0a49138a603083c02c52ff8f5e1ee646187b8a5fb075411252fb87862ffa97cc3d908594bd65518abb0e9a2aca8aac40908f214241ef887f90fe22944215047a2aa425409f9046a2ab04ec0a99154a5e31b9c39f51d18df617e23fed1d10ff9226e1d1889b03010d5e17283a906ad298e1d08a6307954bbe37c8c02a5db19dc2f585c50ca54ba60aa8178a5c330145fc874d180129ce2b68506915b0b941ab489b86120f2a3eec7dd01b623043e7484187720ab2409c831102520b64208439105a111486f4895915a199a416c841088a110421c90f9108210e4416844521f520b644d8841088a10e4205840904ba0ee4539816321ee1bec0a585f9112a226446188a50fd620b443f838925c21422973c1310296452a972c34d1f814b8606a819894e70ee412e8443088a10e421b840b0812050c87b90fd0df617e444c88a5105a21fc1c385070ab615b487f87310aaa13bc53952df802e078a955c01703bd226e4208445088210e487c8571113529ce1a690b091b304c4821489b9082111421c829f0816226c1e888d921f6)))) (q (q (ReplayFast.packedGroup 6 0x13a42c091d307ae0204926842d0bae3d341ef8845107a201492e947b23c60a145628cfaa8f7033c0238640a50b001411b4cfb88964a122f8d0df019e16048e9804707ae2d7489b8165080a22448ef817b08924f7426d8c730fc21f8c95787c9081e0f845ca80af01224fd48cf8cfb050a0a8c2f891e31a1e345c8f0865507a116062c090dea8e310c40aa809aa85311e49cf936790fe4e1a2c0c0cf16ba00f42229429015e467c2c08411082a10c421991dd23c211e49cf883d108649744249291014e02a41f58163050a120c9b391e28b03033c5ae9429015e467c2c091dd1e934e7c550883c8b03033c5ae9429015e467c01e858102aa13a47a491df02de5064a21c7c50f9220fc3f783df08e6510a7a4d47b0b0213a45ae8155007a50a406780af233e51c42228f492482058c05387c5107e50de1ef8f4d88e650da7a4c4e916ba05540408f491e9a008c064842d0bd215c4a31547b96ba033ca1480af233e00f48f19477850a49943e3884d267551c65ae841d249a477c0b794190f8a1f2441f87ef273e0f7c8ee847302aa510e290855b0aee510c0ce524d883a2d7492687c5107e4e7c1ef91dd08e60554a1b5429888a00f45ae947108221054218843323ba478423c939f107a210c92e884925220fac241947723c650a49b354798dea15b42855367a70e477c2a885590ab61cc49b3850aa8ef2d74a38843123ba4e7ca3ac83d24ba51ce1449264a8e316045ae80cf0052026c0aa91dd273e20f492e947111b6467aa38cb5d0052027411f945d116647848b685db0b3a4c322c0c58121bd508618c82948b0344dc7a38f4b02ca111401e80c126de029c3e287c70f921f443ef883f109a1fbca1093dd022a0fb41f584dd09be16041ef847b1112199c43587a9090e040406c81a505e151be2c38402a8db124c2e18402a8d706943cc54659086211c3ea87b528bf517c06d54638a4a148435186df0d05517e00080528c83138c2498571080619042a753dd818250c2067cff116ba437ca2f800d002200b48b6946321be00c40818b5d010210c4a32844923be138c9ee91e10b3a09340d280cf28d31ebc0295465a1be2d740189464a8cf255499b546595fa500489b87ad02aa49749208163266d517e7f890df16ba517c2189462a8bf3fc486f945f28c74774a30c03128024c7c9cf545f9fe2437c0188b5d15fa500489b87af02aa20fc04d80a1017209b413491e1251e45b2a2ec0af28b709b404e536d85124db2a13c16f0ac2509aa2cc03728021eb4424933aa8af18aca2ac8a70f952bf601894010f5e1eb43ef925d15f9514e0b29336a8a302f41a58126a6df00f40b2879926dd513e0fb8589035d51362ce93ae96bb2d7486f544b8ae2147aa24c0ff00f5511e0848107063d5116223881ca8870f0c8f254418bb64a5aa1fc4710d051e763ce808ca87b27a42e88ad6a877063406d5439800649f2a1bc5710a414e1e2b09386a86b058c2ac41cf839e009aa19c20b00b150c60b384db022950be2bb851ea0e70504839533182824cc29d8c5dd046d41ce9d8803728012d768398b5d275a4772a16c7b1282150ae09492a90ab150460189400a58b4b140cd53cd802e0792998c08728061eea933c5db04a608ec933808aa45f495c0554b5d96ba05048394b5da0e650445ae9331010e1edc92d925d085e474c1eb93cd005e000444891df089205bc52b80ab226e020c274922f27f70f5c9fd53cd885e0f5c9e6941915fa477c89b844d0ae2124c041855127ba50a60b180a6a84f50640cd94258fde1f22a11d25d28315086082819906460362a0fc02b00ee01ec10d80b6a83b012c18f54198892506257ec16515fa029aa0dc0c101b550660b780a6a8170ea41aa4b5da0e650445ae842f0256021c3db87bb24ba4abca059264a7730f6c9dc5417891a11c2a05d40b07c1497e01e844502ca04bc053925f010d5046839931523c14ebe2ec85f6a66341cc9d794112661505614480aaa81716342cc940b22d9504e2f1928181064a02998d31523c24cc44f753dd886e112c21685e323c54cc63db87bb24ba4abc1f0858d26624f72a08c031080a3fc2a05c2810512467c9c691e2a6630f5c21793cd2662478c2f1844f271a10b48cf8083050244dc0b280a4a75f41cca0593aea81f0ea444a53afa3a64c548f08b5d96ba1edc4f74b5d807a111492e8b5d014e008c0b18165275d50360818b60a817474c01e844520e64c548f0812b010e1edc92e8849014e4f341f5816302de120c8ef8b5d0ae2106c2a8527f841649fa5aec03d088a10bc92e9265014e4f34144816502de478c89b91df0bc611445ae54098062014aa03c79d010d50163dc89eea8071ec4a00c10300a54ffe9ed87c4a4c70a040d29262a7fb10cc137802d01414fee2f1931ca7f328649a053f784ae022251dc17314754fd6224817301554fce22185b507d14fc612b93ef8b324a629f6c5e70bca1a0a9ecc42f27b14f1614093c524c94fae0ef81e30b4224fa9f4c3ed04f616bc32653e784964d2e2ee81a526954f9600b8074a7c74c1c34185e708594f862c683e0a7bf208444253dd8b3245b29edc5dd10414f6630d861f0e2219829ebc7150c994f562478470a7a7080402a53d1a69a4f3e3e18050a79b138c27491df226e4eae22493aaa79700840f1533188964cc29e4c4450b6a0a249e3c3ed140a) (q (ReplayFast.packedGroup 6 0x55ce0488276aae30b441e8556f87462492ab6c7ef2ad7218c22a556991ea021a98ec3d72639559e0a0814320f155961778c3e8af715ec0f454358e4250d2ab1c12f010d55860a181a0aabf20445a1555d970a2dfc2e88b6caab700a404d53cd80124f324e9c33f13a60f3aaacd29d0469555e16283d0a817049ca058122aaab0594089555380420792aa8c35f17c1553e22283eaaa9b10fc22a554b82e64cdaaa4c14d2a8f098404655458b96302aaa1c6890d8532562a483b10e812fce2cc8593218d2f9e5f38bff06ba2fca1bbc37706fa0dac6fb4c9399265504648835d19295506649836106ce3622a9fc26b29994dc6018937100a9549e87d916d21e1367606095270231324e6498d8706e636526c9d53f1b52364c1ae8d9caa7f54fc6ca83691b1154fe1b183751b0d03c69ac805281db03c40768026aa7b24a422a553b887e02a24aac43f0062255405455399dfa534c775553790ba115a91ed25b24ba112491e55358fc6218aa99c7b910be115a0e2c20705de0712a98c655299954be3fb87e0aa5b4a240e2552b81ee009aa94c5bd0805549e3f187bd0119549635d86b90ca5548e3678e450e02220c46955218a5a22c2a8fc43f015502b601e84450159547621f8456aa3724a422b54dda9ba115aa8cc20f040e3f62a8bc427082a195430b55158f522332672c5cf19c9544e51183deaa2310fc867550f8d761ae4324550d80620152a85c031299d467e156882d1022467aa84c0c1026e541e9fa9505a4b2295aa81d31100f554066ad8e430ba23942a7fc5d9087a20724fdc03113f553f60b18550a9f748e408a414f829e52bc9498504a9f3527ca7bc85f29eb20fc9cf54f38aea53b2a78c4d308762082a77c7bb0f724abc42f83df08aa11cc2ad85228a5300f41f645238a46105429454ed89264dda9bdc24705020ab4406880b0ffe49749bd888c95fb04b457e54eb825e097c04543578dc60d5aa74d2910a155176014945ca9cf496c08943eb807a0faaa72d33d01ba0da4284537589aa4dd2a71c87f0a1153861ef887f0a09537e2ed823aa9bb24a41ef540f802a13a40aa81272482503c292545d88665172a6dc40500f612c41fe46219036077a30cc619082e1882a6cc63929af07ec2e154d589de04920fac02714fe07d418f46df8dbe1b8421654b787361ca2726c28304710d4636c83509c8b1b3c3944e41808e0ff425580769abb1a243a794b70d85356635282f686af047c1ab4d579c8235746ac85cb1aad390672285d10b9e3902722ce4d0b9a3912a69d29b25424abc20594d190c2115aa67c43f08ae529405454cd8bc61872a65c6dd0e7d2c7e2698b1ea993138ca63c451085909961328088a98b10f422b54c3a94a4992a60c269014152fe1d88742a88315dca2048b3805a22ca4f1c9e30a9e0ec439e53b98bc64ee421654bd884e186aa5dc4e90a4152e62138520a96f4c241e254b58ae64ddaa59c47d08fe4fb2a58d4af11ca527aa57c149010d52b6a348454a9570d2ca54c4e9024d4dde2289376a6e34dc43d6539b849606949cd54a7a6e22172a52c7cd10cd525e1269496a94703049b754a182ca029aa4fc56b08a9525e2ed85950bee52643fdc7fb113951a63da8866a8a31cc42a952538416092c92954418e22147a9aec84d10c1493696c850aa3c34b5c45e51df8aae467e4328456a2db2d7445e513789aa208286fc037117a500c4304ff188ae2d7642f87b914d503d692e880a819f2d740679497019e04ac5ae913723c24ff48b681a528d23fc4014809b015e467c86f8281014208fc07a927b0fe6478c92e91df23bb11240b780aaa3a7000c4465137a8d23fc45ae80cf025600a404d80af233e437c14080a1047e03d4a20889323c6497494e91df111a000ca0c4f4d87ae49323fec7fd251d3d2e3ff927c9e8f06942cc927b25120f82413c5db25411b6e277818081eb03d48e941a7815e4de207ad0df007a2d74a348ff10052033c095812d028a44dc8ee843109d2026c05080af047e467c14088db0f8a1ffc07a916d034a08d4a28879881eb437c01e8445019e04ac5ae94691fe200a40a291dd0862026c057919f11b61f1c42683eb0f8a20fc3ff8281025a44dc2748f471e964ff48f09325111a0d2c0d38127024a03d41f0935d07be166c23286db1e9a199c0c0882707160d42a34c0cf16ba51a4a4bc431292d4c961238445264952762f1864ea937112426d94190f9a216aa34d0df020651a441f80cf025a44dc0a291dd09d2040c018812b00a61eb492e9419286e477aa34c03128d1510e3549442a93306940df5497828a4772a4ac3e1108a211c3fc87b5037e524e0018054a7bf4f7c29d54918b1a1bc430f548f8dc622b2a46d289037d0e4e1239440851b0e4c146548b84020b5aa44c7f524f5521e2c18682a6af176c12393570bed52162ce83e4a90700f422280a6a90320fc94d547f892e0ff2a3ec9430fd551ee18c8180a887076c17c52a58a76120c1fe524d889e4a92562c285015522362ed8247046d17c62ed82368b03049ca078122819f17c4067858123a62d7421891dd285222348ef45f1a1be16048e980cf0be22b148ee942923be478e02383d7080a2242562cb5d019e00a40aa84e9013602bc8cf8ac523be11240b79327019e2d74014809b015e510c8cf4ac5819e2d740148155013602bc8cf80a1047e) (ReplayFast.packedGroup 6 0x1d142ba88cf257e26f417e883311a21ca4b0f86230a6e0a5c582829f093e12a45748d5d16650bf63d288cf0e8a020449040b196761c9c55283910f4a1d14040886d05fa02c4467890912430f1414f90a492131e943a2883711762cbc3c18b330d0e1b0a467c32d06562ccc261894685fb0de44678a1a81631e9439386f10f1e2c4c5528b3b0d9e1d1405882fd0656251c25e84b115d22c14927952125862312058cb1310da1c9c5528835053e24240408197016201b44a348cf86ea581452d48358f4a1c9c378878f16262cec55283910e8a233c5748835078a063c490483596761c9c55283910d9e1e943a28833106a2344441961f249e14c4490c363137a272c54148cf8852108425184bd119d21b63938429084221b4343868f16662ba425184bd096a233e2a7892090db27dc4368ad5130521b63938aa5054a0ca44368b3316760e4436787a50e8a0dec1e2883511061c0459784ff0f062c4a436cb3b0e4e2a941c886f10f4a1d1404180810d7e1b0c3c788bf0aee20e41e2837b02ba260a393c72710da28da393cb3b0d9e1e943a28083138e0e844fb88cf0f0a0af4599829705261a1c198862306321b0c45b88d10e521c9c1ce852b2c31233e1d088cf05762422467c42b0842233c14b486d96762cbc1cd86cf0f4a1d1404187890f0a2c4c599868710da27dc19886c3116e2344395852b0a6214b44de8b05074627f607c818290db1e943c28b330f122c4c3a282cd02b20a0ca5b88d5117621b436182fd0666251c56484bb095e2ba4a908b0493e708a403689088f4b27f407e8a7b150658c459d9627154a2cbc3d289f3146e0b0cb125627ac622cec4fe810f01fa10ac20c89510c2e589ab18c9fd021e2cdc07e874b165e25345524a7b821e2cdc40c8a7b16761d2c55255ffabfe2a0a4fec9fd2c5f0204852c0b7121127f64fe8a1b12120b2459749fd847e10ac20c8083214a187c4fe8a37045a4af454149fda14a1064215823f0c360204b17963113fa0afc4845631848a090482f562f847e10ac20c90a50c3e186c00e800b03ce078c19b89df150608b451b82b903e208a448480711591429604096312c5e58cc852824f23e958ce00e800b047e078c12389fd165e0b3c484563184960934852562f8102466c129905e941328244de562d874e0a4ab15c5192273020c040815d13060d8489c56298d160bc2b13c9c7146e020453d8a832c4a0b0413b5625845a286aac8c68b2b21588e10d81e2abff020caff5621875e1d02b0fc74b2c3b1b3c395561b850223ba4fdc43f13f6021ab0cc183137926760b9899c82334a7492d8239046a10340028118ac2f1b0c3808883117148be225922f2695570622595c0a4a349440e14933810605ec214842112661e043b4854eac2b0c6414e56138db21caaa9fc6572a7d0be619b86a903ae0be2b08c58d280d583e36c85310e55581eb0381148fb700e401d87daac1b0e8c1e74921a57e248219dc33b127d582e19d869f05f1582622293e8ac0f1024053560588561064040833703a209c413c82f905861aa43528616ac071c4413b5601a5ae17e2affc3a725754e76122939cabfb06949454905920e24140134abd86821dbc55e55fb8d3624aa96ad2d50a7557e645e95a110b957de05580f581ea0ab2afad40508b1530e14094c2a6574cac42e55f3aa6a527aa61d4c3117957c60aa80a0abdf069493e55eda786217aadcc43f0062083cadc55eb892e16fc18f55e984aa567aaefd34d050a577aaf3d5db118d579621f95daaa971124aa555e38502578646395df81ea0aaaaeec68325460f6ca6455dba4ba54da052c3c305020292aecc4250ca556d61dd95b49c9b177472655b7806e56daaebc4830a7556deadb88bcabab0a0415555d386720bd2ae0d5c1015155f6249957caba3120c20155cf807a4ceaae6c11303160e12ad8c4d52b614b6696c8506ab97149c2598524ab9300e40b480a6ab8f501422b55c58d3e0bdaae1c45d280b501442f52df80124b7aae0c7cb114e18b2454c0170b4e0ffa403c62b100e22a2adfc04707fd56f62c185c0a5ab222c3e680a680af015c96a80d8ab7710fc01895b988ae56dea348054ab6b1be41c347e58fca56ce402823aab630d3409f8118ab5f10c40aa955a814b05940ce87eb0fd21f7c92e80ab014a10240008114ab5b0cdc17a55ab829649c2ad4c2150352077aac4c5dd2b11569e2d0859f0d0556962ae843b08b125561448954a97b1054a5e537182de4dc2ad1c43d08b1568622283eaaa37546c94d53e9807a497442493e90151207e2ed8251069a103c40f87e3100a046400294deab3f0ee4158537389aa4dca937c14b0ac2134c93752a589a621cc92e8561283205bc01792a487d7212492e803d07d6029c24194fcab3b00c49df559b885e109c2ff8526a707097c04448a582562292440c50727062202448c3d71121566611f809cab2f138ca20c42f28810a36146823aab2b03a445855938d9e1c9aac8c3270d855076024941c91cb021c47288bca9770554a5d558f80da0d0cac5958d863208a2ac5c06d0686042aac4c7250c51561e95e82431b2b0d346ca445b8ade116aac2d1e321e1560e2b7845cab03040ca68c031087e014c3d894d0aaff15bc2b3921eaafb138c226854ea95b00c421f94ad00a555ee46084c6aaf300dc02955778b32501aabac06f0175))) (q (ReplayFast.packedGroup 6 0x10449de5269a4d226f2b15cfc1160a4022a22c4d30bba5112b14c1032802000406c562789b6059c08b562594be141ab11c2e905ca049a54ac5651529587e2b18454ac3315bc5045613843a01d29ddc4f32775583e1ef96059252117247ac565087623d2affc6a5127d575e008802503bd570e208841f0c3d56a62b795c2ab1319ac33b85a8aad71af407c831eaa830cd4b0655298b3247b2a6dc2d705b20cf41135317888e4c5aa5dc7251ce951b62da946ca94749a445e549790be1ee4a57548d87c2522e49495a4a80b5014a625477888a528a9b7c44526dd48be144922ea6e311249b8546d888e5622a07c431281d0dde1bb9540a8bf10e4a4f4d9d808e536a51dc4db147504d609a8d9c9c8310147205325807a4c92a25c44d28d91906226864086a31a341a85439875a0602193c3272c5150a601595a8a8370e44b0f4529888a14a21cbc3972c25505e2279528a7bb13aca0b533d82724cf29dec41f0c394ee61f0932d92525472995d4052a394b562ee823a987b30ec602875518794afe9348456a54b24fc0f0527989d24c72934c92907c1494e144816f245d47d611f858d0c3d47ce40294dea3db0f8449494c4a3cb1e6c3e351a98d52168a8bac149010e1ee49304395872a19228a0c02b2c4544e69fc94ae914b0f7c45280868fdb1f4c3f640078faa001a874c479290941f608180d89ff70964a264f5789c6512a5acc1452851282650491e4966700f4a3b4aa5805649a250cca192689296ea23807a941328248f68a5b20fa2a947fd89ef0f72217c4de949f23e610e49294a0994b641f4504931523e9282652d907d280a28248d48b330cae43a421f8f5716b211527abca5b280a41f27aac58d271d2d664de91f30ab61144271842f14b641f47ab8f550282289ca0384730b1a14849dc808302ad28265048a5b278641f252dd1e516b22a947fd8a5b087244e252dc45710be20fc52d929b270247d4959917494b7033c874843f08ae296c8a08aa51ff643a40b280cf087e02bc99591a896b3479452d914121d205945ac51f7937a476ea9a8b0496b32a947fd8b59172a296c21f91db23c605ea5acca5b2282033c8748165087e47dc5ac91dba3b600f4aed80a6a3ef2a947fd80cf21d210fc52d914102ca02bc8d4845d10ba497443980a7015600bc01e828523b647dc8f1844f23e60ff426d95d694b7296c87480cf087e0554a7c91ec95432a8442e4a5ba1d2033c21f8a5b08ad2d665528ffb0aca478c8f94a5b954a3fec01480cf16b247b4218809b015e46a4050823f21d2217c42e87ff24ba296c8fb943919f5498e226842c94b7217492e8aa51ff600a40678b5923da10c404d80af235213a4874843f14b647d48e9c85d24ba217c3ff828123a6231a52dc08127f6296a5accaa51ff643a4014843f16b247d49fe945d0eda45d48d4823f034a0a0493087ff046a0d2ca4f885d24ba02ac0b1816f29aa47ca930c43f24c12d66874843f16b2498642f949e96b3176c5528ffb0ad610fc4a187ff107e2d640d39175049a1674a42927910412d6621f91a9048e0a0422c85f110ba000c5ac5253a3c6476a89cc40523b51fde3fb8800a14b10bc2904d5d8a1a10b2599d4c523ed2a96552907d16664cc262dc03128312d1e26985068f5706942cc92528e031eac46287009677097c96d4b37885a2cbe1ec8b469627083c9de929a954b47943ec91ed08622c4c2ad856523e6138c597914102aa148423983df108e1ed45524b33806243a2597cafd21d12c4e08194ad21d12c1609693dc95d3035c62d4ac984de187a52fc40908a91f662b584790206051452f87b50fb2517a552d41121d12a0e0818a7b825a506a52dc8db23b528de0448a1ba8461eda504c85f2a3a43a24fbc27b291527ce26984411039277e2a4873e9397082ca4b49bd8aca11724d0c50508764a44ab5498388924a924a3c24b1fe124de10595ba926710c4a5d492181a2016241ad48d07c101561028241006220d402a4909850210fc22b94cf10be000c3ff888c919f05bc224856109a64b52436c43f293d20de0aa8a47248120d63d6925d0f5e1ffc931483385024984463482582de11243d2d32d13dd194622684510b81192e328841f0c951db621980a08e4f12542a846d38da61c022d6c52f2b29127e35582f686a30dfc17ec1bb05e10ae61999542816302c459b87a505722a943bf8b2e857302c459b82b901064af4541835d14b635644a38937010602c459b82b9257a2a0c1b0962b13050ae6b1782b9154a0a7c17e883311a2020c0588b37257a2a0c1c687a5227215dc589835116761d9459743518f4a1d14b09852b0a624afc4de42b981622cdc3d287810ed22c4c59d89df15060e5c15c89331342234c4de88250a620d440b290e285fb020c0588b37257a2a0c3d28745071a0f14194832d13ee2ccc9908b2e857302c459b87a50e8a1e043b4893316262cec4de83972c1d02c63d280b105722a943b98b2e85730ae458982fd032e251a17ec2b9162602c4041818f0b5a26f215cc0b110322a0c1c683630f4a1d143b688cf05fa2ccc41b868711761b0a058c727154a02c451b82b906c657fa15cc0b1146e1c9c55286f10f4a127c3c8878f0d9220d4194832b13ee251c0f882b913e520d624f8b13016228dc3938aa5106a0a7c0c78a08893f02c451b8b3b0e4e2a941c886cf0f4a) (q (ReplayFast.packedGroup 6 0x32a29a3c43908a907d60fa81f9063d36461778d90a527093c5044a19860e286280bc42f0c3258e4b088524963f093c0674a19860a0a7246eca192022158c80b457d86360a720a9c153252604f2197c5690df2589209ec6f9163d030e09e951308ea02243dd92af07c21a4c3d887b724b61efc40296fd2b620d34002800101864d1c11d805311ba0e642f0857d065e07ac0f4574f9dce3ba4341574d884e149aba5c43d22152d262ee8b488a171be428557498892519ab08c12b2c214d66a86858d26b15816b0283e093ef20f4423925d0f6a54344fb932eae8f5694862574582de520aba1d73b05ae0b6c1d092b512495d061d2864eae7f0ea4091573d828e033a9f4c44508a24fa2b9cc28f2e715cee17182e703bd5ce6148831eae6f4eb48c15735828e05247f9573382ca5cb2b70c2e32dc158a60819628ae6315d49bb52ff81121ee442f87b724ba10fc97f9337031a5532b79c141020627bca0387bb0b1a1ec43e9962980b25bccb14572f91a21caab96c34d29be0014089572b887e217c42e88610f7249743d88087266e0614a0457298dee0ef41c4572789de15d44c8572581de042ab91c72125c21d3c3a88c20ae4310f4a8d571f90ca53129fcc59d2d914d169fc9344ae3b0a2498b571b88922072b8cc017001e01dab8bc6a905ed5c560238400a67f4cfc9cf5713a83a126c201571181fe037ab87c5d90be95c3637a85f4a8cf00c4a33570b8d72192a1f5c45107d55c263ff8236a5ff022497f9408ae0f1adc35c8792ae0b10fc7f855eb889e1e543c886c90e6650741fe95eb07fd5c0e2ec92a0ae0310fca8d462f8e4218ba5a4c44b05122d2404453a1a77604a22f8c0890f7e1edc402925d274217c2b7fc2910e66192ab7ec34d027604649cc462f8b5e18ba452c7b9107e22924c3c47f130d5bee097816726a929ce37a8a72943f147c29284730256287ab7cc6b10d6618a2b7bc43d1fe12d1e2b08b46adeb0d3408c56f384020bac0f056f18bb24a5ab77c39f11295bb61ed81ab004d51462ba9450add7174467056e9893a131ab73c4e9025150c60979430adcb1a842d556e384a6534ab70c335063d571e21d95c6adbf10e4ae353c1aa664f029bec4d526f95b762399484adb7000c2f84e4d869a3932b35c4d508f259aa986c24d26195b66a22885ca69f0a0c2ee81a5269d5b5e3b48298aa7b54f49cf56d5893e24fcb69c6a50a455b461d083ccad9f0e8414a56cd84165262822c13102060bbc82256cb8b265b261f092b10bf55b1e0b396c6ac4f04c4b13487b8ac249bc0a5887aa90352043d75627acfa1fac3ef9626a5a3059c9688b04ad8f04c40cc546582064e7c23c814528c95b163c483d0ad870e943a056a38b5e00bcb514a6788e610c40aa84e90142299c29344e189c22162b60c85f13d55776384870f2bb95afe41e929aa9d34e7c23c814529d2210ab5ec6eb06b15aee0b384db0a795ae62df8402ad6f04c4b13c34d2c4d5ad621d951a94cf08fc5335493a92606f2b59c25d2b3d03ae44480eaad6306ac2c545d3880616bc2e9464187ae1902895c5db22555abe121927cad5b0a0cb2c56ab84020792b54c48d26ed08be11782aead4f0d340988caead4b1c3c28f56a38926100ab50c83f27015a7e2ec85f8a687097437d814b26855a7639b86eead370ee414182430559190632094c88ffb1ff4b3c4f4784823d1aa10c3152841223694e888cad33167412c930cad2f0b8c17381e4ad2b130425d851ead2710e421d91aead2315ac8e0568f89b6207ab46c59316615a2e0e895acad1315ac23c960ead0f17446195685986630c62e78c3092530b8c17386710cfe168c0f24485917a0ede494938084ff16d4b25427d8486567a0b8c3b702e20674069819e8203087410a831e81d709f413f879e817f02fc01f8101090a03aab41c86f116134fe15382a31a7d210612e8840ad0310e4a8d567f80de132a96bd2d708ad59f60b39674a8930804a24567b828649c2b3cc5db049a4d92205c59304b2546c205930ca5af4b5c1c9565984865962b25c5dd2c9559de01081deaceb04c4938566facde211494d53a98266040c06093a8ace709748e8526d848e49b2527c12d149d59c62e682aaacdf155c1c947fb8ff617eab36c2830c592c2658485f8905f20bc44e566b82661412b28d6510aee1c2438789871265031607780c5248159a621895f0a6ab0f0c2b3819c93e727cc380c4d30ac2051423c93548b37166c380566782aa13a429356658bb259723eec103160a04b406087dcacc7090c098834d1c9a4c0cb1356618aae17eab2fc16709b614eab2ec4db27162c12b2dc9431019207e098881eacb30ee4098834d055a0464405565787720d346ee5655828a11e49c3565382aa13a409253df89a615849ef565188620554b27c5772c8959362ce82590bed592e141862aac930f0c1585279886249e2b23d6450e1e4c1ab22c5250a4611fc9835643828e0672b20c56d2c7f0ef40ce55cb883a1044ae541cf83ba073a9e5c00d279558f617182e703cd4f4e01793d325bd4a4e949808cac770f5c20388feac731054213861cab3710bc30c959b0c3d58de23c94e0943f287c0465635887a10e48014a198aba15a480e454d94324e7a2a4c5490a9a132ab19c599034a20d2b18c6bb08054ec60d293b0a7c710bc9f1562f885e185c213851ea77b) (ReplayFast.packedGroup 6 0x40c085895515fa04b4772834d18822d9c62c8c55011e0bbc1b88edf18be0b2cb9d495584da517464881030866314c62e8edb006225540788f551e2d314e3ec81031dde10fc01895e528ce50640b18c5299233a0c21f8c9129f23a52648c2e505c63a340a18d8719223a1a6c3ce8d02860b9c171802d27fa079c0aa858d1d0a0f840b280c1069a539c41e4c9185de09246488d8702aa0d347424c5385ca0ba47888c531f05363610d97629b1310bc2ad856f0a3e1c447b34cc3885e4fea659c67f061e512c7c44cab8e6215d43c84c61825e23d647a80868fcf0b9c17483d726c1019e3f38f3700ce156c21d8b5908aa3ccc42f87b90fbe27bc5828eaf1e0e31760aa8c3e8fcf1f9c7708e8900ce156c5f7c10329591f9e62e843917de3ccc770949f10ce0b9417487cd0fce48e4a418f0702c6314e277812897df15c4033406980be01a453f4067861a0c0c1e580668da71a4436940679e56314c03382e505c62fbc5f58be117f20d941b4856f0ad62ef46018f412c063cca5f7cc531d5e051c0338bef0aca063c79b89ef0f6e3b8492e89fb29063a2462ed1e31e592fbe17282e317de0d745f24c539e560c3418183cb00ce0b941718c531e6615ac5f78be506ba2fe2629c067061a0c0c1e58f2b0286314c18882e502aa31745f78beb031e05e45c84c5d80ce0c3418183cb1e56050c6298155069a3c1a629c2e505c62dcc5b8835d16e930fe274962280cf0c0c18882e31e5632ac2b7856b0aca3d047998f37198606540c7819700ce0d741b1835f18ba02ec0858c3f0122314a62ec4e305c602dc2188cb31e761c4462e96951c0d019e79582e505c6019c6848ca5016e0c3418892e880cf0564181831105ca0dd41b880671e7602dc659810b18aa0244620406786060b9c18882e505d21c445478c610216019c02d8026998732ac2b58f330aca3cdc271856f1e823cac186830307960b941718cc31bee362421787110a4a383c1bf8df89b130b9418183111b1a3a24085810318bd330e65585651e6e15ac799856f1e823cac186830307960b8c6618d991e7602dc0a18ca7012209446c44d9989c60c3418183cb05c610bc38885251c060db4bc28d88998732ac2b58f330ade3d04795830d06060f2c17282e306ce0d941b48d990e22330c6fcd7851b25366665585651e6e02e46c6cf3b1967478cb408f2c99573cac186830307960b941718cab1bfe382c1b3836519765e146d04cab85ca0b8c6558df906e60dc465997851b3132ae171835d06c20d7c6c68cab2f0b024405b57838fd2066abc0c56b0aca42522c3c5870b855dfe3548682aefb48742b09222aef7123cb6a577986ba0662bbbc3bd0eb908ae11595bd0b4e078abacc41d0a4d57f62cc95fcae3f4ebc2ab971e9b2309246c856d581925d624f1c3392da9123620f8571091a278abbac65b2ee958be32d962e8d1b1a34270562f8aee1c44217962f2966185abbac7110c314e6e060939aaebf059c58284db2ebd17f60a182ef04c61bdc2fe545b8866516aae6c80110061f4c3f18ab12b9a5daab94d4652115001e003976aa63f001411e482fa63e50022fed729105e17f29c5d38b26e92c261a6813116112d1ea228879168d5dce35282faaee35cec1358928aedf16d440353b1a7622c12b2fc13b2a8d4ec6b2f87e71115201e2ee880727615db645e935d26753386a238076995b338464581b91959287650781b914395dae0a182ef01b14b560d292d48fcb136c09b834d034a177412487e5253d5da617781c2a4a30534177925101195cb6128972caecf4c0c08957658b3a4a3c42285570bb609342fb530d8b3a17649864ea99d523a9c18f576380565ceabb0c24920e15d7e3ef88850a79372e206853c9b93574c03e4d319b9234c42e78dcaaa5b4e042cc952caebb1af4265559b8f7220fc04383e107be04acacd557f8f2212fc3c6549789c610bc2b9957ea8bf525ca2f55fd85de57f2badc3a301de05f2abfc711143d2a562b58a94a7df15b490b4e51ac32033a490ce511c96173c6ad41178226045c00283eb881a08ea061c0c312424c541f597050a9a48621f5c92101864c540448b490f6e49749f79705244a47f4222803d24be50648a7921f09d215c41f553efa62a2484061832f01121eec95783e10b1a2d249f7802b043605043de87ef010a011c8f18405283e03fcb829225243e113c0b78d9d03365404abf8659244d549e097814722790cbe0618921262a5d6a061d3151242030c04487b910be43ec4de9109117a5612061d31521ca051c49080890f72217c3de92911f663bec77f952721f653144de910f2212113cbae9103065e030c88890b5092615d439884ef0a9d5d7604487b910be43ec4de9109298a443ca9384e30ae2124c9bb845d0ade4442badd3bf2e0a402aba8c6db024d4fbe9f79705230d5c4610d92df03c24ce41759710924324840a080870f72217cba8575988fa11c2490c921262a43ec4f787b910be05044de910923c623948784921a62a24840a093bf2c4a402a490c921047e4c54b798fb2aeaf138c4c857558432084c18f4921a62a24849df8fd92ea70504abb53bf80624cc2490cfb3218e2fcc0e0c20b27024efca038845108e000c3fc87b512420702ba8d51d163d2e065b685cd170148e60b2923926e5589621f930aac230f841ef959b8b1a11ccacd551385de))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c18680b705262d4477242dd80ce01a4119829f061a0c0c1e583b9016e2ef2119c06900ce044612282431d65039e2b594f908f21024a70408f887253e2034c1110866019c14f830f061a023c073829306060f2c03482811dbe3b94137824307720b72034c08104663c741dc8a311bbe01a45e742338052020417382e3256609bc0ef805d00e228cc53f411180ce0a7c04780e713f600a4186830302220f2c119829f061e0c3414982e51ec63b9c7a2843f0502474cb2b949f1e1631747ae423385ce0b8c21c94c31dfa3b9422b885f10ca250c408926d2d661634b5541119e3e530c76f40e780ce0a7c187830d0526023c12081a513f6020418183cb01ce0a041198111012228340348d7882230a7c186830307960c4417282e30db605e408883b91bba37641b38ca082230b947a28f0902ca4dbc683811118d908ce5e783b9090a3d12073c067053e0c34181824101ce023c1e584330052020417382e305d23b941dc82dd08c6024447d8c4117ee009c308806504662fea231c2e50db65a9c76d42dd8052020404e8d9f142a01a2110c3b911f5039e04789fb00ce09040d282dd081639f47b18efd007a236c14087c50f8e49743ff883f0f32213442e936507be0f84231954f137a17842ef869310b2039cb41408f98aa0c0c1878067053e023c1108bcd18c6314c78e820504822e7a631c23f00ce023c62a8bcd18a63c74102963298a7019c1dc8067011e31545e6829f061a0c0c1e5830f04420b945f58ba7069a08147828c5d28ca3c925e6c29f061a0c0c1e5830f044219fc33882e31d0e3a3412a83b9177a08cc6208bfb0c2216aa5e5c3b91429023e033829f0172019c14f830f061a0a4c959802d0cfe19c417382e3011e02040168c5314fe4acc017823f00ce0a7c18683030796318c17282e317962f345e7835d299e3b92631c2812a71314e033829f061a0c0c1e5830f18a60a4c1eb82e505c623dc47988fb11e20d741528e8d2b6e3d12630c3b912e9317e6368091171d31560338c53853e02e2621cc43031a061465d4c4398c606246214c4185ca0b8c5f0cbe117d60da46014233974e06e45f0408f8b46079a033c067011e08ca4fdc08113f508ce1198efd2dc63a8418683112536164c957926923da218477a8f012b0627ac7818eef107631740bc4b9185ca0ba4b734233818608ca4d2c2691b1908ce119843f134a2d9e21f94f8934b546c7c2495d834a5da2119c23312ba0c341888c5d086205e478a89a50f5a1fcca088e85015e00a4459809d1e123c1411f8a91834a0bbc54849a598ba10fc92e89a502de3c4c2718b671d0a15c44c890df1e152d9e62e8f15010219ec338830d060602bc01487e71e123c2ca398f1710763c6438b83cf0dee0ef460149a58102520c99b8f0b13f63a124aec43f12ba26947618891988210fc44849a5861a0c44086817902ca10fc06089a52be64dca4d2c08102ca10fc4d2925d28a6520c74a8f5d13f700a43f349a5825a059408687ad28223a54057815b16d525761868311021a05e40b282e50466257457e8e97015e2e441a68f5292bb10c4040816505ca25740578029172222cc3f3834d1e3a3d140d2947692bb059421f895d069a3a34018933728061f1a4aec16505ca2e444ae8e8d266e1f143ef89a5025a31c24d2c12b0182044a4aec13104a231c40488cf684675c04767408f80ce0c34188808f046604340bc895d1d42059408682e51d660d34098815718e125761868311021a05e44ae89fb134a3a0c6308ef509c619fc33d86710d0215c44c890732e9d269609789551dbe092c04387b910be26940b38ef508ba15bca4b8f02934b26941a68ee4934b0b944d28b911a16269c03449fb825e0c34188810d02f210fc0b289fb16ce08fc04587b724ba496c91e9483014e0004089834d1ea2478c7a24b6782ca10fc097810d13de1edc92e925b0156029c0008113045a055c63549fb825e05944fd830d062204340bc82e501662e441a68e8c92bb04bc4ae843f02ca27ec0438b670f6e3a54620d25d24b648e25b3c43f025e497c04387b724ba496c91e92391f06478c7ae495d9dde03044f787b724b656c47724233811e3104119895d16ce3c448ba8eda96cf27bc3dc885f02c60b94174812909de2d9c77795a51de92d9e21f816f29623e0a4aec16305ca0ba47508ea702de04a42778ec8846708cc75381610db5224642e949e84670c3418882e505c605044f787b70f7a49743f781610db605e47888edb16ce25745b58c6f18e2257c2b5843f0156520c053806904660674785802f103a0d7444884d31ea11b6e186831105ca0ba409086db2c453106033808f061a0c4417282e9188213a409481630302314c62a8c5f0a56361c21f8cb31da60a24af280aa996710fc4f787b70f72497442f80a7298a00bc6594c5598aa361e7508ee51e02324612796f698ab520c3e2925d0f7220fc62a4c5f8cfe19ec33886812e9e3ae47a28f6518b3093c5a44c5389d230fc09580831986114432b842f18a6316475094070b3216349c68ede98b3178cb0487b7107a315642e89ef07be5534239856f28823b5a629c67f0cf619c4340974f1d7210fc513956908e63622620c30f061a0c0c1888ea926563b6a5b3c30d061e0c441818ea9028202cc085940d1d0925561358d8c811f019c136945d19220c0c18882e505c6) (ReplayFast.packedGroup 6 0x436a744d06f1d1247340a080870f72217c4de91be9d1341bc0a091e3236a23948df4e7b88fe3d5a6fbc07d00f20114a2347059cf61c141059169005a51c46fb4e7b809e02e26fbd465238d1c168df95bb21b51c0e0f88e888ccb1c0c33287049b7b0e8c0c04dbb8ec61dd26b7c37f06da37da67fc74f1add33f667e8dbb19fe14dc6e34cfd9b7a33f42968d049b7b14bc2988dbc9bfb0d7c1bc83711bf939de7508e771cf638ba7a8c0b925653d16a0c8f41a94a26f276dc1671db52be61278af89d431c847504e278e9e389a369c3690da53cee0419278817f05ac05f421f8896087a79bc2412bdd3b862cf8ee098df0d046374f3389ca5b52796c4f12ef53cae07794389e4b019c7bb4f1d884e518a197c32f019d3c5e10596329e131b942164f05818204e4a834edf961a021a197cf091dbe0cbc83c4edf9dbe44f47848ff715fa439276fcf091fee3b7c78b855b0ad647a4499847302063c141ef91d7108e1ed4abc4f179e2e55348724f179e123fdc76f88610f625004782803723ad3c2678b91d721ca10fc78e8f09227a3c7eaed8c929e3b439421f90792ace4c2a784cf09019a439421f94f923d215c478cc40912653c5e78491e301993c560b181229e13439478491a51e2726f442e925d1e2310fc785c16f264d3c264de885f107e1f7c0619079015e0f7c23c91e92b5e2c1489e4f07887e00c4a5384549e0b3c147fb80af21ca56bc21f94f923d13c1608187d923d213a4872843f28ce52b40b1816f0ab626440664f03807a1cc42288f018c9e192413d85af278d3b7e8d280cf2b72439276dcb050aca04b408192c495f3094c12291a4819b438c06780cd20ee2be48ba91e695f3033c06690772a3a217c41f83e10b1a2be48f8843f2a3647bcb82823f085e4e3c76f4af9819e0334a029076819b438c0678af9087a3b6c8d180cd23de474ca6240cd819e2be476d91a3050a033411f843d04de45c4917934b100a4a74432880b08b23bd60c782ac9db7033411f8af904d209b48b891ef26964a74449944c819b033c57c843d019a00a476d91ef28ba1db48d18ef523ce055489d8ac582ca2b1477ed25d10ba531277acaf9019e10f4a7c4edb819e5c8457cc0cf21c610fc57c8ef508ad2be606790e3087e3bf48f384311db6468c8f880cd0052028409581552276059406784572a36219c8f787f118a62824b0c8af89deb033c21f8edb23463bd413791d323dd3bf60678b6721c53b6e06680cf28ba438c76d91ee9deb45c406790e31ddf10fc773c3b708ad3b962cc9604819b0334871450787c221fc2834ee1835631562de8c549dbf09148d148378f725b02066c0cd01663b847fa8031019e10fc76f91ef04da040ca008afd28ce1ec489d816310c2527c41b91e69dc302e40664edf819e438c76dc43f13ef546c06749cb840a5432066c0cd21c6272c8f79701019d272e067843f085e10cc8f394b120ed03367fa8edb2346272c066823f019e438c21f95db272647c432b938f13ee4f823cbc7b1255e4dfca8640cd819a41dc76f80ce819b3fd476d91a3139622cc8b880cd23e254a406740cd84da4e3c2c690e307c200c40d2883d01e24a2c0668796939747bc0678edb2346272c8b888b320ee094c76fd70521c5272e4e58ff49db73fd4067820f2b76438a76bc26f0c353b4e1ca82929d9f19241ca92f09d930f0c5044ec388962b1275cc10326012816502954e909f573c42785b50bb2110c3154eb38c7a0ebc39e4eaf801a005403c4ea9802e003c03c4ea19cee39ec7504ea7875a0a6a73dc74f1cf53a863a38e2c9cf71d5473d4e89875a55aa713c7470e9a389a743c2b5067a5b42741d38507c939f62c9859920b5382e22295e09c0f0514a134dff8e224b3a6fcc49d099537761de81a09bb30a1415645f184be0a042f84d99a3c602ca6c4c4ef01060f5c9314d87a4ae08f2685d5890c2d341e2ec967299775de406c4cb3815649640894caf89d613b421384510e621954a98861b0c921c34a434ca58ad6527c42f8add12864d0a566c24705024d7cb2d8acc870b323c0488bb482330d3408c8829070916260fb85890b89324e0b2948298e309049a74c6f8f0a15121bbcc9306ee31bc652835f194d31be1b88365195d31ae3a38c0298c75c8c6124c558bca162a2a3c5470a8610b2629c42f0e2254c2570c45115c103de23780f70195310601694c0979b1f7c08a4b9f861e0c0c11489ea96a3082ca864a0d887e4cba4f5c2e705c600b413781de90b35314a52934c8db709145a444638bc610bca6442dda4fa0a0c119cae5055501a6408884080cf01a4033885908c608cc0338a0d1dfa097c16e885f0f72022ca75812b0db63b6a16ec2dd141a26f477a89eb117a3b9a4f5c45d13d62d442718eee96a3156c2b794ed1e050b7603382dd10b12836033828110b308cc034806710b2091c1228ece90b301a4033829f046602dc187830d052609dc5db4693887e474c22c42dd85060b722efd2c70339118e1408ea0881311cca6e4367a80e022409594ee85bb0a04780423380ce08cc1dc8069053e0b741868303079602dc620860b17fd08ce0348067053e0b741388eb304660d9c7a28ee5273a04ac09786db1e110d9e015829f061e0c343f380b70526586c772423380d23acc03382331d1a02243db925d1dca10fc46442dd80ce01a411982dd053e)) (q (ReplayFast.packedGroup 6 0x33483a90e1065e11242f84b9d8256305460b4b99882210542aa4b979732306c5ce852d172d306e29785311835439619c89250795438e492833907420f2a86dc339004e574c015810a83f30e840fc96e09ce30ce473850cd8096113cb5c50778256278c40a504982424f2cae950478352078a7fbc413084614821c1d52720910dbe20b974c86d70dbc5fa836b178d0dbe1c1836f17753d3e46c80ce983314dcaca4b99984a306429b8b9899af1adc35c878a924b0ce44928cd18d3e24fa658ccd119620db464b49258672335c49282d1127e042c354806f2a0133966758ce51915249619c89250d5224fa63ac55318ea0332665cc830b9e332a673c4710dde1a0a618c6b9074a5b82492d047058e574c66b92df067230c44928aa5021530c619c893f0cd20b8cab792b503523fda492c33902160ce449f8669208e0b1cae98cd7279630c4492906f05c600ac8a081a92dc24ad41d284c1080a16247a78f3f0242339c4f1881519bd411e61895d319ae0b5c49281db1851392e03183f7009930c67258cd7057a411c6188bb0a08f0e8435d81fb2dc13b1e66e8178886b181421a4e4b924a0bdc3548c2a924b249466bccd72ba533f6227864f084e4f5495148af915e392a66bc21b191f0ce40854925991e249419c806f02152b5666b8b4a924b0ce449f866d0b1a2b541638ca9191e042c20285c5062624942e084c10f4e1e2c39895d304d609a406190470b26423c81a870521092b56ae98ad5001e3fda56acc8f0982574c2c681e303524f2c6478ad520de3b1cab78925062e0e941d0974319fa274c20285891e7e3d3ea2e809d0cba104420b86529e7f0584b73815699fb163496f93cb2dda078c24f82e326f2048467e8f4f2da63cfa67ec5a7095e195c83b8cfd0b260cbc824c131209133f62a9952720f2094c67e5079828e033283bc55318ea030c823c59321393cfe7a7931b1e7e4c1c290842f0ca619727a7c81517013b1e17192b50cd20bda6a7d315065d323e2c6950105a23b1a63ecd4f1902323c1b68c7c9a9f154c8238cfd07060dac6a74ec7981e17445d44eb7990617446674e71927e19bc0654ad5893e10642148ad51ce21e9c29382d29ce326342e8896099cf39c46154c8d99ce17346464e718b9e2eb266ed7510241335e2e889fe995332a491f8e7099ab140427f8ae6982b140427f8c1482930524763814b1d6d05260a481471e9d31de1cf835498eb31d463b8cd50a6e337263bc5310a5e335a63acc7718ea14b463d506f86720e7c49f866b06a9305e5c38c1709fa308a133d06f04b6099c8e4506fa0d2097484e5061895e0ffc24e4ff7867224fc08586a922813f7e0e792dc9d4f07c475346d98db2234414194b69f1322f49ae954e9ea741bc8d08f53233a033c7c49061219a00f47a28ff701993e26866932b019d3d4e7c48fdf080a3d4a7c4d0cd019e040c7c49467295a2bf40b1816f0ab6449431280cc9ea741bc8d08f53019e011c8f180cd0aca41dc83080292b5e01dc89290cd01fe04b40b2923d2f0541de06791e3019a15947c495f4a0df033c5b390cc9ea7033c866843f1ea653e48d04f838bae187a7a9c0cf1f0a418405c90cd1ea63e0c7fbcf890ae2115c42f885d107e49741ef8c9308e624cc8924f53a19a03340678f891ea63fd6a8d832e9fdb1bc4b4f4f89887e43327c2c085016d3e0e8f1919c9ea710fc2178705233a05640b789bd10ba497405591db1ea5041621f975f0e4a04127bbd25d103a029c26894fc9ecb05bcba446d5807a1b5499d4f63807a4f2241bc837295d3d4e89284e927f60a248d34f01807a11147804eb58bc610c40aa84e904da195c52385810c3913860b78ec287bb033c98a8f630bb63ad47588593087240ac01e84571ea63d1442f885d021a250c41f935b109217d41ee84f908c214a434786d10b6613827b1d31520e11b96372873a9eab10bc27187112b2e1494239812b144d053e23c814e864315ac926949e809301241904f53a05640fc8388f43887e3c7a39ac735075a155279fc4172971203e406880f0fea1ec4a494e899d1245841078fd49d13081c1058fe49cdf0d34b5b81a52606537a056c0ad24ae08d26b6c5dd26d935ae8ac816f2169213e144884e997719f433b84f4995332a46b585cb1ad932a62e885cf1cdd224621f8890988b15ac59bd2d910d92ba6a4194a5268d17fe38585ff0e262cda3edc12f0fb5290e9ed885e8fb748f43db95628e0b00f47a246d5a6ba5472312c4ef132115fe43c938689bf109cb0444dd849a4d2a08ac1151fda436c26e8afd226513767a9906f022a1c147f6405380a622943d74115a1b628245219133018204b48df8f431e7e059408291cd23c646d4a3b8c930f8a1f1c3e487d10fbe20fc42687ef022a044c1ef83e12a9e137c26e8cbb08f615fc0729272820b059421f80c1025a1594582923d2cba5d7ca8387e30fd21b541cd86250f92066ca5b9419020a1f6c46a4a43a37e3d548e38e8921b610fc0aa84e90862290c2ad84090a41290e8df8f55238e3a2486d843f005210c4af8815509d2553442f885d107e49741ef84731266149c2b891cd1e8a05bc017803d015646d42028ae909560ff42278a4295d301ec7ae8c4501a62ba2622cc4501aa32a27aec33703a225ea7aad39f255e21848df886d21b53d4e0428e89a0de3a247f693310062) (q (ReplayFast.packedGroup 6 0x5402d8157001e2494031836f8be255d4aae41cd839a323467141cd812a321c2e58c88812b173c2e88cde80c7005402d81570f4e127c492836f2d8a148c738800f21ca0e8c18b8c3120de0ce4a21809507ee171c3428063009a0fd463a81cd18fa173c65a8ce906da326a342c3390d524b740ee849f05c63f7cb768423084a12bc67345c7931a171c4b043f9883657621fbc6a905c61c542c1939707ae0fdc1f986311fbe10a4673409586721aa4a2189250f4e005402d8157001e025454e93972a620f421b7c01500b6055c738800f21ca0c5c871849f06720dbc354827725b90dbea8087a718622494260878b07a109de61882e303ae339438a858304ed0b4e5bc86891709073665b8cef06da327202dc0151ce243941d1838b18622494837849f0102016c27b84311ab20bdc64783d10cde1a1434f86a92ba600ac3a285771eae50bc1b7878b0846109c56482d321b6073404e806f07f2033443d88af0ba2357c6a5836d1a5922be70a8e5506da36ca43dce471c260db46d743f98cbe188c1fc88af0a62392443d88b58ba23582457cd1510f61744679487b9a3214c472b43f99c7e384471e887b1b590b4e02380632dd109de67e85c2812b332c667405b867200540ad8e71001e574c49f810b005a19b434f86a900b6104c13b80950132562c2f84095805a074404a8079008e0b4a13bc02d0102018c0378027039a026202dc339021624fc354869f0cda574c016808106de028404d81cd00de016c86d83d705a5005600790e5074630c4492906f093e00542eb8417084e04940948d5905ee323c00683d10cd619b434f86a92ba650bc0b0836f279608fc91d826f1d5e17b426084af116a2e5c0668b89173a4a849154015801e43941d1838b21c630c4492906f093e005420a81250252356417b8c8f07a21a14336869f0d52574c3a283f902c213dc2bb94410f1609dc05b93cb00e6197c311827718222efc57c88af0be60cbc121906a915f2fc4617887b86da548a1fcc00d01fe05542198093012e4f2c03983f907a21044457832f17322e044f143f987a210441da83f9115e2e6460886fb10f609745df487b90f630b48e0487ba36e21ec8dc48af8f1239044e0836a87f30f441da83f90f1230d461485f317850fe6219878b1732305c3494015801e43941d190e31862249424f83b501fe00546ac82f7191e0f44336869f0d52574c01588af0f16099c0b0836f07f22b24197865f182e2cac3494c178bde305c32f80cd165711445954c17819e157496495a487f3099c015808301fe305c1eb8625008e101403c84c71aae48ec1fc861f085a134460d8b8110f631cc86a8b67237131ce37d825d08f236e25c0cb5922122e048e44c1b9836278e915910313c6470a60dcc1b185a46dc4f190f6985b164c2b28e34983744048e092170b2610fc9ab4c1780560b4c2e2806f095e02749598553172e197c329843717122e7490b951b24552e7637d80e7243d2e266168c390ba20e125c0c243050235ec6c184fb1af9278e121828119ea36142988d7c915f249400a8c8f2ba60bdc354802b0d3e0f443c484c10aee0584a80836f83a2562c04e42d38b8a355a133c4e90a3d005649280152d8a0b4c19c90e5074624fc354869f001e30c413388af2b16334c1b7853118e522be5be8b6b0a622e22133c2d320de43941d18121067224fc354869f2ba600343d394d5001e249406682670be11c6e38d83968be33adc664426786720744050861f0452099c0368b6e85a741bc87283a3024a0ce449f86a90cda574c3d3800f124a0b4c30f81d107a2042ca8b806f080a17245c08b7e86df336c66c85d119090b4e83790e507460ce4492810b067224fc3548121001a01bc039809b04ee412200ad0e320de43941d18125083a048400a8339127e1aa434f866d0f4e30c4492864f07a21e2c26084ab06dd003e87283a321c630c4492906f067204ac16983d10f121e1c0078121024a24fc2558015083a109c33686a90982193c1b7c3fd0b920dae4578e42801f0b4c49283d10f021e2409590e31862127c19c8e7106de02041b58425082e17c40508009001e436a2f8cb9d2ba50dae19c849f124a30c487182d307a21e243c0836f0f0e278c1b59443182a15dc2f84c158866185a1b5ce7106d5278e19c849f124a30c487182d307a21e243c0836f1ce21e1c4f1836b867204ac04095d3005a028404c8413017201b402d8fdf06d5278e49289e3173b0ce4a21892505a60f443c4878703a21304a8049e38bde09ca1b7c12b102a0dbc5ce864f13c64e94a21842f0c392e76208975893c709dc1c189e304a204c45ce8d7f028e40f25cec1472095278e7a982471afe44fc097907a87070e0c19745f18be2052c19745f1865e04c48ab436baa0201bc05c42d3924a0f4487283a3186241bc3d383392ba6042c015812b13c60b4c1b5805b0be202dcae9812b27fa05140a186939ea60334870832f019e159434945f18256278cae994d5173239c440a80a1039a009c20d84230aa90daeae98339021600ac09589e306d653545cc809b10290daeae98339021600ac09589e305a624fc34f866f093e0dac04d8099082610540e681251ce2436c03180472af50dae24f8b9d067224fc34f878b0cda19bc09589e320ee04840928015083a0dac32a85c320c22e5c066814721290dae13b836b1ea6) (ReplayFast.packedGroup 6 0x12e02585bf07fd309e2c693a4846708cc79b4c1b806254343e18cfa954b011c2028aa49833176c12891d097d315a422e4b4d88a219545a64bdd805a026a38bc2df071e49ac55c45178a2e35721d7c3af0dba532c14c871908c61c5a5ecc3330d0e585a0bfc689183205fc3614bd5868215125d6c3a525e127de4fb832e95731a441ba82f08a2b14542bc48d78a6e0e7460c961d10de235a19dc69f06752a2608f835281f703eca954a2385820f424aac6e50eea187233fc58d2e2119ee0068122853b10fc21e9036852b163451142278cf63c944aa806717662ae475e826d1dd6089c0168a88844f19ec792806715723af45d9826d0866255415e867f0ce20c3c186830305ca3c842d48227041616649c78d4d052a0a741168d40957319ec0338bb31e4a25543d58f2104d65bca544cbb32ee258f41009358934b082c9b84955857a2e02494d25d18b5216e2ec844b10b519ee03380cf00ce17bc33d8929106a3c82494cbb30cfe19c401682690b4658f241ac25105cd19ee03393151d790b9e0d2859d0bb64a3c9fc928b108a0da48f942bd92520c3415e8623061e0a74132867f0ce216a40338eeb1e420a242cc8df2857b2ae45d982bd00ce3c947bd945d12aa178c75e8f21034a092c8f18f2108a2099433f8671061e0c0c2d485c50b32192441a87310402151465442bd8bde2ae45d9867f0ce2019c5448ebd134a16ac790859d05ce0af406742e780ce17bc33d86710d0231747b6871d019e1bec24082e69513019c77582e505d24c4c3db925d151213bc09481632906478c7ac4a8980ce3bac186831102f23c3c0b28a889573019c55c8f7296933af44fd8f5895730c44186818100ce3bac0b78a89951224a65d98955043600ac4944a8984ca19fc3388f210b52166468f4a2f8aea2a22403c4b909661e522cac7252ebd0af6775830d06220b941718f0f02f205941a682ef1a110a5669a826580ce099414a8f2f0557090c067429584ca19ec338830f061a0c0c18882950556195c32d80670cea3dec39e85451efe3c841258ebd28ba3a44113810b0416040c6258c4f189a189c3a78c47057a3122155c29504ca3c9403382aa85cf11e472e42ab849a3c8214ac29500ce099411f8f250cfe19c417382e3262a168c75e802d03cd0a56132823f1b1a195c0338e911ef61774775844b05124e4ca2b93930f8a1f1c41f87b1175a0f82132cb4900ce2f5414a8eeb0896099475e89fb134a3d6479082892edd09960338eeb16922f5414a8a2f1e424f9c40287bf0556099479242ab80ce2f54775828908960a545a48a2f1e42201c2d7830d0b2a0c3c14e86710606196c2a285b5055610147ac4a2f8bba255410d8f25145e163406785f7113a1f0455c4b4997aa019c7758bd916923af25ecc0670b2a19d414a867f0ce20c3c1818bd90a8a2fa40d885a9044e2f7413685991a612f765ec8bdc97d32f6414a8be917bb2f747924be99e424acc16789ea97bb16542f7865c97b32f5414a865b2e063c925eac5951783019c7bd4bad8b9a54325c4cbd517b21d345ee42ab9bd235e46f686070b96379a14ac0671e5e16547bd829504023bac142844b2bc20aac018803d101a3a447ac87b913f6022475e4a858b6a2b3a517c02b2d2d0a565d982950b2a019c1078e91175a197a14acbb300ce165432f85951ef6165433a830f061a0b8c14182951a6e34946a186071a82172c69d8d45098a12e462380d51a7916565428067145e165432b8b9f1e422e0479780551dd52a164138f248b4b49b44d488c68b2b019c5428be91e4a19fc1878a2f13f6171433883031e5e02bc32c89a50a8a16947908595184e2f0461582c30b9e2e2260bc0671eb12a1651789fb14de2a140338f5916562eb401e8e0a950b27ec79280671eb22cac93287cb102221040674a2f945e29be0338eea945f305c5378bf50502019c5178f59007a111446d95e10f8a2eb43dc93831e4928be60b8a6f17ea019c187830d053e0a4c14082e5150a3c8401587e7010628bc787834d019d29be5fa8c1700ce2cac5378e90982f2fa45fa93151e492fd60338ebc97e30a04936965b05552fa632b8bb380ce3cba5d7c7ff26c92eb603382e705c608041038f2100564b2c0ef4b9da3c249b25ccc5cb12292e265d98baf0b962eb25c0c0671d212cae1408eea95f32fa41ae8bf4959b0e64071835a953b00c40784a8d9842308c3a38c249447288c1f249e38ade58124c6c3d90826149424049778dde2cba4b0c2d107a524961d082bd07a5018e031824504964582457d1890496424243dc6e7250d10d601584348d0b176c56645f1887e519a2e3d1bb0482461a1b7c21b06dd148e2268406893f10a42118026886b0854823442b80521db2065c0f7019611ac263436f80564b7c03c4277951a15e20e4c43b1dcd01ae7c8820b209d018e833824120ad018620c842b0c3d016e60795451811003e19c8925001e0c4c1e540158a620e74b0e400f8672334400a805b02ae39c40078925067201840318419082601ac7ef836e80d7003c00a8e7100b6055c492806100d6073472585f080d70ce424f906f21ca0c5c00780151ce2016c0ab87a7124a018403190e30d524b74a21806b0982148c21a827680d7320c6588ca3192e0a847a940618672088c95b806b00c201cc0e483f487ef2614058802687eb25dc4bc802680c7)))) (q (q (ReplayFast.packedGroup 6 0x1c440ee800d083a145c28c858107a24af41bb45178c1e180400580110056107439e83f10e22180c30881d905ae04540168f53001a04442a5815f0a2e093c6e78dd10e9a370a28bd02920da0a245c443f1801a180c308860f0c02002c008802d005604442a5871102be076414f83f109d202d42c0851907a2148c504851704623e821f8c29f001a180c308860f0c02002c008802d005604442a58711257a0fc22a5c70b0b3e1a8435b84b92b4e4c1c256847087e30f441f8451784b62f0a1f8c6110c021634301860f00160044016802b03ba1c440af81d907e228242918517086e4afc06745238a46152c1538e2b1c461d34717454b9b9e36943ac8dc28a47334c6a943f186ee144439e824307e2148c6cd820f1a4e0d746954523a0463e847e582832df90fc61dd8da482231c441728303061a26641f88227053e31bc08883cd1d1a3a6c74283bb1b290fc6181868106222e442748c3f085a146c28c810b0996152c1f8849c82bf1844301858d02be191438885228c8b0c3436e801100161cfc14c84630a4700ac016822718de39fc3288e9482bf191436e86b903ba00ac0ec802d0022002c2cf86010c1e184435086030b1a569c29186750e7a134437084f108d2057c98387188463083c5d8415f8de21c443b4815f248e0ddc0668815280e41d481f91550a0e30bc99f937d08f208c42978db68e7b4c7420346758dba1ae4016800d0cea1dd4a5f874307561c449d08c6702be205467245238d7221ec291842c8ca309149a24645805a1634616860f0ca21b7435c81d90b3e180435086030c8a569a328c6dd005a167c300860f0d42163432887390e621cf4616c0671d7a30b411346518c02183c0ec859f0d42180c32889210ceb1d8c4cc83050531194635c8011001619d4328887b0859191636e86451b761dd43a18c67124119160168011001633bc67f87110ec62484322842d09e2057c40a8ccc99ff1b7439e8313060a17144cc892099df002c004844f07fa11b49fd473da996004400586b90e7a21eca634cd39ae233fc3a884bf1ac931be027829f06060c3c5cf8229041e044469a4c2d848a4a62370c6bd0dc230b2633c3130e66170a520c04703fa171250dca1b13dd288e4c4960c919b182c3bb871e85ff14b446892c32c3a0bfca9048b58dc61c72437c69b0b451a7e5208755147d1a2e10e802b00fa3aa419c81de871705040a2907486a3038c1c7835a86031a1c3a986c285e31dec5ea40e981d231bc72942ed823e22b2074c69f1c1203a4633869d01aa38c2074c4c31c7e0bc468d80e9031e3872074c69d1c621a7c70482f11a361a6472c86c5098638fc2588e3301d216b4435881710de14bc2a986b505be1a6c724838b1be20e641768351060236d40f58a231ac10bb617680cc85e31b1436382f12c1a3872178c69d1c620bc407786991cb21a7c704869b1c920c8c55c81b91ac2562c60942f18d3239642618e3f09f61ea446686c50d36392434f8e090d323964ab78e1d06ea0bc42c9866481d3038c0748c67096238ca1c5c3a106822f54336869b0716358415a83d2871739242e68e5329b2393a178c3470986266471f87571cb109d672b82751c120bc419c838b1b6a510c724968b11690e2e1788e5704ea382470e8e3f0eb20e2c6ac878f14110e2e1bc8d591cb10bc671f8e1d032e319a13ace571c7e38743ac95911c3a38fc13a819519a509d645f88391cae065c6338d090eb20cb413a818f078a227c68d838b1c2e03bc68a42759cae0cb43458d091172205c17881b1032e319c14f8c132b1e358467781b51ca639246da8607012209d268ac11f02f134261b9837506ba334c72c8e1706ae063c68d4cfd8a363552160c33d05820f32679c33d05820f2a677c5d11cad33a619a83ca99cf138c2924ce3aa66022a66fd41d080524be06b80d3125d2b3635981ef1599336e4c48a3c83f719240fd864e99b31cc432c9377095a1e4a668c5890b8a0f6c013450b8ada142a23ec711085e196c135962f0c3a58e42d093ed08fa5102642c5a92b85320e6428c82999f10fc48b4ccb9cc639943aa8e22996f10142de95be9843308c610875517f132d621f93c0996318d43c74ca3abda116214ac4730529326e2ec881c87f71af435d83fa992f217c11f959a991b39ac73687551c51322632b94cc990f0c2418281808da71d4c27d86d2990b32146d487471b4d32163a7874b1ba5320e6eb8dab0eaa375263ec3e70b6a56f47394c75880e285a639c7070e1a2cba627c843252221142ab81510df6142420685f494bf030426a8479273e20f4421925b0faa4a44a7245078c3a186c378858d0a0d21f621880a08a07210c957929110c2297c281487988f2141443c887d103a4abc2eb938926811db6136876c989b134cb8d45f1819e17c45b3d16f16ce42f24fbc5db2e3517c606790bd087e17c40578fcf189a09b44fb45f1a17a313c88b95af02aa51c47e7800d020617c2627d0bd087e313c7e7945d1fe9313e57e90bc989b040c57e911702aa59a400680cf0be349040b185f0989713bc091457fa88a15fa4d0c55d09a626821b7c21b06de3aa403e971703bd137e228883d09be30c2624c58d2281096612c82052bbd311ea4194a511792f365e687c4986320f495795a110c2156c9a34c2fa4aa4cf2616c46d2b4d30ae2b98f548f2f00c43cb87c72a75) (q (ReplayFast.packedGroup 6 0x30b455549ff8b9a27fa6a2c6b90dba2cba6a1cab30b962a9a55cc32315713506212841b124b254419e89250ca5345668a8aca9a7b297457580d5129134ee2e78ad69a6f13ec4c04d3587ae01c42034d2d95ae2b6c3a38ade8d3f1a7c5184d279a4e28a2501ca03140d349e5ab8379156531d663a88ea9a4b0f6c01280110c42347e34d85a89a37101c68cc4c500e934562e58ad6947f08b451f4d0996962cfc2e789fe8ce30c0c338854499ff33fc5a24a21945228842e789d4940727943aa8a0299ff2d043aa8aaa99df2d14671cb570b9e281a669d447267131f656b8bcb8b9e2b3a54eca9715ae1d5456d42e796a62d2c3a78aae84432d3c5a58755155d057e58e8b4f0ea62d2a073c3d70442039c844815f07ae088487a82e724265c0490042e787ae039c11090890836104c7b383db084a3da400f82e7276e482487a917524010b9e1eb82e7084a104c30f8c890b1a48548f69200946f1f143ef87ff2e5908860738a9d044240e401e8f45214210e4211841b18fa426c2b895a12a6d057e0af8a36953b5b7c1104a37822a0b9c5e58a088443039c84990ff007a497c8a98cd3011228dc3db922324ba0884a4180230846058c09480e708362a740b04cd381ce4a4c8494bcb87a22f2a63ec08f212529eeb358a7b031a4dd263ac5cf12292a0654089bb032e26aa61fc03d146d30b64e089e485cf08fc17380e707ae30b4617d0f5087e4224504814719c530b607382e7047e108c20d8023087245b422b903910ba00f47a2925d1092428464994832a9e41340b184832855306e35281e485cf08fc07390931412051c04687bb255e0b9c08a80c307c209ac2cc918a953b15c497642e79412039c14f83b907a202dc47d422181ce424c1eb92010846008c92f94831e2a454a073c42300460f5c07392010442489c54e90ff05ce045460d809114120f441dc89750262454c093834b2649306e173811501ce08849138a0907a20ee412e8a1485cf28240738221244e0f5c54e80af05ce094463a42e7847e09a41734a9d81ce088491384130022027411f8a9d11660b9e8c582e714112a76073811507a223ec542c3b9019d08860088a8528b62a741108114950b0f5c073920107b6306c0578c2d0cae101c2e08a85245130b60738c1b21fe0f5c1368f7f1f024804212841307b6007c20d861b0c3a163435092f90e321b7478083e128ea48a260dc1151836024450483d1077230fa60dc11514120f441dc8c2c953b0044a2d83d0905f29241b48a748443088450440e7985e0454073945d07ae306c87a8fb7006e20bc54e4c1b985e0454073945d07ae10fc60d9005153a20f442392af24ba1ed443093372812063422a4c1b985e0454073945d153a00f47a28423083620f442392af186249743da8861203a520c9a3818d2af12a76617811501ce5174136801128b60f5c212841307b60f842c6938f0c360b3c2e0840713d209de2e68ace81cf30bc08a841304ee31040958a9d01ce306a54ecc2f022a104c13b88b3015e09a462083d702aa2a74888968121e92a761eb8a9d200a3d0c7e54a9d87ae0f6c0128011153a16340f381e306760b3c4e0840706d52a760818a9c98370f5c9199681241109de5048277049209448cd427787ae30bc08a8277015e31d413b8c2f022a0b240488c1b131531be637835f06c628aa637ca1506da2ada547ca8f142a0d945244a8f86be0d745074a81831a062c55149a7934e2a040c689309447288c508837f151d288e1b28369145509de20980110136282413b8a8918de23dc47d9541144623cca3883690e3e246213bcc2f022a104c008809d1412239c13b88f719a631f447d4cd383160d74677427791ce30bc08a84130022282404d92a919a623ec0c5827719df237cae988f299a7104c008809d18fb0b1c488427791ce108c01280110032106c011818f03160dd448288df1232146413b4c6f8826004404d8a8911ee0d8c1ae891911e61c7c4bd8155131130fe0a18974950f1aec18b831b0d722a1a617c29f07a228241dc88fb185e306c4ba4c2f812230b61218a149837050c5044b91841e306a52fc13714bd2e2635085a28c030014001925b24ba1802529c30914a5214642e8743a4ba1cf6144951e8dc3020c2748cc28d030ba4a054441888200f40b780a70ceb5094938413d829604f2328c0470c8b1014a0f460182ca581a174c2e90192569a2bec307127e50a22a5c38b0a950446088802d0c060e2c2a5802b005a02ca2a5c1611705148e21d961e8717050c1c5451783f61c5432441d98d760762289c4ed2b4d1436ad383f1930e4f72088c111005600b430182d7816630320eec5190a1a16020ecc6b71241057e504825b02290446016802b0166180c308860f0c02002c008802d00560444385871103b2003416b841d03ba1cf40af8513094e11c4ad3830b062e0c6c1e782db0535057e30786010016004401582d7083a1cf42cf81dd29ae00342c686030c2200b4088854b0e161c440af81d907e2569c4c393b527ba11c40958483091e501c28b8f9f210e40dcaa788510f6a504228bc5172112420c39294bb1ae2173c73c45178b6a4fcc42887b50a2e39d463e874d1cc1145e7d0941120710fc618b857c85af180c35086110c1e18040058011005a00ac08880090b3e10b437093072c62101a0eec3f10c0618440ec82d71ea6) (ReplayFast.packedGroup 6 0x109420987830966245448082b9116e035446888f31c8a5a2c17c86230c3e197a68cc8ff01d21e243c2833d16be0b0c01280110032008c0398915120a237c1998301116e234400a8a3d11cd33fe31394b696bf03a45af80e9123a1dc467188ff00e70f5c0394ce3804a004400c802319c501ce039840699c723ec482819711bd2d7e3b9891c81a7034c0748ab683df03a40f78b5e8587338c48c80e91222104c008865b058658ec04e821b07aa242c0618e7c99c7338c48a8b11ac76004400c8b1099c7246407489110d7e0f6c1eb86590b822872588cd1900f114be2978b10996f0dd41b18a44871b0e341b183c4995f0f6c68f448d89ca12324b0c31112c11a761d2869c8c0304bc30042ff8e920bfa63ec2431c992bce15f92ea90f71ae443d4ac988662b22573c3791add00563a48014953b113c65b4a3f8ae25d5a514c2b71d4d0bc634c82f08097113c0254a03874a5b5a074c6f101d127e6b8395ea93ab1114781499584a25cca4c6c4152c8d25e620a8cae891b19e4246497784c249424b0c3092e25253620b8f1c927710f422d457b825a4b42110cc5d2ca107160a59640837709540e2415f923203a611080e701d206ec0af894d05a200940088019004624543a98904837706ec260857a92372a2c51f8a288af706ec2bd8221002200641eb893b12a2246a49dc57b044207bc49d894d87a2088249dc2d11239246e1e882d1127515ee11081ef16a60e942bd929514c915ee0dd857b0982253a2bdc57b03751c5e06a8af28af703546b041bb95a603a411080e70376254469641bb81d206ec4f48a2518f906ee0748d2d01cd06d60da89f913ba06ec4ea40e981d208841a081ef132a2d4a074c22103de15ec38b80e9098a12e44ad80d515fd1c5e1a0891b12a20b4447f82d1002200641eb8d1a8af708841a0857b03de206c538457b932a088606987170af624d41108a49152e12e434f471781a62acc073822114921d4c5518a9d098212cc49a869f81aa2a6a110c81b01a6039c11081ef15761a7c3548a251a8633fa34fc6b905c62cbc1108ab3144a33fc6a1958903ae173c501457b898a2a5a0f7c0d301ce1c840f78d8d0af61d1c55980e70e8e0f4416889148d3b10942118317073e25da2bdc69d0af62d140f78ce28d3b034c55b80e703de1c844a68d8c8af707bc0698ab701ce1c846c683db07ae171448c8313060e258213bc5d1167107be0f78277098a12e44ab881b15f60354536427795b607be073874903de131425f84b9128a206c57380d514b107be073874903de2b1c25a8abe83df039c3a48ac70986206c49c80d51499034e07383b501a61c843a58dbb04ee357a069c1ef01ce0ed454e80d303de2d5c07383b504422d7c5128cff0b9e280c69a891883df034c0f78b2504ef12fc56d41ef81a62b6c262819712ad034e073875701a61a7c0f782771ae236e4759866b125625e213bc1ef01a61a7c25a82771aa612fc0db8adf09523acc33586cd0dd2130c49589e9157e2b2c49c8ac314f22b3c19481ed0d1e039435a845f05c20e342bd427789862714579894f01aa206c53241ef81a61a7c0f7869d0e2e09dc25f8ade84ef109420d83d7192a12fc13b88ab138a193213bcad313d22b2c31a82768e2f12fc56f898d0cd624aa34ec0e70eae1a740738db912f235c20f7c0d30d3e039c3ab81ef1ae236e438b897992f22c544e2cacd1a4925e64fa8a250b9a2c6238bc0e70eae1a7640d892b14b21a745738ac7098a03544a241ef81a61a7c1ed83d7138a12fc4bc823f1a4a12d46ae881b1382130c69e8a33135e2b3c52689390d6607bc19181bb01c61c5a6aec0d3138a25e411f869f1a4a12fc2618d5d15be27a451282769abb26fc0c589489a4b57ec69249c58d3e2714261818b129d354e25f8ad292f3034c34f84bf12f2034c34f84bf142e277c47f4acd8c0e21ba1a8c32b07b60f5c1a88acd03d624344e088ea9a9b0f6c1eb8d4c8d3f039c3aa898f0d3e2a2c9548d5e8d3f039c3aa80e71aa61a7c07383b50442245415f86608d3f0ed434f82209aa7357c1da82210c7a1a7e34f891513be08b451449df85925e124c6c3b113bd034e4c6881b01ce1d541da8d5d1b9e374c57b80d31aa6130454e4dd387b21aac2404dcf8256039c6ae84230826149c25b819112a5263609580e70eae373c4c6892f0986296406b8ae69b9f1d541da8d5d14d2034406b8d53096e2bda497c92f14a2034449e498d896a26326ddcd7115762adc3a48aa29b37366c55746718ce235126dccb4f0eae2c725adcb5b25e9357e6af87550e9e2d7a6dbc6b90dba09945974db587b646a2437c3db10dd36ce58e8759169536be2e889f496b72d6c594874f16412d6e3ac875116b5366e5a98751163916ae35485aa9b2b0f6c2d14d8d96962d4c3a38b4e9aff1d345a5498d88461a744c64c1b804a00443508c1a9af3109420d8d4b87425d0256ac4130022026c16280a0858f0b1c1e84a9987420a4a512c3db07ae352a50ecc75121927864ea89e1045a27622f9ca25166217cc5a7463995aa2cc20dbc3db07ae18e454c41b5943a06d40db8a5c9ae335c45af8751164935c63ab874b165135766ae8b570eb22c926b0c4b315e5357e5ad874b16ad0a661d882989abb1d543ab8b209aa7254c3aa89349a9b2b3c4e089e89a9718d42e04809860e2022616c3db07ae))) (q (ReplayFast.packedGroup 6 0x220c367924f157e065c25e8938802b506c00a852b0a5a26bc6718ac281e70c8c07981b707360e943b4927515a609946a286a30d32133a1cdc0f306462b1c56f8ad30efe039c3a682f115ad0cc605080b6836f03cc03982bb058a28cc50b96ef045a29e2079cadb01d203cc3b98ad281e72b6c074832301e627a40db839d159d06de1e28adb01d21afc56f8ac7158614b456d86cf01d21d1456b878b066206dc1808a33116e0e6cb9743c595b62b7c36780e90e8a2b1c1e28acf0d7e2b5c3c58331036e0c0451988b70736234439580150a56338c4d746bf8f0a22e21e2cadb01d20e7669d878515a503ce56d8adf0d9e03a43a28323158e080419e8ad304ca1e146a68ad70d0e0e7407988b711a233fc00a8a330e0626ba079d5910666293449c80f3001d0e7656b80e90e8a2b0c296839d11aa22ecac88d1505f229321cec6cf01d21d140398cff073a564c51989af0c4628a2191c32315a50e761ce85372c390c8e35f89e90e522b5c19883230e8a1e243be8771152e2b6c56f83910d0e1b0c45f8839287a2b2c46083c486471afc4f4872915ae03a456d83230ba22b2a394c9e900e609941ed83d90d6e1e0c0748adb0d321a0c3718a790e522a5c46f82bf059228cc1168a1691bf03a456d86b704ca0f6c1ec86990d061b8c53c86630c16285c153835f1ea51ca6ab880728d7f1afc56b8783264203a456d46bf8402353435f872901d22b6c1918d148e5308046a680730e8a1e243be8771152e2b6c56f832d0d0e1b3c1c886c3116e2344a0d872919fe188c5198a29135e14dc56184ab031624e2460c32315b603a43c48a97054a28cc0db8bca878b0f141bc8375142e293430385aa864701cc132877d0d42039c6a28adf0e9e55c454b409b931e0dcc534407391fe026c25f84c100e6237c19186a112150c8e65b89110646039c03983db11821d3c4d68b349183244413280731a8a230459e48df87b6004400c83d7080e01d44e08b99121923365598d43154e174461648c1922201cc357c3db13590c8e04d80730efa2442166c2e30d4a1a0a04dc2cd11f6009400880190046241404d807315261d6448c409b813601cc466851b12020f6c1ec80e70e1e1c2435788f3064623041ae88f705ca0d5c966868311ce247435e86b7120605fc48a48c180e6026c384870f1181233604d80730846104c47185210d46241c07387090d5e23cc1b988c194fa0994488471d86e22842357c07301361c2438783db07b20b8c341830b2bfd16b635b975c87a71b7434c939486a32bdc57785cb15d5026e039801108262d7c04e809b059a108c01283d90032106c01183d711f62414488860b119a4bdc48a87450eca1abc38e88f307a60b7cac886e306ae4ecc45b8cfd11ce155447892c3120216b41a8890311be12bc460471d96be244403984130022026c04e92f70eca247416688fb119a24543a2860b004a008c00c89050d4a35644cb871d11be24043668d250571189e1fc80c31cfa2cf45968a390c4e428cbb2905c94a30d34894471b94061a26ac886c30d1229421e9c025002200640118905122a247447b83d311e61c6cac84d2d865a05fa692c391116e23441e9872a9a3736cc55749079526241a5afc16116bd32de16688fa98eb1adc35c8b5a96bf0b3401280110032008c47d88e3032a2412549c2cd11f601cc3a889111b6e247253ec0250046004400c890500e6108c1ed83d908363514341891d15520f4c0664a0b87160732161c2c31415057e181815e94cb0c2c18b83ca943b108c01186e30e12287252acd7f163928f634c8d44943b049c40a42c78efe0b1a501c6a3132d26d63518d44932f0f6428d848091d70f6c1ec8d090c721aec45c86a125c522e61ed83d716221702166c2cd00e622e450188eb1221246634c891491d701cc36e86b904020f6c1ec82650c6a1a0c486869918e922e648e891100e60f6c4da88b911d6241c48c8915059a17444854919897e23fa475c0e700e61d341788914917301cc3bf891087a7349465b42cd91d60f4c4888073059a1dfc33043d391d601cc1ed83d707a627043bf8d4087a723ac5888d7911720cf4039876907a522e621283db08360f5c16682b51a351b4e1278f52858734b4298899a82bf0c341e5407380e623ac48880732c76004400c807500f21304262815f05861e3c5128a1c858701cc00880192c7601d403c84af020e042426284c11232057c3a2891105861dcc0078b5f1aa62994211841b0a9e0cc436188b71172220c4cb86d314aa0bfc538499796062ca446b8a3d13751b4e06b86d3132e29f41cf8b26932f4b0c2d682ff13a22a4c4cb811f2eb5354e0398011003258ec03a80790976240269ecb350b9e2cb24fac9f50b9a2c52696c52b0a5a338c4f84d258a5614b467189028b57076c2d54a6594ca245265bc53111cd2c462128011003e006420d802307ae07ec668864894cb01cc58845ab87b616aa50ac3db07b20b8cbbf469f926a1a7c5244a0f942a0dd4507482f996e20ba4a7c6b70d721e3238bc94f0e2e29925a5cb4b167e172c598499fa25246f486891b902e6267c68fc28305124342039c0731221346e4e0864c80e701cc48c4d1986125632671c3d907ae03e424e433386661b0a195c33306562aca5afc6910d0e29a2039c8ff00e634646718b5f1a3223ec1c888ff00e6237c07487450586) (q (ReplayFast.packedGroup 6 0x108c1ec841b00460f5c7638555093a0f140a180cc832b07b4031809502fe0fd418682e682ff026c3bd809503da05fc58e8195155d05fe04a898a813702540f68063002a01cc21184130022039c2968d9b2aae12e405085210716262a04ac14900c601cc20d83d704ca025434c87770e3a151432e8663060e0afc461409583da018c0398413002202540738b5b2aae0b44198409583da018c00a80730846008c1ad88e700de025416686e30e12049c21183d908360f5c6e995ff09960c244c484bc812b0d6c13281ed07b602547fb8709130d025600a807300de0f643bf81ed00c6108c20d83d7012a0c5404d83ad074e1cd424e83c5019a0d8462189aa81370254189801500e601bc03183910efe0d2401180110292007c00c83d70ea233441fc88830cbd025600a807300de07b403183910efe0d2401187450846106c0bf8751012a155424a858102f10256008801500c607b4250807300de008c21183d9003e00641eb8ce3093a048c18c8cd1012a033404d8d470d1222dc468839d072e523c4d340958846008c0918669058615943748095131d19a64c0894503222a8a0bfc01500e601bc0f68063004605243bf87450722108c20d854f02fe19a41e2417f8846106c2a78023019a05fc334c17b024e1b8c6aa84ca82ff008c211812302fe19ac351869f115a0d820bfc3d9116a12041b0817e86b7005433486af03da0c2c031893f0846106c5548317063a1af41c8802500220f5c0f28181078a3dd47b084851e51052600a841307b600441eb835b04ca0e4430586030142227c46987110caa31cc2e081490399234e44f835b03da018c03980e72ae22d6a44fc01506b60e443058011004a180c0f1841304ca1bc4211801f08361adc3bb871d0bfe0bc440d80e70dc606d446f86710a0645ba1adc1ed00c60d6c44f80e705e2366a44fc6b708461c443bd8c73044e588c03386e918c2033a1adc1ed00c60fd429680e70e221b641738c7314ca2b540a4898a85cf0c0c113829f07950b8e03980710d7634220f6c1ed002a12fc17186a505ce3d743be82fb03b618e2173c1ed2bfe039c0f68015097e0b8c0318073066a1dac17342e3802a018c0f682e306b6008c00887a708260284352842305ce039c49f830b059a1b8c38486b1824e20544c5435b80221a9401286af06b60e4669a807285c707b41c8877d0ef200541eb840705c60054039807111d50e460f686a50a3201cc00a806308460094008841b01ce15e438f84bf094e1564aa082e70c0634d41adc1e305f50cae15382a1146107b600a83d703da101a16fc519247507b600a807300e2234c28c84c100c612fc25984a70e5207b43c083d1015e05820f6c1ed149229c41958a6883db0b7c47888b703da03544ad8953126a0cae3a780e70efa23aa0f6caff127a2a6c4f68ae3113e1ac41c8832b01ca039c1ad877d03da22e457748f191e603544ad895311e224d2479caf7113e5642478c74f2b21239e1eb840691c702bc20348df8ce2033a469c015098212cc49788c192fa25b406a891e913f2bfc57b874f15351d4635083db004a00442d185a90c224faa38ec6b70d322cba338ca8f14ea1c74522437387b65b921b0c37312da0d84522437386e60d744b8409b81362aca281c479273e15a42814351ae6e4152079c0671e41018e35c86dd059a005403984230826004401183d7080e34d403786710e522cbc4da80f318361d443b28a250ed606d4510835110721c4c954888300c602840ad812907621524a65406388f2018a441c0af02c2282a41cc07307ae198c05780c320b6414cb4090548ed7182c57a4751802a01cc69a86710e5203cc31c47298022007c00c802307ae0c3c132871b99a23422338c6990ec619c237fc02500224faa348c6911572545437f43238e362adc1918a488e371c6c536837114551c6e1bc8a0e8e072adc524838112e91ba697380ce859f01cc16482cf0cb60c0236cc317061a31ca34ec30d0d390c066da802500220c020bfcab315362a7c55d89ab1a8e05fa280c9b312be14044e646cb8846008c4eb81228d7f0cf467981d50d9514be35086ae8a5b29545a944bd8aaa12721facd1b0f26039a1e2c3c5165214bc4e843c5878a26ec29689b6878b14c429b8b02873b2ca44ad818d13a10e6e553894903222612166c3db07b20b321c6c479268205149b3432385d60dfc507430183be0f52176c6b9142a1ba4ac481db142106de0cb8952831f02440da40f38d42351200ac323158e03cc54b8ad3036e005456b875901ce0e6c3b28adb152e2b5c1968759004a004400c8023032a063c1fa89af07620c0445f8839071a29e437482ec87372a5c563801515ae1d64073832d004a004400c80230f1e06540c7819707ea26bc49c8d5906ae293438d8a792612227a00aca9706f6005456f437b84ca1dac51e80d2836f0c8c0798ad3036e2a5c563837b00e6063c4d780ef2b1627a4152839a86f72b1c1bd8a9687372bcc51941b7952e2b1c56f875101ce005456b878f036e0dee0cb8938836f2b1c56f80250022006401181b7157e280c0ca83f4836f0cb43a88025002200640119543032a22dc1fa88d1031e26bc1ab8a790db20e5c519852b1e5500563a880e7004a004400c80230eee2b6c00a837b06ea0d8c1fa8a4d14f2571449c818d151226ba00ac75101ce1ddc56d801511a6) (ReplayFast.packedGroup 6 0xe4400f84a10ee605fc13b4019832a03a404d8785002a007c250817f07221dcc00c8277878a0b0c0bf8423032a03a404d87730836005400f83d70942153c1ed85c5063236f200cc17f0846018c209852500320f5c0ca80e901360054039817f08461dcc20d801f0942153c1689203242e4404a6191c0803305fc0ca80e901361e1400a8391004a004400c8023066213fc4c783f703df17444b1409b802a07bc04d801f02fe00540398063032a03a40f7878b074a0f5c13b82c519e60f2c18387151a1109de212841307b6187495c41ef8972007a0cac01f00c606545ab84b900290656031801f002a0e44503819504ee0f649b54195803e018c500801503de0e4450383db08fe174459c85a30c0e575c2d4417f803e12cc00a40e789961524671401f81ce01cc0bf801f0ee6065200fc0e7059a05fc039801f05960b14180809a859b0e941a0876f079d007e07383a50022007c00c802307ae2af41e58307067a1c6a15fc1f10c9907be0318b4e83db07b457d899309fa2c920f6ccd51a6e25f20cac2d10cc505fe031819502fd073657d899301ae29b20cac073084a104c16882c50c3905fe00a839101ce2af4031817f0ee628940748cee82ff039c55e83a507b60f5c68485c5060e0f2a073c06300e607bc07387870f12005469a88b91a11039e00a807307ae039c037840681cf018c21184130a3e039c0ca869d00e607bc3c582d107220994212841b07ae29dc53283cb165e0c2418386ef057e05fc0f686cb1186197c30381cc83db01cc0f7878b05a2108c1ec841b07ae336c0f641cd8022007c00c802307ae334449781cc82ff104c00880a102fd0afe21183d908360f5c0ad811f03d9065603180e7032a0cd403981ef0f160b4421183d908360f5c1e58315074607b62aa8df8832b19ac039806303de108c073878b05a20e441ec841b00460f5c35684cb032a0f54aeb89df18ee049c66d8555093a0c24969419580c61ab4335807305a20e443a283d70c0e1954ade829718ee246c0ca8a610b9e27720cac063144627847a99591117e1ea4103832682ff0e2c0b088c081cf018c0f786c500c607bc473878500e601c419d80e706821a741e540e780c601cc2128413004a004416280af0c3a21bc0f385f3036a030c82d409b87b60f5c5a589c10c7102564af8669031a247a031c6f100e6108c20980250022007c20d83d7002a018c0f6809b012a039c5ad8d9b18ea4c844e282bf04ca101c40d876b03ca06d433888390bfe45bc28180ce812b026c04a81ed00c601cc0bf83f52e0e0afc0ca87110e0e31cc1668067019e3db43388091275a3af20cac1ed00c6026c0bf83f5002a01cc47380710d3202543788025002206546ca969703c61c7438484ad05c6030cab942e38846106c2a78b1100e601c4008802503c60244095968d213a425c5a390a2832b07b4031809b02fe0fd415f801500e6239c038809506e6582c17181b503290b8e1718072832b04ac03981950ce20b8e0488278857f0b94371871c832b01cc19780cf217a58944849051015e3d4a0bfc01507ae101c00a81ed012a04ac0bf852f0722018c03989df057e00541c8852f00220094039809503da04ac0bf84230836018c171855513be078c1ab877700de0654132809b08260f6400f80af2ee6197c33881b52bba2d9c06742bf802200940f1807307b60f5c05b82bf0cb2170431342e3802a07b404a812b02fe1ddc00883d9003e006401183d705c60b9c24e8ce306120c64668830a85870cc41618d3d0ba217345a04331962a36bc590430b802a14bc1c8809b012a07b40318073004a00441858331016e02440f1897b119a28841b88a7114b214c44d1433180e6009400882c9057e02bc0f18626861701cc1eb832f061602bc1ee430b865e033c21d807308ae217c41f928f10ba4974012801107ae02dc04881e322d65d1485e42e7802a01cc037809503da280c26542e3802a07b404a812b02fe1ddc00a807300de14bc04a81ed07b20f5c50184cb093a0c2400a8391012a009400882e303c625ec0da9195230a5c0486242e3825601cc11f809105c6423496d921e85c70f5c17188e52e0a43ba171d09d03ff5c0481941958d7a19cc67e84ca82ff0e44132807308460094008841b07ae1c44639860b0c06101c1858aa903c601bc4bd85ad036a11cc7938f2913423c8a04dc07302fe026c3bf957082ff01cc00a8071059602e204dc09b053e0f44532817f0db20b9c639417f81360a7c1e8877b07b62e2431c409b812a01cc0f68063002a0094008822701360f44532877b18e602dc05c8091072e0f2c19a81df06e618e204dc1ed00c6026c07382f10a59026e0398227002a0f5c471809a82933f1c80988911f65026e1e483c70836018c03982bb03da108c0128019013615542a7956b117207fa04dc77b084a01cc15d96ef0836018c3278095002a108c1ed802307ae02cc04d81291b7a0c641ad409b8ef60574384870f05c62cba04ac1ed00c601cc211841b00460f5c0a48095013605fc1fa819506622b5415d82c50b025bbc1ce8a1d102a0e0c7a7870f262a2cbc7528ebb15521c14765439d92ce25a41168970872f01cc03883f507b60f5c1cb433183da018c04a817f07ea005403980b900e20f6c1eb8331072f0c4c6bc835b8b923422198c095131607b4031809502fe0fd41e583092dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6e2f18439117a4afc42e858d272258221cbc81526090b9e2ed824905cd0e462c4865287071ce4329437baa0a4eaa1bcc28102350c2621f83088617593c4c68709130e148208dc34d09b605cc9fa87c50fbe1ffc185811a86e70eec6d0436788f22b7441f88210a124d042eb949086c305441adc4790a090d5e42f885d0ffe497467d80032d5d0cc691e885c864f178c193432b8df215a459b43278caa2752191cdb101223332185c00504690c26aed924486035d9ca6f42ff8dda0d62176c7ff1e6d0b9e3fd895c85cb1aecb8542e38ae25682167c24912b90b3639885168587138ca5a42b984165252146c3bb056109de0d2824d0bb60a34b3c4233a8d256920fecbe907762ad20fbc2892a1507ce42f8943183107be0598b6e83db0a0c1028241046507360f98714836f1c442179017047e287c1b38427184d065e26d81730a82221444587df0f9a046c00093aa832704c44ca41918e961d3c61c418fa94a13820c5c1410aca55a20bfc07f127503a61a6911e81cf13a485240d3802207dc0fe8026814300449788f090e7d006621c80191179026eb438c28812b540438a892080e7173429440638b265462012ccb10f29008e6e08dbf0b9a34ba00ac3750d2100460398011004601c400a402391ce005200fc439268e00669ae83ec8023007c0088015003212fc31c401980c600640698011129e007c1ed83d70f2a1e4436280230b8a1704187872d165d008e59889ff167d004600c8023004a00440c9819712e90046031801901a600443c18025004603fc334402580c61094211801900220dec13286b701a600543628b2f0dde1e0c20d84ad0a9e008c540811f02f5008e031801901a600443c1837b003e1d1400a84c5095a12e44ab894512b625244a0893d0d1e13ec17f86cf118a164c37e4011803e01cc1eb80150722101c03780230032007c46680150722004400c806301a61e3c512801f032e27d458c4011802a01cc1eb840700de0e4400f80110047254c4a485d1124d004600a84b30722007c0088aeb15ee17444f64011803201cc00a839107ae101c037806301a61dc425984a70aee008c0b1855b003e109420980250022026c5598b35014211e491d861f03c6164c04a9204814306444c7409b803e006446680150722129c00f809b13e21744583409b802a0f5c039840700de12cc04d80d5032222dc96180190722007c22f80e5091211e405081ef07350286039801507220f5c203806f00c6006406987710966129c2bb802302c615d42ad801f084a104c012801113be187c0f18c87012a0bd452e409597e6164c57492188047007c01180950316028204dc0630032034c3a282b901362bea050c0630032034c3a28a9b153e2adc46b8aba812b26fc4e485d11335008e031801901a61d1449e8953126a256c4a08d2d1245007e031801901a60f6c00f8caf0b52005435386a900461e5426087168047007c2c680630032034c1ea83db0b521aa430383230caa033c95f843d087e439a00fc0630032034c03983d907ae007c00a80e9012a09941678023080e15d403785ad0f1e1cc439795a70cbd0256074801500c60064069801f00e61e542608d35012a076c38b4095884a104c30e8300804703a400a80630032034c03983d707220254050809106021954ade817f002a01cc1eb80630032034c1c880950142024418086552b7a1684203806f01d2007c1eb885700e60244031801901a60b3c2118413285e16341ed83d9004628840db878f0996039c9668483093a04a4a1081cd031e4afc90d90fd23fe00f446741cd87ae215c00c92bf133e347c19589d8836f16342ad9605019d06d6b6c95a482ff288400c80631a4e05fc2e789e506f2281a050c07300c6006406982cf016d025600a807307ae101c031801901a60b3c04a80b7002a01cc037801f00c6006420983db002202849fe85ab0b4619ac34f81b502f614040c58187123d06d6211802328150256031801901a6007c00a80e9059e01cc1eb840700de02542ad80230022108c209942f0b1a0f6c0da81b701424ff42d586930b461c0c335836106aa5cfc1ac41b7ac0a422a0dacf8500e50256031801901a6108c209942f0f1e039c04a84230046048c03181ed0032104c00880a127fa491c2d58693105e073204ac4230046048c40a8094832b0cec0ef40e980c6006407480d30d8a00546ca80731a6a2b3436486fe831f4884916910b1122456a0bfc01900c62d141bc8aaa81d3005425f80630032034c3628d95003e108c209942f084a0f6c1ec87910c3a4b3413781610046108c358401f87b64ae42f786a700c60064069874500e6009400883d9002a12ec69a84b309721e3c3ca87290d7228949668607165e077c366848109ee007c07482ed14ea24c4545837917b103a6031801901a61d146378665119622ec04d8b21036e2aca04dc0630032034c3a2868706661b0c1968934803f018c677401987b60094008801f013600541c880190d4e4ae42d486071402077a00cc09b00e60654074801507221dcc0bf801f08e6108c0128011083612842a780190256280451381e504ee06d4846818f230906d613b80250136065407480150722004400f8a0103ca11cc0bf84230ee6106c1eb84a10a9e06d48bd843929b906d600f809b002a01cc00c8a010722277c0da4277813606540748785002a) (ReplayFast.packedGroup 6 0x4d6c2fc85f70da21194346473590be53744a18a668d4f15c42a945e18bc205221c1c0b917b90c260a4822b02aa13a462381630246003405c947082930f9c184808f2d02019c39a814904d25174057821b1f0e22cc8818411082a105c01e8f452eda48ac61883e10b1a450421a92df03c2162499c8339020e0e0ca234149ad020524047830908721a9c881826f0866434c870845707724afc432858d102221dcb4d91050486178c25d959f0c362b2488085d10caa1bc42b28761220d1a9e047803d0d4e530cbb691c48d4f05243538433007a023c25d94c31e8a4702353d681011e1a9a3a8c3b901eb236c140824301e91cd6b408149011e1cd4219875121be3eba3a8c03d21be5db47a2901509761d4239ad0df20251cbe05788b28d53134c2ae92d92b490c26242808f218608acb40808f0d5210cc39a830928ba1cbca9490df20290c2624283088e6b121439a4751a1be404239ad681011e08ac8c78705231a10cc25d472f807a3d14bb6918d0976464236fd1650976458a339d5fd22cd08aeb40822a845b0bbc12481bc8457437c115822d0ce63e8ca2e90b48ce708b40a4822b0862020401e8673116602bc7e38f452eda3f142318fc88ce708b4339945d045612148904673829208ac11684311f8e09b43398f631f9119ce7dc8657271e322435082fb1b223ef2116c149045a08ac040912f215600f4382912d08c65db4898422bad0208aa246c24d152108ae0a48431091a08ac3398029015e22cc04e832f047e1b7c86381a505de1bbe8638bf3251519ce0a4822b0ce6437c7d94673825a03046498afd06f61f1c92e9019109a2174ae7954f2b06407c24182c3204108ae246806702923d0c33990df28ba09b47a183e7080e3ed42da952923ee3e947d8802d045616ac2b88fb70ade38da339c26d28ba0524218808108c64e3c2c690df24d23ec2246c22d091a3d0c86b448d80ce08b40a48431010219cc13784391e863b8c8fb90d508c6168c86c91ed29ba163423993d92b2e1232339c22d0292020433986cd0db342eca9490d88d9b020423186b1a176072486a467399261b64b5087c487b309242cc86b0845b10e4a8d822c80c70f5414f8407044a02e4031422d845a0a7c21c86cd07b2115c42e90b524ba19ca1ecc4390dde530c85683d9216d1bbe13793fd02920a7c218808108c6178c62985ad07a2530c85690b30aca49a42c6861f0a32090c6d046cd845a10e43668ee722411b360a4808108721b3437747299dce445a366c439007a2ccc7a286cd08c63b9c89146cd9dce447a116c1491e861b348fb8149086210e4116832f2212115c42f94dd105611cc7ab86f10772090c44b422d829210c4040826f23ee0a7c21c92bf29ba16342398729052e4f6421396bd288216b41e886611bc636941168e0c8e530a7c23185e318a6033430f85ad07a2561a1ecc5b507b11b3621c86cd0e3b121486346cd8102115c7a3885f217a1ffc2e086cc8e37090c08b4717890a3e92384c85d2b051c0e01e86ff09bf1e8420695b2829310e4047870921be546c0a48faf28ba440a0a4c4390e06023c384951b04d200f47a28149015e517445991572456104420a94771862068c62483e0829300f4bb68f4508721c0c04787092a36437c13481492022405421984de8e13023c38184392a361c5c38491028e2f10e4a8d86a70e13056c9fe47038e06023c21c92bf0b32430a381c08f0872121478f911c8dff04dc06081a5069a1e6c3f0929e8dfb101c5d444df8cae4e3c26f93e086f700f41bd46ef9dce42a2371c8db034a479236fc13102ca324c1a6865d0f89045e0b2834d0262045a36cc03d1e8a5db48b1846322cd1b368628c7d08c64322365c83d273d1b0e408959e8d670924b6646b1806e4a343d787f52d99018e604806317511abe40895e8870748c4915973907051aa6242918e8d4f530c8e142cd88a20b3234fcfe51e8e3f52313c627218917ae22885ea8d3b13b41fb46938ce22192348c3d10b5a2fda347c2a11bc11a261d8949c83f3005c02181f903bd1a1e27797308ce7236c89745eb89da17ac1fb467190225a6a334d69b1f790c7618e831702f22ab2332c5710aa115062a088da8cbb1f7c3ff81168c73178c9d14633815e556a313c835019917fe2b78c1e8be7050c9aa45e1807a3d148ca84e308a2173e2b895f88b930bec0a195128b831594b1345ad8a0604541de8f528b5715dc388843104da196cb1c861d19ae52cc28f45a38e2639ea246c48d27d915562b78565233115262068a728a8f0cd417a41f383e6527a2a0c24105022ebc3e245318526192a1f4c6b30d6a0fa2297c1031ec914b62f088208a0b178c81885051e8a217484a9347064e15bc84d450b88a2109428045098296142a282c03d1e8a58242289094861346448b083092185140e1dc8ec88a031144a8784ffa50e0fda27ed027007a3d14b04845120b113ee0a581331f7912f62b2967d223907d6125916c802300440fa40fb802203ea1d7c011075d03b600880ec89770044a0944a18022151a231c01108c5073e00881ce892b00449f1442d802229fa212c0110dbd108e00894c8883700449404413802218ca1fcc01124850fde008842c83a700440e940278022009a1fad5ed29890fb62e88dcc87b752f42c043d984860a0c2ee88a287af000c7a543c584924d2a1ced5ad1b91)) (q (ReplayFast.packedGroup 6 0x12ec858434199d20f2c1a081e50b1232a2204cda91b3e2ef45808609084a2b0403881e0870b04ac048840907090efe1df8fe3040e3f4a204cba307d30da45d243bf841e082c8af439b848646da035c20f00d50c9e00c902e85630c4c38a8394855710cc2f193fd0caa54c4383950f0c36569c278815a82d305a481441878556434205fc5e7130d023eadc8f5280c7051c7a9403f8f8a520a00cd6df0031007e1f886828033006436a803e8033007c03180192d02428a00cc08f0032007c031803f007a3d1484f857109c63b540338187087210bc23e90a70ade560c7c48ae90812219424181630a3e21dc2a986f10e425ddc83d408f807e007c353403f80c600fc819801f206e0e6c031801f206e00640c39035011e02fc135977500c6007c81b803f206626f443288a728da40e205fc063003e00fc81989bd10ca229c21c902904fe40da047c58d23d900feb408063003e006421c9035206e5314bb6885d007e21249f994c510ca21dc2178e9f1d4614aca6e92bf08e611ec23b858f2b2e3d5c81c86f1116215bc815886b077a2224391875c803f023c01e801f00c610e405f951b02e33d1484e40bf811e114400c84e30b9d023e0318439003e0106a8d9034803f006421781870872007c047938c803f007c01e8f4500c60104a619068811f163495f4041803e018c05b80190a42118c2d683d111f1007e00c842f030e018c00f826b271a314c2c689e32071007e0318019011e40cc21c845710be07a42b2885d10920fa44308063205202fc020801f0b6616e40b8404190c202fc21c885d10920fa4031804124d2163c0b8ce9f10ca20440b8820d02d3090c815408f88c6006c009800b003a02dc4878655207215bc2b8890480330064158803d00c6023c1df4019856200f40318439064e3d140478ec11d8a425c84a88bd188e533c00c8f8910be21940b1816902da059413d85af0b72120c43b85e10e421cc484d856f26b61194243886b10e2214c41186d10b910c9e158803d00c6023c28290671e8a4254193909b1542560a282c08f056200f403186570a0914b62f186550c910efebb690988563018cb449030841b08341df82b082e3219c3f8885f107e15941ef847b02e107a626c852c82e311dc0b881e88c7310bc32a86388d4f018ca61906c8d3b0034aa945f5a9ea212a2a4c5e70d3913f62f296b083eb1774b36418780c607d424284fd20b622f442e884924ba219443b885f12862b7435386cd20b21144813803d188e533c6498f890a52058c13d903b090616bc2f084ef0aa21c84398855b20be061c2b89056830f1bd43ad875d0b96061c2a485f489fb07d403184850d4e13f4366905889fb07d4031848509fa415c21784bb2076409c649852124ba1c2482f46cd83ea018c242856508ba217492e9745204d1b0629194a52a9513f63538063090a07d42f18439293e217481384fd0cae530c82740d381a63342117c22f05611a9e24281f500c64174bb6803d204d08b606681a5045919ce17781bc8c6f19545d846338aee04522f0c4510ab2109c32945c98d821d6a290c83b0586058c2418a0529050e6e45e885d1092219445384390b6a17649f986290a6653fa0fad45f0a4217240fa80c30cae45b411f85e10736430a290c5e103ea45b412285208bc317242f080c3085e45b411f938f0b1a528a2f0d16d0da609148b645c983ea50148b9814711c91486a2f91608a072f34a4143d9801a16021c1c0c106f50c26383878c845703f408a41498bc62d32092c25f1fe1018e0a48063024a00b413496690455049603181490862049431983090706437c7da95291f490e0e18483e7024a018c0a484310c66101cb40803d2eda3d1486f901f2036168c7ed85c91ff10c2618481490862018c092822b2d0218cc75a832f218e0f647d9430987ce04941158063029210c431984072d023ad419783d50bc216640a18cc8824b05240aa822a80c7052421c822b02aa04940318383061200a486c850321ae4ff436c4503a98a176439a438380c604940a4822b02aa10e4a8d90d727fa1b32184c063024a437c7d34063824a0524115815509d210c41848063052e37fc330850307a233046f181430506439a031c14904560554031802910fa08fc1f38309024a10e4a8d832f221e0ee4141919e80c70524115815508620e0c184814904560554274843100c608942908dff0cc114861f38407029208ac0aa8ccd1ab6081c10781431f9d018e1f3806286130524115815509d210c421c830927fa5a0419794dd0772050c239876b0aee1482184c125029208ac0aa84e90862020418480292b5e21f411f86730bc612ec1fb86a71bfe555c28186368d4f121486246378aca117443288110562081c85e9269028617346608637197d19ce5f98b9d0e390c2609290df0e2d04960a4822b02aa00f409293fd29861a9c184842b047e3d4cbb686728d4f530c0a4822b02aa04949fe85ef08620c24215823f1ea61c14afe86de824b049435387711ec6473a3b8c1250d4e052401e822b02aa13a42188f452392114461894368d4f0524115815506120f9c092832f077200a443e823f0d4d1dae1e8866319811a9e140919e8d1b557c3e54125829208ac0aa8309005221f411f803d09d2043427b84391e8a311c45e816310be3e2400c8125090616cc95489090d4e1ad44a18f350bb6) (q (ReplayFast.packedGroup 6 0x18e4629858d047e1e72216c243027e56d4b7a882887df178c228897907ed031e98880c7004d0fae53587bf100a42cc0d280f487c7410c88d81358b3204d2193c615037b10945604135834a25da07ac34d07d604d2056c1a5069a092437f80c109bd01ce2f18019015a0a7c32b822700e60204a2e843304da4e3c64486a101ea167c193850b18a63ad406781bd1f5a43e487f90b102060ef42bd40f5815a01cc219945d010200642f1832708463ad406781bd21823eb487c90b1006e03d20dec019007a1c143e287c70fbe1ec4a00962a80e700640de902f003202b403981bd1d7e09ac14f82270cae178c193842f18a64e34a9f80cf2126167c2d0870b021e4c1c211908d077a173c0b785670fd2067409586811e9d06f600c80ad00e60c9c217938d0b1a5cf4a034073864e06f40418019019e178c217842300e64154846902f007a0924a0c87c50fea0dee2cc895c8567159cb1f4073837a020c2f1842f084600640678b1f2e7a1c749cc803d00324974424808d0f7e1fe4a0c8072837b0c9c00c80cf037a410c88d8261015a195c2f188d9011a1edc858884924ba111401e87052906499422884e302c609ec32685af07de120c33241bd864e178c21781bd0846138c2288019019e02b432b837b02762c7c0ab88e10a4e25944b582b3058a52744b9881906ba25ba1bdd055205e03041a681a504921c0a0dec019019e0dec00c80cf007a06f401e8019019e04ec58f83e3273646121f1d23d27310e0e1308a3a86f740bc58f902f21f2136c3a841bda0aa423407ac4db0dfd02b600c85e3015a06f404093fd086609bc016812b064e59a42118c53019e03d4894914d22a6159c22090b0830f00b4959808113d62e7c02e842c81eb02b40de93fd064e00b41378c5307a200642d680cf0bc6020421984232cd204ac07a90f902f6061c0b38cf881eb006407a8383237106f60de837b0106118c193437b8d220064821869100324194817877311b506f63488019211a419419381bd208613a4817803d283205bc3e287c9107e1fbc2f9858d07c611cca20837a8be718e41bdd0930be6033a0dec0190d224234060812d06f640ba056c3270d22006421780ad037a13a481781550d9a10bc274902f02aa430486895af0856033c17783b90286149c6538dff2aad149e21782fb0d561c4c29341bd815a00640de90d086f304c464041bd815a10bc34880190bc606f40408423218243e4067824321620694b5b952f24f506f600c8f4720a902b621786910032178c01e80ad20ca457c040842306f213a41fb81bd02aa13a421786cd9bfe033c05c85ad07a2050c5ba44b78172027a0dec15509d246e47988bb3085e00a4215823f2832033c3e2946b05de06943fa80bd037a4904a5485810402321c1d485250a4e572c25b950286f3006405685e3085e1a448328081084646e401e912927561f143ef96b7019d02b6217869106f212ec274842f00321ddc0aa8dff019e090c05686cc8eef00f400c9055211a1664a0c87c50fea06ec06746dfa51206ea056c03d0dbe520c3e281a505021e6405686e3817a52aa36fc03d02c6490405e86e286f310bc34880190bc60de421180810dbe41521bcc01906f2453438287738f8a033c2e4c7df0ffe1c6a1bcc01902de520c3e487ef06f208fc62980cf04aa446c8c5813126a90de600c80cf003217241bc911a8ee3446c9d59184852b10bc30b82950a3d1dae0b3816f21611a463b88085016e0c9c3b58019019e096c0a383b9011230fc3df8811280e163431c83d10d2243fcb2485670ba22fe425f8c008ee30c9c3b58019085e033c12d80890f6e49743b88019019e051c04280b7064e1dcc38290f88ee710bc2f1842302ae23823b8c4bb278a43e23b5c019064e178c2178159084646e40a089ef280e1ef42c687ef0c7204542d68567033a05bc8684767946a5ada3a8c34d02691c8e23b847b111114062f585008da3157c84945b3a832485a193c327003216cc3919073200d0c9e00c85b30e46401c36891b70cae178c2f7832721161d448c1820b24fe1eb4b04845126e2485a3a8c43304da32249c786a10102195c7b685e30b3e142c0818f65242d1c8e2d980190da246dca2e908b21ee195c2f1803d003227bc50d87b727d2485a039c07323091c1601e80192832324c8a645cf807a006492e96092832114484645b3a75a16ca039c2ef034a257403981bc8b6716cc38287230b9d1cd626993688b9f195c2f180190b9e1144a308b5920111c8e32b85e3003251749cf85cf108611449489655211916ce00c86d10bde4eb42d98433019e297c89484bb16b246e238ec0192aee430238bc3d319511c262cc91388e0b17bc9d683268dbf081c36f46e782de56aa36fc03d088a1a9a368c6d100321d4406746d581763032369c3d125dd1b462f7832700324eb487b46a785021a9a366c01923160eec07a46a784825782346d5890bcd19be25d815a898f172c5fe44698dce1ae4ad385a109d611a4236873f0af20c142a2967f098d16ce2d983268bcf32ec27a866f0b5117863b394ca8b9f582436545c9840e00f422295e28b731a3446345b3803241947a4908a890f3b4c3264327803243ec24383268a4351947d2450596b24312204c655010209bc2048da108a215e2243c01908cb43dc219939f10864a443ea883d24b611e45ac8a7b21f2) (ReplayFast.packedGroup 6 0x437407a90ae83832d4487741bb87c6038c0dd8025016a009411281c12b3a4fc486a41c188c630ac4748205045506ee1f180670cae06ec119858d03810e0e231801b089e178ca87842f293a193439b85bd0b46007a119c463003a006c22785e32a1e10bc30b87130e16315400f42118062029c0b18a3e83770334aa487bb0f620984370820b2a1a0faa071c0250376038c7c788371fa9038e0dd80e321860844adc91608423195c0dd80e3218610fc82b807322f2113c01285e30465038e0dd8837204e038c101c0311e89038e813807320a6038c32b95b9209d038e82c9027006210fc2278eab1d5a576ca9d80a704f60e640a4949d20be1c842b48be9295a5814add960f10ca038c2cb858f0422080c2e8847510ee208c3ad86f30ccd092e04790bc8467576c506827b0c9a16fc97f823f046506ee01281bb07060edc12597051f5d0f8e21d8946876f1eac0dd43838e1206ea119c0b329b506ee01281bb1f3224dc81841bb8376082cace8599292a0924815411b823621820ddc0251f160edc43641978e2e14b208dc7b1020650ca045c03104664a3203fc43b1fe1009604580250dc201fc0408cc30052113c02384052b7e4cd407b944f093d01fe045802500fe046c0a086e1025a410a08dc08b23c6022c01286e100fe046c88d905521821f6c8c2411b81160094370807f0236033c85890f9205e1d9caa3411b811601fc01280cf0dc205ec2cc811b016e065c04387bf0ff206ec1c14197819e410c8328165040e09541dc8b9b17162e3435f8b928237022c03f8025019e1b8422780470cae101499a84830236021c58f87bf0f6e201492d811707c5046e821908d08920d34124819702361c8437f4223aab21fca012c07f01161ac4a2e846d21ee460c8db8599004a452c0b291e30dd2178c0408433263a05ec34680cf18f214145cd402580fe033c0a1807f08da43dc8c1808b0b321ac4a2e91b7040e10cc25d80cf04aa12f490b816f0772178c040931d09e213cc7b889fb0052113c023819d26aa06642ad921d01fe101454e807b2b7e012c34182230d8a1c3419e8024897b1fac3f487f524ba06fc00185b288db022c8f184bd0116178c358808108664c74268802928ba01fc22780470d1a033c37486df0b32101499a804b08da49dc27a84250c3e545c04885ad07a232f236fd11b2182457c36f9184897b1ac4a2e843300fe022c22784bb019e052c38190c122be46140b7856109791c0e03f86b1019e052c21984bb0116178c040931d09a251742cc87030b320cc48dc46b180fe1ac48c1975321151ac604591e300fe022c227870520aa43048c286b1295d1c160a285992272166403f908d09a61c0e2b0835a8dbf04cc0b284490ac21ca4b3e46b18e0a1eda282c25501223402198c6df268101fe045807f0102517419885050dc2118c35886af218a42a42e090bc8d5f16649c0820724d2211435780cc8a0b022c03f833128ba14143bb91e30efe42f486190c5215215ac21d81670e051dfe2cc8ee524d215ac8804777a3c61ac2282c4330976141486291010ad63b92282c43b1dce141486147298fd61fa43ef925d29f51c0eab696748663022c19886e100fe0204231817b087e517477392bf0b1a18e42d683d10e0605940b7911e8e07101468746e7887e3d4c373912d22c605940989381107a497492d94fa8dcf26f442f885d107e4e0488a8131247912f6938840513061fa2198c08b00fe517419891e3087e1c0c773845710ce1fc4373918d097a45ba373c43f0ad6224439486e7223d1c0e381889110da0edc88a4331887e022c2f1807f0866020498e84d1008e12ec773845710ba21ccb44918d0662120c3b9c40526691c1620289828e0747040e491608a771014adf4331887e05bc2b2853a80ff022c381807f06621b8438290a9026a42b2382c12f2ac6501c22087b90b32217cac190ca866301fc04591e30e0901fe04591e30662022c38186e11dde1dcc097807f08821554aa64773a22e447c0a388f48663022c8f183308ea315dc4fc433181161c0c3708eef20b240ec82889bd02620cc238ec257199d1c0e04591e30e061c743a890c3039244023a8d4af0f761ee4957885f27025d1a38ec7030e0b409c0e490328e07022c8f187030e0a5d4cae3918c8e0b415c0e490948e07022c8ba844f080a21b442f885d107e260c9c090588dff09eca4e46cda9164e02348cc872c191a0617786658286329a1bdc56f0aca483a154c5ad16e909c67af88911e19022e039808b04e245dc87591ab040e0904140837b150a0aa21bdc1a504820dea138c08b00e6178c332868122ba42fc8b58281077210fcafb965904e205bc88c8433083645ea340c0730116199477790cf21ba081c0d295e906f752244064271816e09c45db8a631779022e039945d011645dc83f824b019e051c04687bf0ff20dea045d45d00e6022c85f97532059022e21f945d0cae01cc2f185f31dde45ac829814701161efc3db87b9100a496c42f811708b644648c0886d22f213a42bb871105291996332915d048645aa332c24904823d4a30ac28102de57da2f9c5f320a6093c8b545f384965d821c1d15f21a241948dc838322510d6e9a0887f06b5173e23c93688af710fcb8291f5257d157e38a864a83f3086c01581f919a510b6140834d0859142e1a5932289bf157c26996368883)))) (q (q (ReplayFast.packedGroup 6 0x314c9db85bd1d9d022e039808b01c600947e8806b217e10fc01881b92bce45720dcc06702423d148bd413b8dda0d52071c06b0372019c090808b004a04ec7ea8fcf1f4a3f3421984bb1f72038c2168fdc8277022c03581b900ce0484012813b1d1256ec861413b811601ac040843327f606e4033812109a208c409d820f010210cc9fd84d100ce048409d80e30382090c0fe413b8976019c78d83ef027508c6040843327f612ec2688067047e038c09d820f03fb07040fe95b921950706adc90bc82773d4c85d813b222906e601281b901163f547eb855d1f9e01ac040843327f61344ad2885f15ba0d820dcc08b00d610cc01285e3037208c40e0916f22c23a248c6843b08ae4afc432858d1022186c1218655051a464a0e0c02500d6022c0dc81c084630094035808b037208fc3ec916f22c23a248c6843b08ae1b0c43241c1838253dcad241c1a2c656e486241b9810210cc9fd84d100ce09b4004938f191204ac2c686f1037249a48c641b9988a148206bc1030062381a047d1af23ee449a045c0d7004a01cc0458eef1f55022e035807301ae022c0338121011e56748678599040a0954a4a408f811e4372090c4330bc6020422883f70bd6195c136950f0381022e06b807301163d1c090408b80e6035c0459203134a43b2045c06b086609b49c7807301ae022c2c68b170ad61acc3fc886508a9022e8ea90dd011603320a4cc81174a02446944121a35a1b348d740e38caa052206bc0e309264334012812101ae01ac21984bb0462089404093fb09a20bfc34f81b9049608c405c83d104aa081c5d28ba706ba54b2125cfbb1f4e04ee08a813f0655038e012812101ae04ec07142319dde3ea2071c0250242089406b80b90c6e23741e8857901c504ee74482070d9a3f9a06bc02500d610cc09080d7027602e40ad809e844702e41e885ad174d07061f7812e8293113c2f1950f010210cc9fd84eb0bd60524398864903f616f4149868307421c343c6869b182906e60a489d728a106b60e08d50827708fc78b412f8c364bccb1c40d7804a048406b82250caa01ac040843327f613bc2bc83d104162a54071c5ad1aa1035e035843301ae163409080e3025600940978611096d04be21985e30c3a08fc15c40d780d6019c09080e3089e178ca87808108664fec0128c15025e4eec35186a5044a082c6b180d71a91038e22785e32a1e01ac040843327f6048426880670276186cb1c858d0d424eec2c1864d04f6038c15c879721c20954869413b80d60484012813b25fa082c0d68091176106b61058c8a827701ac22785e32a1e020421993fb09de04840338025182a04bc9dd870d0d4a089465680910af22a545f28bab03723072097c44f0b7a162c0d68486824301ac012812100ce0024040844f0bc6195ca87843304da4fecb1c84250c361a8438c83ef025610cc268861b0b1a04bc9349010825f15ac283412180d6019c004812b025d0026040844f0bc6195ca87843304da4fecb1c84250c361a8438c83ef0eda291c00485e70d42113ca8793bb0b06505c1ca889519ba03e4090412f80d6019c040844f0bc6195ca87843304da4fecb1c84250c361a8438c83ef0bce10cc2f1865704da186c2c683e1107a497442287f900ce0204227950f27f658e435084d12776160c326827b01c6283435990e081c71bc42e7406b804a01cc03580e322ee41547e982310dc2446c09d915f218200c4111812f22be09140464223a2361efc3db880524ba091430088328277038c035807322ee08c4370911b20aa00947e980f30cae43040678b1f006204ec04687b724ba5bd41118770846301ac1a880e380d6009403980e31ffa5674875422da7764fea115cbb917760d745de41c19ace1d2c6b440f586ba0d8c5d197731769038e035802501c63e5c06782491e2d038e01287ab00d6038c2cc86e11f82033c130813b0f39038e035802501c65ca47cb40e3804a01ac3d58709200d01ae03980f500d6414c2f99705217d01ae07186e101ea070481d80251f1e08ac827822500d6409c05a823111d21954231905f0d824162115c0f50382409c21f95db004a03d40e08f8f00ce038c81380310cae1b8481d93ab2a764164111c27b0705070607180f5004a07041118fcd045a08aa119c5632be908b621f8fa484573fc412d8fce844700940338fa50dc23ee47e7813b0cae021ca0387b70b1a48f41198fd68383009407180f50382089405a8223049e092a111d2ff1fe242ec21d820f218a23a423141c18cae1b84227842f0bc6070411f8c89271e1c4c2c685a907c2501c2c1883d0c9a497413d8a0d215204ec85e41c180ce195c370808925fe1eec3dc90a9217a4abc42f813b07c211042c690cb0466148c86241bb82de051c15940f5804a03d403981bb1f2a17ccb828faa837703d401281bb1dde3e2a0dfd307121e330a0ddc0e30dc203d40128eef27023e8c7d488470f82597a07ac0f5037601cc816820b2a1a1ebc3fa85f320e2069433941bb839203d407180250376089405a806b11d2118c8348055206506ee0338657041606ec21f80312a1a1ebc3d687f524ba02a413d8383045906ee3709033205640941198383034a09241a6858d04f6088c0df40f5837601cc07a843b0be6159448b40f58376038c21780730bc617cc04487bf0f7620143d881c10836082c946950d0006) (q (ReplayFast.packedGroup 6 0x386a111c009004a4acc05c80090446168401293fd08663b8422785e3053e195c113950f045a056a111c0250866002411192b2872b367c6c5835d1b2d088e004938d0171032606482e90e5a088a1c2c02b07962c9cb094383889e011c11780830fce08b21bfc8ed02b223a415088ee86f357ec4894361a55206e21afc00d2ced0d46434833d00d508b6041822c8673327c64e874d19310cc65ff8c330e9e30da15fc9cf219a12b4025422b986a30cc3aa8bfe804b009415f833104550cce5d183e917690aa65de8755178d08ae1e8838b02c20aa20dec60b0c1206f40f041ef83de08aa198c655057e152a195ce0d1c020da471643258caa152a184c071099d0bf622e80ce85ef38641518de485b303dc01342d38ad2158c84a970522010afe01280b6851b4ab447689c30519064661e819118d6300215cc403094e0ffa146c1150486282213ec4ed2d39092e6078747182508c66468e271cd21d2c712422f8d7a58c2111c309274e1e320f7c1ef06ca55420f7cbdf06e22faa04dc09b176106e60fd82930c9d04fe1b8835f1bf503d65f08af906c60dd45ef406b9a3201ac11440e587620eb4327406ba4920afa012c1610049015684586d1211900960358055004901ae227806a80ab0e2c00480f5008e039400480f504360cec32b805481eb00241358657027e186405980f4827f57fc3d3821901d302cc16d402587160094067844f0bc6195ca87829f044e0024135813f0b4203a42be94470ca20022074c38b004a033c22780e8827f0024135844f03c2086c07440ef803a077a070ce671cc61d3c711405599165bac6754025827e002407085a1004a113c03585e30cae543c1358055053e089c2be94470ca10396b8b864480ab05ec2c6815d102a002432b80b301ea2dac07480cd02de0152070c44f00d600940ae88150bc6195ca87829f044e002413594bd01ca0384077821b04325d54059849b12c215643238731079e0b62077c009271a10641358657297a18642f192df03c21e9c35282f705aa0b6c059941f01de1cc41d740ef889e19241f9855881c314ac32b800904d61864227806b00e626240bc95ff01c2126c07781e1043602cc0f780e916f62d845bf8b7109160c9434a886b102e0bf2072c657001209ac30c815d102a113c0bd80e50436086405995ff16d603a4066816f02ce42b2072d2df03c21e9c35282f705b61914059406b801209ac03580e5043602ca0a4c4930ab10096012813f82c20e2c6cc86571705038e0718d9315ce380c1b28e0e80ab438489c902a804b195c0048161004a0154b8b80f50ca202ca02ac26b0c320154aff8219279503d613585a103ae29dc16d405587b61862012c1610716009422785e30cae543c14f8227001209ac77080e90056086c02a40e9801209ac05981ef00d62dc41bf8365170e22545b940e58cae0a4407240e3876a37f46c9408b977e2f8c1bf8365182222545f640258106002413586570116038c023821b02c203a4328971706724f2c01240e9801200ac10d844f0bc6195ca87829f044e09ac7708055a85207840ef85a100424eec0918c87080a0152072d49d074a0b52071cfa91f2645d47f9408b819a1594039804f01660e2c0b08b7716fa15e425384b3097e13043a28b7b16f22e141698b6108be0ccc07288b725861222035c657052252741d282d880ab113c2f186572a1e0154148868880ab55aca0e9334804b073caff86188013022c0678073001245dc0128ffd21d600c402a80ad22850156045802500e600247fe803122ee082c03584330bc6106c8fd844900aa1a9c8d54055811601cc00485e300d610cc20d91fb019e45dc12480251ffa09b49c7858d293224a43f9400981160094035800901c60efc11285e31e760204231843327f6033c02a8fc120123f8c7d6817305fe4b9467882811a72275c1d689fd2199015604580cf004a01ac00480e3077e08942f18f3b0102118c21993fb05fe03d4124805518a603a207ac3bf22be43048c28281045d015606780f5026e44a402a90b081eb033c1df82250172088c5b68ba50e2203d41c28547174d03a62d683d11a55038e14f822701c5002604580cf004a03a48038fd300123f8c2cc83308013009404580e91fa616648038e9100d6020421993fb09a209b464480090de204ac2e740e9811606e4074915f2306033c01283bf044a01ac040843327f608c488d813f2236033c17f8243069a0522118c08b01d201ac040843327f6460c067814b09de46148c1856109a258da117c031089254340fec7c3015106e6035829f044e022c074918302422d648c240e9ab3a022c232806a811703a4039806b0102022c23181b922f600947e88203217d06e603980e900d602040458463162e3b9a074c1b900d6019c04580e30bc63cec0408463004a03a47eb8fb91f9a17047e740e9837201ac040843327f6178c0458f3b05fe009403380e3044a118c0fe820f01d210ec04084630bc63cec03380e308664fec0fe84d108ae4afc42f88650b1a204431c882104fa28241e1822e81d30334074911f04862e94694809106f107f67a99163222a07064de95352d6d06e67a3806b010210cc9fd85e301163cec012806701c606e426884630dce3e9a0dcc06b0102022c231820b0b32525495f843b04920332071c08108664fec22784630bc6195c1368c892a1e) (ReplayFast.packedGroup 6 0x2c03982ff004a1a5c1e882d3103615e41db8c2106050096039800b2b86002421a806100560f8c19b837f103600921f1c073001615e41db830317f230943a58c228767078440d819106050b4e07180cf20e2437402a970482a70b4c728907f23f6054c8fc43919a7e1a3a1bfc5e303ce271c1c843378bc64f2c96f80d31532194a02ac3371ea60914838400f82be002c00480730bc6168417f800f047e184c30381d500fe1634186801f07762ffc5d88bd510121c54b4240258af20edc5468302801f0bfc004812f02be002c1d986b9004a2eb41d2800f06360a4ca66841312a20dfa007c02b06320c1c10a9429001e4d4a012c0730012002c2c685a10d2e00942f183e3061e0c3415480550af230821f1c073001618141158302876701cc005815f05fe00242d0812f0bc6092c187830d07060ecc02a857915190ece5e28bc70e8e2f221c1c02b2bf61514310810927c90d4e1dd832a86371c5418d43358056540c03d833525550cde121824f20c50c6e2f184110c0a121a188d1ab20c620dc8d6430fa40242242bd90f4861b46ac831857b219d0c0e9009209106e422217fc15f016d0bce90491392111099623780ee8497178c20886050a2d08662d0802b1156206cafd8545060e0c14084807b002e077c3038530825f057c00585e3025e10bc17f82f30c2e0c0c10c86350c76101c47e80a110d2099210cc30300e6002c097815f080e0bfc21785e305e6187c11f807f04320c0c0af881b07a20024005840704950c0e0af82ff017501fe900908900fe483a17fcf5100110bce00485a10b3e002c0978407085e057c0d880730bde02d447e82bf0d724c1c2098c0c857f02d415d881b17aa08a202dc6190c6a016a15dc2190557480480281152b7243d2146c337055509f6067907100fe0332132cc090dfa1734605424b836217bc114cc1117c6304c5fb86cf0e96005210cc24b182106fe7ad8f5f291a3d82097c00902be3d440af800b080e02d4097415f8016002403985e30cae09aca9f93bd0c3210bca87858d0b420ac428b873f0d2e19e40af802b043615e41db8025037e07e410c864c83f30024135828f057607e210cc59f0b1217140ef8319001e12749b584ca837f332c0c1d201241252349074025804a007a0afc0090016101c32b953f085e055e2bc83b71c71022e045801e825f15e41db8c0681df03ec24e402590362f54071401f819e4754a4680cc8017007c8f1800a803f0024005802b004a1b84179801f06220c341878067057a1f9c7b98f0f1dd62cac0c182931339007e00f82f30016011c012844f0012178c1e8865518a6352c13780b70709007e1798025003e0204077871107e503be012800b01de1954202875081df007c214808105e6009405b83e2803f178c004844f1dc20094370800b05e610bc023822f276e4c7421784e7008e08bc27295a7159200ac05b8047045e39040ab964480170094005842f0b4604bc012800b08c600240af80ef089e004c117801b0dc23b842f1801f04fa0d4c51f415f810202d4132890e81df113c012800b08c6004c117801b00123b8438980ee825f113c012800b08c6004c117801b085e0024770829f271a54fc11385a101df1c2c00f400b804a002400580ef02be0024012800b01de3b8422785e3037e195431c950f025d06fe0048025001603bc1e8417d94a621a419e9249124903be217844f0bc6195c135938d2a1e352c62985a1079e0864077400b804a1b8400482f300160c44181830d061e2e7c03382271d223dcc787817d045202ec10781671715002e179802500123b8400586550c721c444a7812f817216840df400b85e6009421780091dc2113c2f1831b00160fec9db400b8012009417983ff0dc20c6c77085e3159202ec1f1930709ce261c146800b02f604bc19d81d102ae0afc9788315021616b45c98b75030a2da215fc157032255745048131070504be004802505e60ffc370831b1dc2178c56480bb07c64c1c2738987051a002c17f84d1085208fc2178617089e1ab407a82bf019e03347a98e51279a10ec17e886510ba2044439812f07661c8431a95d10a710ece07a8a0915b20eca097c44f014204bc25f84ad172d0f8e1f18cc287ff002418d8ee10b424c1c66183fb81020fce05b83e38b5a23e2179c025085e002422785e30cae4e34a8783f2851b1b1c17986ac8017002401285e3063610bc9c686391dc2113c30d861f07c609949db800b003a020405a81e310d2532c146431b862e0c6a077cee106060cd49838cc3001603ba18dc44f0bc60c6ca8795250cae0a4a1f9c0090b4210bc770844f0bc60a7ca9f82270e164edc98395a7130e006c9ea43b7876e15bc2b393ee87df113c023822f080a012c52d42a79c46370c1538d6487d713ac28943e9921e14021f1c81b057e0782097c44f00960fec09743db9a9606e21bcc0fd15e20de21dbca952ef90ed6970972318c61d6461d43999822301c3ab8bf680ab01542b48563048a4252154c2a917890e0e0a0904c855721a468c8229249207c432942a197622f0c1508bd684471594b484055848a0152097d41d28fe0c7a012c009004a10cc9fe866f004a0024959822313f64ff4219808127f600b41378ee1089e178c155815b0af20e0c27985a1025e2b240de86a30d320c26036830885ef18f417b422d8876576caa5413f827e))) (q (ReplayFast.packedGroup 6 0xa8c0098073299a10bc0ca82bf06060bce05b822a857f533421784510bc6145c2cf85a105460b5432381ac832b206c25c835f27b9004e004800f001601cc2f181950cae18143038271061e028400995fb03ae26e440c82d284e312ec00485a10b3e114400580730bc6020423183f70bd613ac1f5974f04e23d6a009c1950c0a195c004806b0056028400980b700f1028600485a10b3e003c228800b00e6178c1fb85eb09d602841f54195801216842cf806b001e114400585e32a1e145c15887372b4e0a8c0ca81d583aa031c20c94cc8547178c04084330a01065600784510016178c158950f001201ac0158195051b02dc6fb41958012003c22885e32a1e002c28b82b100d600ac135953f05aa10bc1478647288e507c00b8195035908a607e830e81770c1c04a406b8016101c004800b00e6178c03580bb0cae01f456480b517ee30441148bbf0c1a0c3c186875707760bf2114c00f0012002c47e846318222fdc32b8451036201cc2f185ef051a08a431e8bd105460c42146c81b051a303c31e875517a20a8c08a407d8cae00247a88605001216842cf86570016003c0d880730bde02d403e40bb8012178c15f8ac901750afe00784510bc601ac004800b00e616340ea95fb039a53343268433085e1b5415b822b05e501ae004800b001e114403985e300d62b2405d8657016a1bf45fb8c1111fa04bc306830f07ee0e643a58543182504be60481e11036174460740bb8c3209ac36a406b8012002c00781b100e617bc2cf85a100d6195c30280b9256601f615f887b11fa104a035c0090b42167c00784510016178ca8785170e6e569c03e858d0012002c03994cd00d610cc217881b01d202d41af93dd05e612d41cc407d84de09ac30980b507d101aea66843300161b5416a828f0129003e00580090bc6003c32a812f04d601ac01580bb0c2e104403e8d4b19e60d02199d3cd0d3a079406981a9090d03ee07d84cc80fb01cc005812f047e0024137800f0caa178c05d861704fa1044035807d06661cccabf4333801e19542f180bb0c2e002c097806b082201cc11f800904de09ac13e807d016e543c015836101ea07441c8809a80fb0024135826f016e19542f183330e661e443c6864f09860e9c03e81d101e90cce004826b04de02dc32a85e32a1e00ac1b080f503a237da0edd6ed287d02ee0078655001602ec0ed832586260e941d0855e83b70024005812f04d601ac0ed81d500e608fc137827d0176003c2cf80b7064a29940158655070a0e440228a410526192c954968506650c9603e8c1117c62c9c1b4839f17d902ee039800b025e08fc004826f04d609f40ed800f0caa06c42f780b701ea4aa43c8878d097e08a2035c009025e09ac137823f001e195400580730bc60c9497e886903a2185c208835100d609f41a2878d255202ec07a4325801204bc135826f001e0e0431c80bb06490e06004800b025e09ac137823f00e616340ed827d080e02d45d48c1117c60e04a038b1b0705086620386d4825f003c32a800b0012178c62986192a624ef420c84330496543c158872d2b4e086409780c707161dbc1e5830707f50e2e004800f0caa1864a9884190bc64ef4a87800b0562092c39695a7025e031c21985a12c72314c1c5880707e615f41fdc71503590fce063833b095a0d7c238431ba8520c6a063c02b043a072c0638100872313143649352871700240978219001e19542f193bd2a1e18640059531056210cc05b802b00f21a2c9884383a80e418a10cc009001e19542f193bd2a1e186400582b1025e00ac10d8219079207e432682318b124faa10cc0090016003c32a86192a62092c954812f043610cc2c68c5300e60b54323801f01c60cec0d6c38b02c233920afd4470d92540a097c00f0caa002ca9880a58866009620382d6801f002c004807302be04bc015800f035a09bcb34808f072201cc005815f001e00240d6826f025e00acb34808f01020f44012855b1ca208c41dd824307050096039800b02be003c00481ad04de04bc01596690bc62b240478081085e53342d0859f27fa0f4409580250a1e104c10c8c83048644d405290dc811f023c8d54219897e0862012c42f299a08c40124391a402483c50485c122910bfe8d58563235d06b60d6815f00e6002c11f807f07a2003c0af81ad05fe10bc2f1807300160e4430b823f061a09f41dd8bfb18060fcc5fc87530e923004602881b0d2e03d21f9c3bb17ee12fc0c88c010c6a131a1c8c23f085e181c03f830d016e4bea0d6c15f07a2178c039800b02be003c21780090c3e0c3c2d0859f299a04bc05b81ac870736a43a98da6846310bc2f1861f0b42167ca6686b7260e147c20984b9043106b61c181910d724c1c496841281435d3c75d857b1eb500964a582310d724c1c209400f82be002c00480730bc6003c564858d03060f44007812f00124acc1db85e3159216849fe812b04de10cca6685790102057c0058073004a08c42348412804b206cafd854528520c1414983f3004a18ec0504025804a0e440d643f3a35a137c8d743e3819e41c441b91d4801f003c11f815f001601cc17f807f02a609f419b83bb0da647e40fd908085fb41c45ae82fc866f46ac8319693122d07ee58b8ff080c3178c30b8e77082219240dc81fb0b8a0c143368544804b371c6d0874b1b89003e007812f02be) (q (ReplayFast.packedGroup 6 0x178c30d8009271a01cc0058c17001e09f403a82ff025e0eec35c863b0c6a284cb5893b680eb0dcc19b404d80e6002c60b800f0046013403a823f0c1601fc13e815304320cdc1dd8bff00e2386a03ac04d00e6002c60b800f004601d402a807f04fa054c19b83bb177a01c46cf408f9c7638643a7827480eb2564100840710d202d4a658c0f17ee304c3a79201200a56ec87a404d8016008c004821b080e005c32b8073182e003c4ac836b138219f433684810af255ea011c0730012002c60b800f002e01d430581e11036031c01693cb25be020406993fd2566182402685e3017203d4b3485110a32023c20983f70c7e03840118e51025e0dec900412f8776369c3a68daa81c303841218e5081eb002400b80730016305c00780750c16031c9fe86f1010204ac0268579076e06f431f80cb01c2102469782a51af9038669f868f1aa1032e8d591af0d5246b2063c009002e01cc0058c17001e01d430581e110360134050802b03c6162402a807f04fa34c406383bb01c1031e6d185cd1a55028620380b5025e2ea203ac5e30012005c030804d00e6002c60b800f043202dc04d802b103626649e6834700e901862198ed680b700ac2f193910c364f2c96f8419086a034c243404d802e01cc0058c17001e00242f1865704d64e3416a939127964b7c20c84330522532c32480e90056034a00bc00900e6002c60b800f0bc6180c307859f0b42005c28084510a2e1cdca8795a700360fc438c401780e6002c60b800f0c06002408886110b1a005c02d804d12b2072c0eb806101024acc9fe805d00e201b41fc815704ca14642664061816e018434b81ef00aa09f2035c0c72b4d01360058073182e003c30180170012044430885a10bc60134065806b0562108407a93fd2cd21464047813f24020dec050413f854e39441dd82431b4903d630186110b42163405b8061075e0a8402a811501c30bfc19b406b80e6002c60b800f001216843088603002e01ac02d4061816e0cc4504811500c24222065c7190af20edc36e80e10141029605b8c1e81430a9c08a406ba99615f438a853080c3096c94c405b8016101c0398c17001e180c00b80b9181901364cc88ab060e0c14a658530802f01cc0058c17001e180c00486110b1a178c026945d04360b5416d8291051e532c38a8517083a108400b805f00de225402d80610e1601f4ad3806b094e14647998ce51e9e050484190710382410203ecf5b24d23d82035c59f130e569c9da84cb092211bc0c08f3e80c315e41db80e10305016e08886110b42163460b86b71036016c385816106ee007a02dc81b097212b41af81da802f1844301821b28ba044460b81d9288e507c00b81df10360252026c0730016305c00786030012101c0ab804d0a324ff416b404d80e6002c60b800f0c060024203806112b2055c38582130bc6016c18a83170562013421083f905d2032a030c0090016101c0398c17001e180c30885e305aa0a4414794cb0a2e107444a8095103626641af8013190e04a40668fef019e4374116913480b7002c0e686032996192c15b8c0c802704fc1ca400f801600242f1800f08a2004c02d86550e62352c28b806b0371016e00480610012004c02d806b07a1016e004805b0026003c005824b0c261ce403e8a2d063501f60048419001e002c12587390d72016c39b95a7018e004c2d086050c2600ac22885e303f219342c48a7703bd01ae32b826b0c31016e004805b00c354fc1e8801280b7002c0048013001e11442f1805b00c2195c0be40618bc60d4413582b504264f5c30c405b8016101c219800900e6018432b807d0c1a02d40f0881b00b60aea030c00b0149004e00780130caa32aa009c5e3001e002400980610c3e02840e8823f097601ac0ae807100e6002c564830f032a24ac0c892a901ea41c4067970521b9018603580a102ba01c400480730016178c0098ac900c2195c0078451082a10bc306830303aa015415441d5903612b425f82d32552153a0aec0610cae00242f18013159202dc007845102ba187c54380a103a201cc005830f097601ac10a821d0056065449581910e724c4467041958cd6168c1ac80f507c50576030860d085e002403580a1042a0874039800b0bc6004c5648657001e02dc181815d03221ae439c94472622507a0aec00900d6028410a80610cae178c0098ac90056003c228800b00e61adc40d82d303ce58b42c4971902ba194a050c009002601cc00585e31592018432b800f032a12ec18780a10619065600585e300c2195c00784510012004c035802b150e01cc564842f0c1a10d496f80b700ea0ecc0aec739288d028607e8463016e0f8c0ae881507762dd2030c00900261864135823f0bc6185c20c800f08a2543c564806b001601cc0308739014204040ca821500e2121c2e2822b0cda24aa0cac073001600242f180131592185c30c823f04d60404007845100d61064015833310360bca080cc2f2401028601580a1043a071c080931101da507a050c02b05190186004861904d6178c30b842f1592002c03980610605004e005801300d6003c03985e3032a181413880a1061e03f40388378832b01ac0078451001600242f1950f0a2e0ac439b95a703aa003c004859f0b420a8c00580730bc6065430982290a010656004800f08a2178ca87800b0a2e1cdcad3859f0b42) (ReplayFast.packedGroup 6 0x25fc0388065172e074c1d192a6803f0024039800b0026178c00b865500c2305c007801b05e2007a010c0730012002c60b800f002e1954009801b0ed2008419286110e1a0f2c01283070a6100867a88020803701cc0058c17001e005c38880130bc6002432a801b00c202dc2a5401f816e026a00ed1fb03f6420a00dc01300e6002c60b800f002e1c4432a86f10012178c166801d01024acc9fe812b0036007c0268f5100ba0fe42cf86550192056a00fc00b0036002400e93fd0256178c00b8655059a004c0398c17001e1c4437886b7003e033406786a923a9006e004801d27fa04ac95980810bc6002c00b8655059a01cc60b800f022218442cf80130e0e1c3438886f11ea2006c02d805f009a569c0ad802309e203243998793094e12cc0ed4023801201cc0058c17001e005c38386f10e22004c2f18655059a007495993fd02560134ad3870d0c2204440408f510036016c02f802500de167c2c6857d02b6008c27880c9086e225414981cf0252192c1a4924b2ad6132c239806b29ba47e2035c3210e6a47ea026cf5b1ec21aa47af40258b3e15f42e2401b801201cc0058c17001e005c38386b72b4e006c00585e3002e19540398c17001e1d8c28b841d00124ff408886110e22009418987150c960eb41d3833b06be04a40ad40258d6e057c19d94288047178c2434021816a01d200fc7072b4e07340eb81cb0bc6195416681110c221de43b185170c9610840f889cf00d60e9c0f7806d00ba01c41fc826508d6132200ec00b002e19540398c17001e18440098055016e2f0a00dc1110c2219542f18763097212b43648517083a11c401093ea802701cc0058c17001e005c32a800904d6006c016945d080e007402d82f100250076004800b0036517420392b300e6305c00780170e2204842f1865500c200b404081cb039a0adcb7f82e50c965d541e985e10039004e039800b003651740048c17001e005c38881210caa101c016826b05aa016c1488779112a38e400980cd0aca033a00dc00904d601cc0058c17001e005c386865500361da41e4801f2722527415a92a4803f005c00d80730016305c007876905e2002413586550bc6163408882cd004601fc03e801700e6002c60b800f0ed21954011800902220f241e3826b03f208c4325401b802e1954004826b00364e44039800b182e003c388801f043645042c48196803f005c32a800b0049007607680fa8037005c32a800b0bc60b3400480730016305c007858d04d6005c38387110caa178c00d821b05aa0a4414788950e2a06fc00f95a7003a06b43b184b90a2e107421083f2803b0254009c33b0025006e00480730016305c007858d04d6005c3888655080e006c0eb81cd2dfe02cc045401b801209ac00b865501d1005e039800b182e003c004801705e2006c21992b307a255c4a2e938d0596101c19280bb079d006e00e842f002e0024026808f08c6006c22880730016305c007870b0012178c2cf86032a1e1432047d38d07a101fe203805b812a0c1c0d493ea803b005c039800b182e003c004804d08a20284063802b01a6007410a807f0c163a1c4a888c315820dfa00ec0d30056114400e860b0c12032a00ec02b0bc6352c02d8a2d011e00740f240d388a2178c30185170e6e4bca063c073001602840268c17001e005c1788009080e02d460788fd018e30242e892ad1751031e2f1859f0b42180c307850081430134228801700e6002c60b80090bc6195c1358d4b2a1e0284015821b03f24a54326858903bd028632b804d00e6002c60b800f002e0bc40048407014254041658c0c8143178c2cf85a10c1e2b44280404d802e01341e8407f867a01fc74382c1074a031c325407f8bc64e446a583cc80eb101c3018c0c809b005c00485e30cae09ac026821b00ea4e440f08d4b252901d6004821b005609ac32b801700e6002c60b800f0b1a0c94a65929503be1624325807d03f1008e0e682b50c95005e01180170866020423180090cde4ff200bc023002e01cc0058c17001e002403a842f08c64e3402a810f020101d6039800b182e003c0048017004601d403f802b0142182c30480cb0976276c02a8396819711442f181e103c61a94543801d0356152427f40a180fe01d4011845100e6002c60b800f0012178c0508215090e031e4e0866d0cee1c62050c00900e6002c60b800f002e008c228807500fe00ac02d823f020203f4047c5e3064e0cca03fc0750046005c039800b182e003c00485e3080e02d45fb82ab0432182c30480a100fe2564607407f91fa1d643a78c070942304a03ac0170016002432b826b009a086c8a081e10b12206c654404d8016195c012402380120134959801708664e349fe80730016305c007802312b201d428d8519061202e203ac009002e01349fe812b08664e34039800b182e003c01189590de215e403a807f080e21a4a6583b7011d01fe039800b182e003c3788009009a4acc9fe812b0bc6005c030807508664e34065857904de008c4ac8071076e023c17b8dac80eb480490786a92411013600b8009009a10bc9c680730016305c007802300ea08fc305807f04fa031c2ad8337077602dc5ff40c7847e01fc0e88959016e0ed434b8be680eb01cc005801700120134217938d182e003c01189590bc6186c02a807f04fa01d42ad83370776276c5de4075885e))))) (q (q (q (ReplayFast.packedGroup 6 0xa042dc884100065c24406408d80e2023484e8cb5221102360388b3b03fd01c6038808f21f2487c8dc808d0199023e90f85932372423412f9298811b0ee412e85db05024dec156965902c620348a687ff0a16594a03ec7cd10b501d61dc825d183222744098b4280e3487c90b91b900df164c2ed824726a101ae8bf82ef23b1017e141824527862bb202dc05b00be423406680092442316487c405f80b603340a1805b001203342b783bd00be05fc00c893b2106217c43387ff0fe2068407f81031f3610140239033283e0f1482c405f819a427c0a38019010e48343de87ef034203fc081901b080a011ca0f805e80cb15bc0b285df1275018604387b910be531202dc7450012016c03a842f00c2019406783d10b5a01ac274815527fa01b4293806f0e4a01c4340915e80df1a048c4406d82aa10bc21584b680d71d142d680cf085e159c004806d047e01ac392844700e244a4528813102ce5aec32e888480db10bc3a2800912aa01b43928e2e80db159c035d1bd2c4e4542032c06100ea10bc2b3805b0e8a0024032872500d6033c1e885ad00da01c4037906480e31d140388e2e80df033c0a3823f0e8a16b41e884e9085e0024037808d0e820eac372877500f902363a283d1198a146428a8e771c3e130c19d80bb18c901be004809480db10bc3a2800912aa38ba035c05b00ea018403287250ace1d1400483d10b5a01b4821816700d6026c717406d80b601d4030806500de3d3c3a285ad047e111c3928567001202343db88732d7601b4894406f80ca1c942178745001225541e885ad1c5d019621785670e8a00248de9091078601bc8a884e900ca023c11f80890f7a033c1e887ef028e068404a80c700e31d041d586e500e1031e3a28c05198a0b7c28a8e771c3e0cec05dc0d51c09025671486e50eea0a52047c42f0012255406783d104b636aa032c009237a0f0c2b38745011e08fc04487bd0fde033c1e881472c8614dc0328bff1982388416f84a91d4101963a28064811f0f0c3a280cf07a2096c6d2406fadf62c34ab1406180ea159c02d87450012033c1de806128ba01bc392842f001209b44aa80cf011e13a40aa8c41148e149c9208c872c1a33146d5837d1c09023e067800902861dac0bd80c9018d01be8068143011d0186004805b00ea033c05d8725077a10bc3a2806f04d6018404a816f205e04d4860406f819e10bc004895500de02540b7824f205d032621789551a0a31ec28c861d1a465af41b68d0c818f1dac0bd80c72d863442063c76b02f6347205dd09100e643f203ac5670e8a15e4032805b019e0ef43a285790ace002405d843304da255403a921b0e4a38a487b816f0d22347203ac7450012033c1de856700ea052ca2e8009201a023e04790fc8177016c06783bd0e8a15e42b3800900ea159c004921b2122134c0a586f91101023e0b78c5b284a0aca03ac72500d5016e3a2800900b60f0c03a872500d901d602d83c300ea0a7c2b18745001201942bc83d1137a219c3f8808f1a2606740cf8c8702564ff417a80d11c01023e0b3816f216e439c045c1550286330203ac05b053e0f0c3a280b707a22ffa02dc05b00ea10bc3a28009011e1c947a983d10b5a38bc3a083ab0dca1dd44aa807d860a185ca2180ca80eb016c2178745001201d4a2e826d12aa022c392807d077a0254717816702de274c634818519da05540818fa280fb158c3928e6700fa3ea40818e53098231a203ec56302de01f47838e8a8117517421d856308b22174433925d0fe202ec1de80c701163ed2063c16f016902ee8738c5b1ff101d602d842f00ea1d1400480bb018e08fc13580c90e820eac37296c30eea0c1430b92dd019640ac929905081970ef419540c98e4a30dc06482c520560ef471740c7885e1d1439285630012255421d845910ca21dc064902b077a1d74378861d277a031a064c7250e8a05bc03e8095077a3ac2063c5d70876006422c8c3710ca02cc453862d0c5216bc144853b205902ee21d8563206e11640b788670fe241ec05ac1430565028621580b88137325468940959a421a44717408fa1b23d4c0b7814305661fbc43189bc8117040cab0407f877a4b2202dc0750e8a00242bc805a80cb0f442d68e2280b7158c3a2805b0876158c03291c521b205bc22c88670fe207147a940658ac6022ca2e826d087601fc032408b8876158c22c885f15ba426409e907a80ff10ec22a926910ba163492e861918b61bc4a74910480cb3e7c80a8433028a019203ec43b0ac6116442e887324ba006439287451e8a05bcae4803b1a42547c29e853f190e583414584d70d6a122471788710782208a03ac43b046501ce0dd81471dbd016e3928e672d861dd402d8cca80e31dd418283532886185a036c29f050601b4b108e2f10120a7c14196cf1be901be4aa8dd080db37d4b618de280d7399cb618e2280cb134c43c40618dca1cec3ba8d0a80bf465c777910a80bb04ec95d808307ed016e3a0873b060a19ac2a240558aea5aa2026c44d145d00962178dfe804710bc2d140218b3e13f200fc565020900761238bf0803715d466c401780560dba009c00927b1003e2258d6c801709347374009801201cc00580170caa305c00787110026006c17887810042178c030821900561da4386801f067a01541ed89c7084211449c8864b003a071c4e0867d01de) (q (ReplayFast.packedGroup 6 0x51eac08227026e014c27184310102051c2b8801903562aa40f581fb0092071486e825129a507ae0f290f28357114422690f2828f188c21e81e50032546c87840498ae2138c4c886410092075a029c13700a606ac061800903d607dca0289bd10be1ee4043814721cd07de004910b298a217c3dc9079010d07ae01892ff047e4cb41f0858d2eea3d1400481f7246e5cacac141ab80a604dc0ab81ab206649a44de85650b1a21944538877049640d4004842f206e1664813826b2eea40e4392902b077a1d7c3ae85cb0de23e0c31441cf8dee58020d5c05302ae00c4a8d8171001207dc7a2909e80a704dc0d580c3001230ac02981cf2b52444a0e7c42f09c6531442f85711149014e061842f09c610fc01895db266e058c0598571147e014c203818d180d06ae0d58137039e40d4004842f053a006481694dd08e6565c0e8c1d7147e0a647ab41cf835604dc00c81f7039e10fcaed8210839f421c00481d4835704dc27196e32e420064b809037205a054c2b794f3207103c62ce928f049a1ff40788845292a07ac019880503a104de3ec8137001206ac88194d304a243820d5c009087e00c40d5843f00320024b80920502062bf4a56946722ae156c11841abaa36073a09bc7d9026e08b40d59105220249a44de858d10be21843e887b104be440c136952921864ff40959628835704dc01881f70355073e7a2922a83573d149164137845a08cc040801904be04dc219826d03564414876844d23da5314a94858d10be218486187b1005a4f4c2ee882109a20fdc2f2944b0426411a0d5c019039e0994136802d257e56ec2c6820103c6411c96f81ab28950996ace81f72321097ea8d8233887e10f4882422d845a08cc12dc009018508ceb4482328497055ca8d4233845a00248189701212d08b61168233106e074c8824233845a5a2484c422da80a5a24116423182c61892116c1f7206108ae00c9087261a414a114c2512e3d086611381e583de079210ac16f0aca2144ad14209849248ba101c165245d07fe2ee971c83f710c404084230bd615c42f48987126507e61058c7e811b093404641f38262059451b94a083e3321c17a41ef82aa13a47968431089a124c2b88d89281e2aa4a37894c83cb10c4040844d0926138c18e8a3f03ae0fdc4c483b119be05e418c858683bf5d5416a41db82ca35aa0ecc72103af15c4abe41d5803242120e9d72b2a3907461048276839f07dc90341058d7a041209bd23103ee440a02bc0c1026e0bbc02b417d887e05f20e6c0192005072e7c58f9d087e07ca008ca19002101761aa86eb00b9046e08d90c4838f42dc00490b4838b43cc00490f08237046ca6241bf89261a1a0decffb13523b0a099c0c109aa04cc1ad934126fa063496041bb9aee32840488bce837322744098840835b1bec2ce9485035a21142069660835b538ca42419d829615840b7867509c1065e00c91ac832b10e4a8841918bb6063e12892a08313094c86b4185ae0a060e7f8817d887a43620b0c0090db103d621d80f482bf198c004866082bb00648294157887e10ec819410f887e043a0a9c5932c09053e00c90ce827b26a4055412f87fa22a416c4055884e015495140fd8032421a07ac43f2e9503b623c8b0a80e301c4076811501ea03f409791bb21ae04847f480192362159421d8f391e7a053c897801f276204f48e7414f8aee3c62097cb59238503f603880ed01ea045407e812f1fd204868dd85650242435a097d1bb0aca02dc00c91b10aee101460340fd81da03d48dd80712386134c2b2814f20d503d603880ed022a03f409796b501e904f6241813a81eb04f48db90d101ea14bc7f1413fa85a1f1a07ac4310aee089c014813f0b26136c8948155126659a407a8473047e46f41f292b1275d04fe8688593027e44a48688449103e3d4a09fc4310aee089c0aa893301ea11cc8de83e50bb25c6c41e413dad6a46dc86891ab02de520c3e2883f007a15dc2ed949b225224cc2399328825f01c407696b5025e434209dc0470ee504d67f68524825f134c4fb86ca8253080c814412182de3c1a082c6bb080103f607680712d6a419412992db20c903ee5ee827281db03b403880fd020a04a40908fb3137a217492e95c7019603ec76d90b48253041407e807101da0484888801921e21594792843b08ae219443388110fe2328c81a8431065e59f485a81552d3603d4887412180e23c4c07e41118aca03a2087c0191dce45f2082c0fd00e210ec96b4101803240b207ec0ed00e259bc87d80fd229e0a04a8480ce81fb03f487d816f0892055407d802910fa0a0411f80cf077257da07dc0b901f503f687d816f0892423c3d290fa81f751c4016843102aa09cc04f40f5808e15dc54e844f045e0c2a077c393050216944498003111903b6b37807101da440c789921881db2d6403840e9831e568a03ec07d26990076103801c81c301f427040d38f8a02aa063c0c71935034600c920481771efc40880ba81973e7462d903481930814acf40c7843e14d476140bb848a575204dc1432ac902363ff81a528d61b8ca6f407180e202348e4970121a9025623c8c4f273d023604680712cde48d404a90192b72442204ac019241600a48849689245603341dc84050aee386c71c889b012a345c11f81652cd2456204acc0d1c360c8c44d81891a2d023e21f83b90bb6) (ReplayFast.packedGroup 6 0x18c7c98ff9019a159421e95f480c7089c0198055014a016c032806301863e7c10a8f9a80cb01947408f9f1f163e6c0b7873d0f8a49743ff885d078a24ec03f40658286021c3dc885f192226f480d405b803e029402a8033044e016c031843f03ae28fc390816301863e7c7ce82890e7a515498740639f6a5c847d9405b885e36242f2844d0106075c79680230d72125200fc033003e002402d8063019a5ad419740638012018c0328fc480c704c4031843f02360d3412885db0219046e00481c12031018e0048fb31f6210ecb47405b803e089c0198055014a016c21880810032018c0248fee80c7020421884230bae002400c811b1f7e3e8c7e38063087e09447e581cf08b5046e04084310846175c00480190262046c7d59001087e0944090c34d0219046e040811588620122086c1650cba1f14a50800300025d9c11d406389c6114418e8573058620ec32c8731093612640bc95dd0235007e113803300aa029402d8019003e04347df8fab200604547f7401f80c63a2c7478fbd1f523fe400f80cc80c7018c7e48fc51f4605bc0908fcb10a224ea090c5ab00cb5ad47e3406381ea10c409880651f6a406c031816509b61fa440f82b3203e04848114065826203d403285ab00c2045a090c26d00b1045e7d996651f61019609880f500ca3ed480d8063204605943f482b280cb045c032901d1d323a7400f40658262019208bcfb11f6e15942ca410d844e02940f2805a81e30d34078405b80b602fe0048055006602fc004825b0219016e019805b1f7a3e4c7d48ff92ac605943a187b680b7016c7c68f9f1f1604560988061869a0594078405b829a021c3db925b0f7e201402d8061049e045c7da410d83223e7205fcd4f1f25029601980bf014a5a24086800920265c047d7410d9f5e0434808816f202a3bf439e410d9f5e405421e810d00323ffc226843d086636242eb8289298a219442e88a724ba18acb5180a8821b546c80940fba88a1c02052c033014a3e64b9a80870f764abc07d80092536404a07dcf99202a5cd403040a580aa00cc052800901f6030c7c940fb8012096c0e540a5817e00cc07d8f932e6a029207dc03301f604347cf8f8b1f361774a789260821b052c01980a481f713bc07d80191f2a124c00c8f95089a3e7c7c582890bba0a742b5954d10ca2174453925d0c5a50d439e40fb8296029205fc0332d123f0c7f9834d017e3ebc21f816501e24054004901304a207cc0018001060103c62ee82890e7a1f143ef87ff263e044a05fc4fb1fe604c47e14065877a0192052c061202a45d47da407f9f4211f47c740639f6a48f480d405b9f1a50147e4405580aa016c01980631f760554218807f017203ec04f407f80663d4c02a805b00c63eec0aa84e927fa3f34293814305de02e45b840638066018c8fb8fe680c700cc02d8055021a10c4040822700323f8402481e480b700ccb448fe480ab00cc02d80551fd1016e01980091fd63e447d38c591ea50156b808fa6806700cc02d80630066016c078822709c601540408431014a15c403f8451155207ec02481952a350296ac090d680ab03c42b8803300aa04540af856f01490156019805b00aa018e05f951b0241015607880630862020411384e30ae60154094845110760b0c3988423155203e423384a30bd257743c7894d07464ba202ac0f10ae6138c03184310102089c28f870f025211442118aa900a904a607880630066016c03fc22703ca051a031c03300fe02fc094845710be1ee40318086824304848e4407f81e201fc161803300b6124c0ca815882370e8c3c8407f8066016c09b81d3023601fa0acc0192a3646c20a3c01923625c848d94137a0da5c84835411b831240a203fc1832051016e02d8033023602e4959800900fe115c42e925d0db2567462d916280b700cc004811b00fe03c4094813700b504a60949068826f1c440048457192e061202dc05b0229046e004801901e200cc113811b01724acc7a981e50046433c8ae82fb15fa050c177912702aa2dc208dc00901e200cc08d906d185604542b7817d21b25cac22a411b81e2138c2178033044e04dc226815907ee15242f2811b028e04542b78bee828f138c2b995971552261a08dd0291856050408d41378032418c8678c2b2e5624ec08a411b82fe0452078c0330fb2040ca6890d281cf43540da90d8817f10fc21d90d480b7198402d407f887a10ec8e540598cb61c44bba85770c3a58e466b851f0b0a02fa029c43109d20554a3883d90a4900d652194c4806704dc11380530862051cac0803304da00d40168c412cd204ac081805924d226f42b28edb0b1a219c85697750fe2377485c405980123be488580cd08fa01fc886403584da00d44de885f10c21f4441f87b107be11cc0818edb2802000402c815501ce291c0ee961080b342a4bb590ac806b002408d910a806756040a38053006609a40fb81ea806704dc02981472b0210c4078802d188259a40958103042210ec93489bd0aca3b6c42f886110ce42d476e8ed9107e07a43d887f10b220f7ca0080590342066c391803500660ca41c7879e842344240c880cc81e3040c07881f797e649a2078cef31dee4424862930d01e107ae3139108828f04dc02982272b02051c004801903ca07ac77490dd0206050c0fb847d21ea01fe2b7807f127507de00c9529217d))) (q (ReplayFast.packedGroup 6 0x2aa44c38f570de2091c140912b0252224a032c43f010210c421185d71ea60944032408f80c6007c8f1801920c60064484902c80c7018400f8125010200a40578431084602742eb823f2541018600f8063024a478c030813500324764123808f21e504d6030801f0032478c8d94061803e478c03080190862138c12385712e024374b4d96ad101a42bc4a1813480c3007c8f18f53003210c427190cf029a15c40a1828900c204a48938893026b055409a414d84a23d4a093c1550a49049600f91e300325c04816406380c6007c0928127028f02bc09bc4311165049e09380fc8253497494e96db2a75049e1ee85930451049600f8125015e08aa092c01f045600a4218809d047e049400c976522fd04962c9971e824711fcb52411b83524504b8b9428822f0c54b0a410da96246b207ad1e32329031e24b821707dd0296828848520e101a61e287f7059d0106103804080c7478c00f40558e8a197c0384053a4ba031a020c1a504820b72019d66901ed007e029803300aa007c00c804112124002020c069014a015400f8063087e00cc0208053203e115c42f885d0ffe497419782810486231c0018237046a175c1a68f3b1f8d0296034801f00aa10fc019805327823e72034d70100a9018e02a97010066014c031405580a6007c019806900aa4b5c7d9406980d2020400f805300663ecc0208fb52d123ebc21884230bae0294b4c8fa4814b01a400f829f00665a247d78431010201047da802d017251c400c80491f5501a60298033003e3ecc59d8f8a806700ccadc806880d70554274867b28e101a6019829f0172029407a8069081601ac21896b5218a00b4acc94d280d300cc0528053008201a4416951a81eb00cc0528041019601a40a980e98ad615948804069803206ac03440cb80325a2487640a580660a7c02980b9003201040e2910f01120294884843b137a49a442e925d2782032c5f9802d28e23b6c0e340a5853e124c2b882c32222057c2ff4089ad12440a035d51b1676055a034c4931626164c107802f0ba50106052801f053e014c05c806900d6176408d8041087a3ec407489bd0862217c08b89431f4659340aa8bdd1f4901a6035801f053e046c02080670172006407a8431011201a40aa947117ba00349208163037a07bc7e84069803e022414280f50032019c035811b0082188c0f28fbf02ca3b0c3e580691fdd022602080f50032019c08d8623011103d605280e9803e01ac08d843d1f5e32947d440a5ae0201ae029801f02363ecc0358111203101ae035811b00a600648008e970082188c0f2408983ca3eaa035c0530236018eb449012808301040298019003e018c7ca8f9d1f1601ac0448ec30f964974453885d043e26f439081d71f3502260b1816f147e3e6a035c0410149018e00f843d024a014c00f80410db63eca020c43d00a600cc42c93c10081016e2bb8c0680a7002402d8053039a01ac00c805b00a6007c7f7829f011213a4031815527fa3f4429382ef004a40141dd80c987a21992044c0530032016c7df801f00325ab47f7406b803e014c00c805b1fde3ffc00496350111018e00c805300b6018a029c0530012016c00f829f1f6a01ac7a88eef1fb5014e074806b00b6007c14f80b9256603d4274815500da014ca38823f0ab60034ad1812710be03241a587ff25a903d6035801f053e02e4959805b01ea3f3c7de8fa90482080a07ad6ad1f4619a47dc8ae5078903a600f829f00d6016c05c92b301d254a47ea40e980d60a7c05c92b300b610f4a4f885f05da03267e783571f4901ae004805b00d63e7c00f82450012016c0358f9f2e0a3ed2035c01f00b601ac0648f9b0aca03a47c540c9803e0324a628865114e10f40ec81f48193016c052c06b2d123e62044c693293d01ae1fa801e80b7046c052805b0066006414f800923b202e4959917f00d6081412a8088817f5a24903405b814a016c019829f001202fc07a80b92566115c432885d10c2204492e87b1021a048c4e580c8821b232486440bf814a02fc033800903c9029602d810c8113203caf4405b80660a7c02d8f510066216405281ed048642f202dc033298a21944538811087a4afc42c805b053e05a40444123840a0954add90e6817f02fc019800902361f6412191ea823700cca6288610f623ae205fc033001202fc3ec95b92209032600490e701924322086c05b00660024adc9036817f00cc052c43d298a4afc4328811114e022614196712c95016e019805b048a0fd400480890f72217cb8289bd221630acac1911280b700cc1fa824500125c1441b910480ab10fc21d8fb0803f029402a80330032007c02d843102aa310405f8fef1fa201740869000817f029402d843100aa007c0aa8c410066089c05f800902363f3cbb2832e82373cec2eb81550862310408d81ef02465ad47eb412384c64a8208dc009086205546208fd903de072480c40bf814a016c2188055003e05546208033044e02fc7d48ff91f9e017414487fd065d02fe2188155188201740f280bf02363f6c7d282151fad046e218810d8b3a123417387f90de22114b6e9666817f407c7ec8fb320320924929407f878a1fdc246405d8862055462084e904da291c091858129520ea41aa805d0cd619dc642405b817e016a032d1df252d016e00c803300b60734031cf9519223fba02dc03300b6) (q (ReplayFast.packedGroup 6 0x21844de903323c60b3c0524059a65603d4078829f00b2007c05f91e30026034421f845710ba5a240304013803e011c2028105002e09bc040802b00ce0024b34812f083a107c00985a10b3e15f42e19715091e00cc34183f90e1601ec9de84a52882057a05fc01700b209bc00c801f01a200ac21f8009017e115cb34885f23b217248a340f5803e03c414f80d1002e002407e80b723c6101484f9689181a159484c805b80b6057a078c0d1003e01640158017001203c4a2e93fd04de04ac00c91b323c6472c4de885d247a44c4b349689238903c60688059002e002400f906d04d603f48f18405213e49a4b44858d21325dd404440bf8032005c00480be81a310fca62885d24ba57244328877114e217c3ff85dd051200d439e96f90c5a18aca9d816502de05b436b85b70b62000c11e91ed29ba0b842cb85cb08c220c433388d510aa208c395856b09f20f043b04089802e09ac00f821b001245040f085a71036355a034cc5f19e9018692e843f002e0024785922c80b33bbc02c808900d2005c00491970aca05bc4de92c700c10166044806900b2005c00491cb0392459a044c069003210fc00b8009003e478c773917e80d3016421f801f01e201a404491e3296203d40688111231903d611195f4811301a40788059003210fc04480d1296245e2044c019087e0432034d52901e2016421f801f011200a40348285022203d402391e3080a46342b5949f10ca219c40887f1019a0ee40a582af2892068207ac06901e2006421f9179293e2194408969b22d503c6a9480f100b210fc36d8019003e45748f1818b22c503c6a9480f1022210fc07a80cd07725a6c12185b907ae203207ac017003e016404480f1050a006400491e309c615c48b583b901ea44640368155008a0094305829707a2378a07ac43f1589022600f815d23c60222078d52900d3016400c801f22ba478c03440eb8ffe0f12068c71d27ee095c3df87b710224974083406980b2458c7a080688113413c088905880d301a48b14059887e005c0048059011252c40688eef23210346777808900b2006421f80170012007c075917e8113016400f801728ba002482e80fd23c6072484f4059aa52022400c843f003e0164a58917923c6062c8c64089aa52022421f801f01a203ae8f180eb0aaa57d2075c0170cb615dc0db40d1803231648b54089aa520162034c16f0e79016600f801728ba05748f1821520b100ee2178058807316640344017803e005c00c803b007243c48f195c7221100e601d8cb5007100ee00b803b011200e400f801700760cbc1dc8eff1df640d4078802b01a2442421d8565137a217c432886710221fc4b3e90b52cd208fca6e967b03d20ab410692bf08f611dc0b5858f01d5034600b801f00760064ac2403b81e203d400b832f021e00ec00b814301a25a24915403b803e00ac01d8405086200e40878017065e0ee421f814301a2115ca6e885f08e61f7c3ff812502aa59a4b338ccd058e32e2092c71b22b1043e00f802b23c600ee00b803b002e00e421f845710ba497419783b900320a048cf80ab047e0594b34914481eb10fc00b803908ae217492e80f51e22427207ac01f002e478c0ea40f1802e03c4863801f002e006487891e303924422078c0f11dde005c00f80391e2603d2068c0d1007103c600b810e81a315944de816f258e49c201cc039002e007c86b801923620344094906a81a3005c19781250073030c00f8017007203c481a80af154a43c421c814729f2440a01cc0f1003e005c01c80af028e2a9401dd68901a100e600c843f003e03c400b8ecd1da20754023840523c6507c84e817101fe15940b789bd24d200e401d885f10ca2174433858f107e07a43d1925d0fe20f7c39e951f033e1c8c143888f0f3e16ec194832d0ba903c600f801701e2006409390d7236204a621f91e303164722093c0c301e3005c0789165003e00648d891e303924722092c143003e005c86b80192362478c8e4816f0aca1014b4489bd23ee470c433912f0fe205541598633198d03c6b448017065e007c07890c7206a440c1778029015e10c404e823f034a1bba078c125003e02bc00b832f01e2463c06882ef080a0e745f140f1803e02bc0148081002e10c4a38809d047e03c48f1840502f6076c5ca40f1803210fc0a18017228a05948fb812101e2482c2eb84232421049600b801f03aa478c84e8e7d24d1046e1218614802f4c5400b4107850a3bd4761408f8cb2018e95a8c670f250116218804480c359ec8b9404589d2049a00dc1990fda036200bc01700365ad402297012cde4352022c0452d6a007c39784312d125c048804045ad6a164c9dc81ea8087098c23c81510359006e1258017803e005c03091e32d12065c00c890921d9005e030812500c65a2400f91e3015e22cc20a841104d2069cb8090ed08724a6c41e92af1092218422d8453220e156c778829f057a056c00b801b2672041c08484af02360c7c0bb85508037478c8768ef1053e0af4017804500864cec95a801b2209018e09280632eca164c04a85f080cb11e40994063803e478c030859300324ee4876406180c2018c0478067003e019409491e30032020421884230bd2175c2f590dd1dd209741dc898703f63d5c85786f1161104a600c801f23c6433a032c06700ca020421884230bd2138c22885eb0ae2) (ReplayFast.packedGroup 6 0xedc38f817d1cbd01c622481850bb605bc9ef406f8b2602c4202804b02762a748f18047035e01bc0b880af00e101be2c991e300de02bc065824d02de033c13c82ef1a0207c46c74071805256bc16c406f889210140258a9d035e164c058813b008e176c03780f7004e00a4b2e81c080df164c20295af01960934067839d04f20bbc6c740638b263a0a015c06f00c600ac0d48b3b01f900ae01591e3032a20940cd402b8056021405b8047080a01e4100807101764e0a038c047010a1014a0f80ff23c605640a089ef143605bc3dd87bd000600043e987ef24ce03640cc835d019d01be0318071038a088408280fd00de06a2110c02d0352033c2188081017251c4099804904e205aa038c44f00e210148f18115822a066c0f7c9830e0104562ed85932682211441e8557189a0e4c0ac4071889e1014adf8a9d23c6011c117802b00e2072c0c1819503360a04067950902860ee40a98f3b28e259a40aa82210c86555c6504071953a478c2278047045e164c0dc8071022a0562038c5db0892597403880ef031101c60b784490bb6033c0a1825103de057c03882b328fa17da0f7c22101de04a20dcc0a502e211240774115819e0a040dc839280c7018c08a9315035104568f1844f008e08bc10d802b053e089c04284051b3a2a7409d83ef009656fca0f8497095603fc0478115262a066a08ad315032e05044f7816f0ace2c3a031c063022a06a42ed813702d6124c2c99341108a155cb86810128a21a1c0b1937d026504de626883d26c504568f18aa5015e072c0b885930719018e09b808300c604dc04191e3038a039604081ef0229020e08280af0309018e09b8063035207140b584311882176c22480cf02aa09441154063853e089c22781470056011c10d81cb011205c41f784051b3a2a7409d85db02de1124a0f95bf091e12acb2e84a50382020c20b80cf0286094403182c905a2196431a81b71906147419c406386260c54044829f044e352c07280631a260ef40db408389d2020c2278f4d04ce097c35086312a0104de09b8aa5020904de5528137038909d60408431084505f637b86fb02f909c626d8449103d099605680ce84bf020c27483f684b74f140cf409196ca0244628412184860482005c1d702d202fc067800b02a107ce0f980ce84af17f4067424f906a0342125c1f50155014e43a805284470594111424583ea4cba05ec0bd1895090662c80ce84774964055423590061f8cb5b40538896014a0fdcc5d03f5048e2bb812283df31740f74233888609fa019c00d0065078e0f189b103cd085e225821681370554067822d013508c60aa922f046208fc1a59669001a52a2102c031040a4f42118c44b0bba0a240d28d87015508b621882fb0d4a1aacb33422b824204ca114c165026201a466d81ba844705bc0a6421f826607f601881fd2821006e0b280c10035085e144928309b908565c7889b179d04860988120842708149e7421185da1f12107c28925060f12106cc7d029d081e9a580f080fb4d343e588a700fa14cc10f401380260e6a101c013077d07de00992e483eb004c68f41ed80262d220f5c013115d07a600985c683bb004c58f41db802658aa0ebc013244907560098e9283a7004c7bc41cf80263dc2067c013019d073600990908397004c84741c980263dba0e3c0131ed507160098f968383004c82141b78026424a0dac0131ef906b60098f748357004c77641a98026402a0d0c013230d067e00991fc8337004c90f41978026489a0cac0132375062e00991bc8313004c8db41858026422a0c1c013243105fe0098f6c82fb004c90e41798026485a0b8c013211905ae009900882d3004c9104161802640320aec0132435056e009922882b3004c8dc4157802642c20a9c013229d05460099150829f004c88d414d8026453209ac013229504ce0098fc0825f004c8a14129802644a2093c01323fd04960098ffc8223004c8bb410f802641fa086c01323f1041e00991aa820b004c80341018026403a07ec0131fc503d6009918481e3004c8af40e98026462a073c0131fa5034600991828197004c82a40bf80264622052c01320c902260098ebe80f7004c87e4067802643e2030c0132181016e00990f680b3004c875403580263eb200fc013205d006600990fa802f004c87f4015a1a2004e02c8015002e002400985ef003e00640e291e32b8e442a009c01500b2005c004903700265a248824013802a016400b85ef003e517400490d9003207148f186af0026432200ad40500c2019c02d8089014a005c004829f052e007c8f18059298a03a443288a704de06c42028047005210f42f782832c9607d401a8de51bd616bc36b857905721df43c497150e8a570c6ef8def0956005403d82f91bb5029600f808923c6016c02c9529298a430cb6c90c48113016c02c80ca80cf007c00b806128ba016c02c800921a6053c8f180e680c3016c21e8059003e40c405291e32f0254f202dc059002e018414f805b0032019c9fe815500264374b5690ae80cf0164a9494c50d2642f202dc01f00b202dc00c902d23c610148198c0d0aca016a030c01700b2007c030945d00ce004c0a74067803e005ca2e805902c1018602c801700ce007c8148ea500c211f481c856f014a1014044858d2c09029602c810080c3016400f90270b324e0442292af0ff2)))) (q (q (ReplayFast.packedGroup 6 0x4ff413784d30256033c06b816f0ac20584397818b24e20d9c3f54033803a00840e680d3027203040198169089205cc52b87e30f92036c0eb84331e0a4cdc0b0872f0502062a06dc01d018204e4019816914ae1f8c22484d50bb6103a019c01d09aa00cc00e816509aa293c3f087d327520582069c01d017e04e406080d302d2295c3f092af0b324d02069c4d5005e059452787e1255e43a2019d1e30066049a05dc02f003a02fc12685db0b3a4d42047cb23047100160818004805f00bc047819f003a3d8c0eb408f803a00bc0eb82890896478c0fe81a880ef023c097402f81ee02ec03b802f23c6034c06d80df101a5a6c06740df81b609bc0148289003a0a5c3ff883f019e090c23c934124fa35ec2c681a303c5036e7b1810681a700bc8f1807701a603c4083947300df1f143ff806e81a700bc8f180770512112c06987c50152491400081111e6e033c400814b0fa603b2069c7ff1e6e2ccc088402f81a601dc22580f7017203f495980e71e6e31c43ff84d1005d034e03b8289003a0a5c027810101ed01de00e829701ee062c140807723c6040203bc01d03160a04093807724c902ee05d801d01ee5174a308160817703dca2e844b0512177408a80d3026613bca7a802f8bba0a2422587c5114202a4a3980ab005e04940b1844d0926100c31780ba81a7059489b80d280df0f1406740058ffe1f4406f80db00de001411e8365019d0456144844b03f9040605c92b3040608945d040ffa8b2039a07bc02129ea1ebc07b9411038903dea7a87c523c60084087801d28e6073206cc01d00420734052934d248a03560e280c7a3c6043a061c02104d60f1406540bb889a0522058cf772d7d02760c595cf020d025621285ec811b050451340858ace1652011c02327d901ce14491dc8043090400e89ef0f6e49749df816100424f1409391e302d2011e14091dc8043007412093bf02c2062c4f793ad02ba1eec95787b7109205040da8227008e058c0b2816f02a205a48f18571024e030c9c085292a9e289c2178023017e16bc241847300423ccc2a992e31ead011e067801d04824efc0b0818b13de1ef49d6815d0fde1eec3e987b724ba1efc3fc8141036a089ca418127008e10148f1816900e6286c0ad80030002023405f847d010a075c06c819906ba499a042c141010a03fca0f80bf03d616640e180d51d05023e09991e30299023613085992ed1022e00e81d7269a0a140d491dd24ca066c8f1819e80f317d499d406f8fa21ffc94280da80a3082c028404b8f9a4d22024d29b039500760048049003a00c4025806f2662072a037c1d328c22bf40c181fb02a5012e024801d0a5e066a024c027003901160ba8726807f51c4111817b07a20122013d4812821007601381a9003a2cec013801d018603f2019c0c1025a0594281401d804e0714013801d2cde03f200ec027003a04940198105008a05ac22285db009604cc277803f02022b840b18077290500fe0928033020a15b437a94e8806700f422281d5006607ec0f98132806700f40b5816f007e10c43ef81db02aa310404680e6804f009c00e80c3262a096c0ca4027803a009c019806f030606547a4819e80ef53d43e24071818204b4aaa406facde0624032c0cf0df60944032404b89aa05949c540458bb627ca019c033008a067c222819503a6033c025827503f6175c09081528097065406783b9088a046c0cd40458066033c02282750bae063a022c0cf009615dc022822300de0ee49bd406f82b209c40944045819e094402286f100cb176cb65404b819e057c1e885ad0116088c0bd8d12809316b45c94033839659bc0524027804e00cc024818303424e7c2cc88450ff20b3c06740498b26033c04a824e8067009c00e80330e5e10540248183033e11e41ef883d10862124948954f09062d640cd9731032e142406740498322033a019c1cb021e061422285db006605c42c983e1267e211441e81c10aae2124b86954f036e120c343403393e6043a013c01d004e072c0cf80af028e56bc01e81a104ca054a013c01d004e0a7c11383d50b2602c4019845109c615c45548049005202bc2188275013a17ac2eb85e9047e261c7ab86f12d910126bb280ca8067009c2c98033015e56bc0bd8223173500ce065810f02e200f49c09423107900ae07a8271029d009e0a3810f007a11142ed859307c220f492e881d09a2029c0b7817108a20b8a00ec027003a00ac0d4814101ce167498c40278056007401391e3033606842cc8a1b000625dc0674027a62a0076015801d038a06a4073859d004e04149a08843252211e40a280652caa51e4099816b037e0402013c5db086202040138133009205ac224965c804f10c40408b8103aa3cb42748f4d0246095c080401d889e011c1ea840523c62a7409d804b00de00740e5819b010200a40f78027030500761ea806f0276101454e91e300e2012c02380290066164c227811503120074068403387aa164c0588027835e009c139803280e3164c0dc406f8276125c241844f080a56fc0258a9d23c6011c11783e703da01bc0e5819b034200a405784490b32031c7208077094a12c404781970ace4ec472d815308f256bc0c1406f8b2601bc09d848323c60f9c0f6807900e205c203cc13b092e113c20295bf00962a748f18047045e00a405780c71c8201dc258808f019e) (q (ReplayFast.packedGroup 6 0x58c01983a9047e029c0c087c501f21ffc103800500fa0a145e9403f80aa00fa01dc005004211240b780cf04a200740e68289000a007401081cd027a5bc2009c25d000a3764029880a801f13841428064800b004c010801d000a07340e5800f014a00ec10880d8807700840b8801d039a003c052821109c1008e0108031007a0352007c021001e043c01e801d039a112c10780ce801f0004010818501122fd4067800f003605c40b7801d0412073200dcf2d085e008c6c4400f819e008400e81cd0382003c8f18044801f008400e81cd17ea00040c28171001e06dc01d82350185003e0108171003a07342258084800b004c0008005001e006ca2e81050062010402387c680830004007801b28ba041400e939302b9006e000800f003a05740c4801b020a01cc007800103120074108815c80370074000800f02ba040c102400f8036003c00e81b1019e0104274806d045a08fc026818b004a0ee417780c8809b033c00e829703ea00941e885ad028606ea020c00f019e00740268151008204a2026c1310099006e06781550256003c00e804d02a204a42ee8209008a15040b7804f00ed003e136829f044e5174007803b003a0584081815b00a206c406782ef02860ef400d8151045a026c4e98ca680a300740958155019e054417783bd0035011e08187b100a10116022844b008d003e037800e808f0a241e2932f100604cc0fb87e300e1003e22580cf00ba0a241049473265e47740b28076800b007400981d700de00140d4801d2726075a002c01d03ae00040c180130052003c0cd816f008e02bca388005019d011e00e81d7002606c40f4922e801f478c0cf803d019e00040c18013034a00740eb83c5049202b4400800f02a61e6c0b181550179004e02380130042072c0008183019e00740eb844b005a0a24034966902a60d340b2823b00e101a600e80470026075c01081cb019e09a40ca808b0ce21f2a009c0cf003a01d414b8013004201a40e68289012a00840b880a5077205bc10a40958026008403a80a5004200740e68b91038a3d8c0634075802600845fa8001030a09ac01d81b700d200740e685dd0512112c7b1810f154a0714018932f2b82019403a4069803a008400981cd05122fd40008185016e09ac01d81b701663d8c08791e300d205c203ac1d902e1004e067801d000201d40ae92b30042025404181050312004c1dc809d24fa20143e5807380e6236c0bc91e30219027600e800102ba112c00185b8812b000400e811502b901d6137802d2cd201d4027801d15fa05442258289043d01d600e8075028e00b41378297019e59a49fe812b012a054409481f50772090c0dd8cdb19ea05bc5998076812b00b41378147019e59a49fe812b009b03040b2801d052e0d3408987e30f9202440c583b905020132048c44b049501d6067826f005a59a49fe812b026603040b2801d02c2112c09981f7051232ca034d1dd00cb1f2444387cb114e112c392856702de372c98b404d848608a2023c0470002008400e80cb017e03cc0d080d103ca0444026945d01fd0136079801d0042032c00080d103ca044401e80cf017e03c467d87c50ffe01340aa820c809b15c406780f10772050c271843119ce00941e88cc116ea182c05040478342000406880f5003a02fc01080cb02de011c07884e10f8a1f243ef87ef160a053c0aa84e9004a033c05a80e8808f03d400e80bf0002034407980210196517413680e70076316c07487cb114e07fa019c3ad28f60a6a017ca4b008d0006010800101ee05c4269803308964ffc010800101ee05c40b7803308965052002c7e502a500060178005000251740178033009a03ec0cd404d809a033a017c0cf005e013601982512e05001601985dd0512112c0a28479000a15fc0b54005806202a400287c4809700c410b40478b265c3a000c001008e17bc017815902de00cc22581f50bba012c0554001808e17bc01980cf033a0ee400e8001009a0a5c95980b927fa04ac1378187050a00bc0d6824308f206ec6bd83d1113628043a280691ae605b403283cb073e0e946ba8d85069e0da43958d8311aa1dec45d95911b0101961828109043a0cd404884b3031a35f2026c033033a00bc07a4001819e00cc00087d7100a0f12000c3b9029600cc177825508960f14401880515621f2c1c48cfb0002037427c8c70808f0134067804718320652026c0cf008e0654019844b11264974026824501f901360678899252249bc0ac88931092478c00e809c808f011c449925d00ea022a023c0331a0e0674017819a808b03ac3e24033819e0074019816902de1584022818b2b561fa492e8046808b007402281d7006605a401081cd28ba035a022c5db003a00cc09b8168806702ec00e803302a206d45e08021039a13dc0328437088a1124093816923c600bc27781610bde034c0c5826901b6040c06786fb04a2025413d80a301be1c7c2ba9727009a01140bb87650ed2077a06fcc571a0605d408f9725191e0cfc0714095810203b404983f7012a315c06f8d82812b2d5404a40ed976e2d8c06fca19022e042a069c01d00660544032844902d2111409391e309de00bc01081cd053e0a041238685052e02e40ad804d019e1bec1dc814b17b61da40dd406580ca034a06dc1a728ca058206bc0d702c1034e00e8021039a00bc0eb81690866) (ReplayFast.packedGroup 5 0x3c00f8011002616343ce40138002004c00c826b0436002403d81ab14de45040f085a7003a016cb17881b1a62355c20280590b6a0fb4699401d8002003c2a6801e802700742c98012803b00040078253003d004e00085db0022003c4f3801e802300040078141003d003e000800f00c2517400c80cf04c602bc17781430086016cad7815701820d340d295cd29bd003e000814700b6517400c80cf0df6069c09580af04d24e7c23c88451086155c3ea85db04a219fc2fd400d800200d2005c8a10465001602d8001819e0004002825d104d0006000801100160562000c0110002003c218800b00261cbc0668011001a002c01c80f480270044006844b001605ac09f93328023004401e93c900190046009801d0002003c218800d00220494397803302210076000800f003a0862009c001001e00745d981e5020d00460138004801f003c00680050042213c087400f804200040058171000a124c2268571004600342ec844b0bde3ddc41e8048801b007401081cd003a062c0008005003a164c1f088470f6a0034a088160801b20f492d8845100a001400e80af2b5e05440c980ce80030074000815d000200347b1810c801b0004005817923c604140188493089a00142ec844b001a15d4058400d800a033c0be802e8017001400e80010016057401d800d005200b4082804b01a100360058001000a00740ae85d90892597409a816f00760204015800d0126025c06782510002073c0bf801d02ba2e3408e8289176e045c1d68010801b0004005803b000a00740ae800f031205bc010800d01a200fc04c804b01050036000800b0076003c0c481a70019003e0028001038e072400e815d0892003c27080e100261f1426b84d9128603bc89585910b3500fe11f801d000248bc0ae402b8016000400e815d02de033c015820901a100ae000800b003a057401d80cf00260624397800d8a5e0412005c00d000a00ec224852b003a033c015800b03160ee412e86148017001400e85ef028e02bcad7800a8057033c0a1816f007600340148005089214ac2ec965d0066004c01f8147015e56bc015403f800a1764067801d02520554b34823f052e07d40488c6d0f8a226c4a187ff037608e41b185f8802700141dc80128067001403f80ce801b001401d8449003a003429781610bb205bcb2e81330862055462080e7003a08c40b0400d807614ac002801d0bde02e401f803b000a0074016800d02c203f4073816f0379003601d802d003a00c4006818b017e040c1098c5a801b00c401d802d000a1764a4d800d025209640a7400d806200ec016800d017210c4224852b003a055403594a9013e))) (q (ReplayFast.packedGroup 4 0x1f8492d87d30fd241f4b6383b906ea0d741b8800b04d2340c95e8cf6801303940f2400188e6000c0068103002605048398087002a1edc3de925b0fde002401480110002007c0609431003a30ac0e840018002005c274801b2882033c00e8021001d00a698a80128013050404387bb255e002494d8010804b00640128009002200a4009814100c500a6001800d004e007c54187d510860f7a012c019000600340818017004a009c00f8a830fba1f5400e87b303ca55e400a4027805a000cb34947104d202e2012c08d0025008e0019465001900862b38ddc800300040d5401f8002055a00ec00100cd00660008060802f0004537401580020162009c001003d00460008018801f000400b400b80020052001c00100060064007966f0029000e000800f002a002403d80cf0772000c02f801e80070004004800f052e005403d8283019e0ee4001805b0286002c0ab815509d200941e88ca0801700040a1800900f60a0c2ee824308660ee463e834d0232598cb7a80c11006023c17780670f9e1f8c37880610ae23d5c089826f08e650ec6be40038002033c00780150486002403d80fb00ce478c02c80030ffe002a001c001001e0054004807b0506177411b800300f1003e000801300c2003c00f80112aed004e0008013001e077400f40138002) (q (ReplayFast.packedGroup 3 0x1421780008007000c0118004800710c4000c023000600140068001000e1eac0094007800e050c06740078046001400081b100060034081800702aa033c04d822d05de0314085834303f1001e01180050002000c006801f000e1f843e99045019d001e00080cf160a00740608003001a040c00b90450faa210c0048015006e0f8400381b300ad000600c8003001a040c00b802508e600040168027019e007c0a180c1001e3d5c00486f1002a00dcabc87af0fa220ac41f879920fa068c175800b069a0e1c11f801a80170bac01683b9001609a400dd3e103cd003e00f80c1019e050c001800d020600740bd8b0502ce) (ReplayFast.packedGroup 0 0x1801300024c5400840018046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38809 : (runProg 6 (evenMask 217) (s38809,get4 s38809 0) p38809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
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
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38809 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z6853,(R u1 Z9 1)⟩,⟨Z989,Z4302,(R Z7775 u104 104),Z989⟩,⟨Z1815,(R Z4856 u8 8),Z1815,Z1815⟩,⟨Z2784,(R Z5604 u56 56),Z2784,Z2784⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3749,Z7003,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1151 21),Z4488,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5076,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2944 121),Z5956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z4016 u8 8),(R Z7158 u71 71),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u27 Z1377 27),Z4622,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,Z5216,Z2348,Z2348⟩,⟨Z3181,(R Z6162 u71 71),Z3181,Z3181⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4164,Z7538,(R (R Z775 u71 71) u80 80)⟩,⟨Z1519,(R Z4763 u8 8),Z1519,Z1519⟩,⟨(R u57 Z2503 57),Z5428,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3306,(R Z6628 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z6882,(R u65 Z31 65)⟩,⟨Z1036,Z4352,(R Z7810 u104 104),Z1036⟩,⟨(R u101 Z1897 101),(R Z4886 u8 8),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2805,(R Z5728 u56 56),Z2805,Z2805⟩⟩,⟨⟨Z298,Z3820,Z7030,Z298⟩,⟨Z1202,Z4526,Z1202,Z1202⟩,⟨(R u108 Z2251 108),Z5104,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2977 121),(R Z6030 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,Z4054,Z7317,Z665⟩,⟨Z1394,Z4664,Z1394,Z1394⟩,⟨Z2377,(R Z5309 u56 56),Z2377,Z2377⟩,⟨Z3211,(R Z6370 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4202,(R Z7637 u94 94),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1584 91),(R Z4785 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z5457,Z2585,Z2585⟩,⟨Z3325,Z6730,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z6923,(R u1 Z104 1)⟩,⟨(R u21 Z1096 21),Z4416,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1969 37),Z4909,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2843,(R Z5774 u36 36),Z2843,Z2843⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3866,(R (R Z7087 u71 71) u104 104),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1238,(R Z4558 u36 36),Z1238,Z1238⟩,⟨(R u108 Z2267 108),(R Z5144 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u52 Z3070 52),Z6077,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4092,(R Z7352 u94 94),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u91 Z1427 91),Z4700,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2408,Z5334,Z2408,Z2408⟩,⟨Z3262,Z6490,Z3262,Z3262⟩⟩,⟨⟨(R Z907 u2 2),Z4234,Z7673,(R Z907 u2 2)⟩,⟨(R u16 Z1625 16),(R Z4807 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2641 u116 116),Z5489,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3380,(R Z6771 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z175,Z3691,(R Z6971 u94 94),Z175⟩,⟨Z1112,Z4452,Z1112,Z1112⟩,⟨(R u57 Z2070 57),Z5000,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z5843 u56 56),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z512,(R Z3978 u8 8),(R (R Z7122 u71 71) u94 94),Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4590,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2299,(R Z5179 u56 56),Z2299,Z2299⟩,⟨(R u121 Z3137 121),(R Z6122 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z4126,Z7506,(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨Z1503,(R Z4733 u8 8),Z1503,Z1503⟩,⟨(R u16 Z2439 16),(R Z5381 u36 36),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3290 u56 56),Z6584,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z931,Z4268,(R (R Z7709 u94 94) u104 104),Z931⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z4827 u8 8),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5535,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3445,Z6820,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R Z6858 u104 104),(R u65 Z19 65)⟩,⟨Z1003,Z4310,Z7786,Z1003⟩,⟨(R u37 Z1879 37),(R (R Z4862 u8 8) u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2793,(R Z5616 u36 36),Z2793,Z2793⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3756,Z7008,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z4502,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2194 u44 44),Z5083,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2949 57),Z5982,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4026 u8 8),(R Z7164 u71 71),(R u108 Z611 108)⟩,⟨(R u91 Z1381 91),Z4630,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z5235,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,(R Z6250 u94 94),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z781 16),(R Z4174 u56 56),(R Z7544 u104 104),(R u16 Z781 16)⟩,⟨Z1526,(R Z4767 u8 8),Z1526,Z1526⟩,⟨(R u121 Z2529 121),Z5432,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3310,Z6682,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R Z6889 u71 71),(R u65 Z62 65)⟩,⟨(R Z1040 u116 116),Z4360,(R Z7817 u104 104),(R Z1040 u116 116)⟩,⟨(R u101 Z1902 101),(R (R Z4890 u8 8) u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2827 u56 56),Z5737,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3825,(R Z7054 u71 71),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),Z4534,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2255 108),(R Z5117 u36 36),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2981 121),Z6040,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z670,Z4062,(R Z7335 u104 104),Z670⟩,⟨(R u27 Z1399 27),Z4672,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2381,Z5315,Z2381,Z2381⟩,⟨Z3233,Z6384,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z859 65),Z4210,(R Z7642 u94 94),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z5462,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3339,(R (R Z6737 u71 71) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z6929,(R u65 Z129 65)⟩,⟨(R u21 Z1100 21),Z4428,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1973 37),Z4941,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,(R Z5778 u36 36),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R Z7093 u71 71),(R u65 Z450 65)⟩,⟨Z1243,(R Z4566 u36 36),Z1243,Z1243⟩,⟨(R u108 Z2271 108),(R Z5151 u36 36),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3097 108),Z6082,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z686 16),Z4100,Z7369,(R u16 Z686 16)⟩,⟨Z1446,(R Z4710 u56 56),Z1446,Z1446⟩,⟨Z2418,(R Z5348 u56 56),Z2418,Z2418⟩,⟨Z3267,(R (R Z6502 u94 94) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z911,Z4244,Z7679,Z911⟩,⟨Z1650,(R Z4812 u8 8),Z1650,Z1650⟩,⟨Z2646,Z5494,Z2646,Z2646⟩,⟨Z3386,Z6777,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z180,Z3716,Z6977,Z180⟩,⟨Z1133,Z4460,Z1133,Z1133⟩,⟨(R u121 Z2096 121),(R Z5053 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),Z5850,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3986 u8 8),(R (R Z7127 u71 71) u94 94),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4598,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),Z5185,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),(R Z6136 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4136,Z7511,(R u16 Z729 16)⟩,⟨Z1507,(R Z4740 u8 8),Z1507,Z1507⟩,⟨Z2449,Z5402,Z2449,Z2449⟩,⟨Z3294,Z6600,Z3294,Z3294⟩⟩,⟨⟨Z935,(R Z4276 u36 36),(R Z7720 u94 94),Z935⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z4836 u8 8),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u101 Z2738 101),(R Z5546 u36 36),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,Z6826,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z6869,(R u65 Z23 65)⟩,⟨(R u52 Z1009 52),Z4324,Z7794,(R u52 Z1009 52)⟩,⟨(R u101 Z1889 101),(R (R Z4866 u8 8) u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,(R Z5665 u36 36),Z2797,Z2797⟩⟩,⟨⟨Z287,Z3799,(R Z7014 u104 104),Z287⟩,⟨Z1183,Z4510,Z1183,Z1183⟩,⟨(R u108 Z2200 108),Z5089,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2953 57),(R Z5998 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z624,(R (R Z4036 u8 8) u56 56),(R Z7171 u71 71),Z624⟩,⟨(R u91 Z1385 91),Z4648,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,Z5261,Z2365,Z2365⟩,⟨Z3198,Z6270,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z789 16),Z4182,Z7555,(R u16 Z789 16)⟩,⟨(R u27 Z1560 27),(R Z4772 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 Z2547 34),(R Z5439 u56 56),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3314,Z6719,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z6895 u71 71),(R u1 Z89 1)⟩,⟨(R u21 Z1051 21),Z4380,Z7840,(R u21 Z1051 21)⟩,⟨(R u101 Z1940 101),(R (R Z4894 u8 8) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2833,(R Z5760 u36 36),Z2833,Z2833⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z3840,(R (R Z7060 u71 71) u104 104),(R (R Z400 u71 71) u80 80)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4542,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),(R Z5128 u36 36),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6057 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4076,Z7341,(R u16 Z674 16)⟩,⟨(R u27 Z1403 27),(R Z4680 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z5321,Z2392,Z2392⟩,⟨Z3245,(R Z6464 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z883,Z4218,Z7657,Z883⟩,⟨(R u91 Z1598 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2595 52),(R (R Z5469 u36 36) u56 56),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3353,(R Z6743 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3651,(R Z6948 u94 94),(R (R Z162 u2 2) u8 8)⟩,⟨(R u21 Z1104 21),Z4436,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1998 101),Z4952,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2857,(R (R Z5783 u36 36) u56 56),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z471 10),Z3881,(R (R Z7110 u71 71) u104 104),(R u10 Z471 10)⟩,⟨Z1247,(R (R Z4574 u36 36) u56 56),Z1247,Z1247⟩,⟨Z2276,(R Z5155 u36 36),Z2276,Z2276⟩,⟨(R u57 Z3111 57),Z6091,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4110,(R Z7375 u104 104),(R u10 Z690 10)⟩,⟨Z1470,(R Z4718 u56 56),Z1470,Z1470⟩,⟨Z2430,Z5366,Z2430,Z2430⟩,⟨Z3274,(R Z6514 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z920,Z4252,Z7687,Z920⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z4816 u8 8) u36 36),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u52 Z2662 52),(R Z5505 u56 56),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3413,Z6797,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z186,Z3724,(R Z6983 u94 94),Z186⟩,⟨(R (R Z1142 u85 85) u94 94),Z4468,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2112,Z5061,Z2112,Z2112⟩,⟨(R u121 Z2934 121),(R Z5857 u56 56),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3996 u8 8),(R Z7142 u71 71),(R u91 Z546 91)⟩,⟨Z1329,(R Z4606 u56 56),Z1329,Z1329⟩,⟨(R u101 Z2320 101),Z5196,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z6148 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z734 16),Z4144,(R Z7517 u94 94),(R u16 Z734 16)⟩,⟨Z1511,(R Z4755 u8 8),Z1511,Z1511⟩,⟨(R u108 Z2462 108),(R Z5414 u56 56),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3298,(R Z6608 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z967 91),Z4284,(R Z7725 u94 94),(R u91 Z967 91)⟩,⟨Z1796,(R Z4843 u8 8),Z1796,Z1796⟩,⟨Z2760,(R Z5550 u36 36),Z2760,Z2760⟩,⟨Z3475,(R (R Z6831 u94 94) u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,Z6875,(R u65 Z27 65)⟩,⟨Z1026,Z4342,(R Z7805 u104 104),Z1026⟩,⟨(R u101 Z1893 101),(R Z4876 u8 8),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2801,(R Z5710 u36 36),Z2801,Z2801⟩⟩,⟨⟨Z294,Z3814,Z7025,Z294⟩,⟨(R (R Z1198 u71 71) u85 85),Z4518,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2207,Z5095,Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z6025,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4044 u8 8),Z7311,(R Z643 u5 5)⟩,⟨(R u91 Z1390 91),Z4656,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R Z5274 u36 36),Z2371,Z2371⟩,⟨(R Z3207 u94 94),Z6290,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4190,Z7560,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1570 27),(R Z4777 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z5447,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R Z6900 u71 71),(R u1 Z99 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4400,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R Z4901 u8 8),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R (R Z5770 u36 36) u56 56),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z3859,(R Z7067 u71 71),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨Z1234,Z4550,Z1234,Z1234⟩,⟨(R u108 Z2263 108),(R Z5138 u36 36),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6066,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4084 u36 36),(R Z7347 u94 94),(R u10 Z678 10)⟩,⟨(R u91 Z1423 91),Z4688,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z5328,Z2403,Z2403⟩,⟨Z3257,Z6481,Z3257,Z3257⟩⟩,⟨⟨Z898,Z4226,(R Z7662 u104 104),Z898⟩,⟨(R u16 Z1620 16),(R Z4800 u8 8),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2604 52),Z5479,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3373,Z6765,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3668,Z6954,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1108,Z4444,Z1108,Z1108⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z4979,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2894,(R Z5788 u36 36),Z2894,Z2894⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3888,(R Z7116 u71 71),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1251,(R Z4582 u36 36),Z1251,Z1251⟩,⟨(R u37 Z2290 37),Z5172,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R Z6105 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4118,Z7389,(R (R Z719 u74 74) u80 80)⟩,⟨(R (R Z1498 u85 85) u94 94),Z4726,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2434,(R Z5377 u36 36),Z2434,Z2434⟩,⟨Z3283,(R Z6570 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z925,Z4260,(R Z7703 u94 94),Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4823 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2703 37),Z5510,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3420,Z6803,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z190,Z3742,(R Z6989 u94 94),Z190⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4476 u36 36),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u34 (R u10 Z2135 10) 34),Z5067,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2940 121),(R Z5870 u56 56),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4006 u8 8),(R (R Z7147 u71 71) u104 104),(R u91 Z557 91)⟩,⟨(R Z1357 u74 74),Z4614,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2335,Z5211,Z2335,Z2335⟩,⟨Z3174,(R Z6152 u71 71),Z3174,Z3174⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4152 u36 36),Z7533,(R (R Z771 u71 71) u80 80)⟩,⟨Z1515,(R Z4759 u8 8),Z1515,Z1515⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5421 u36 36),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3302,(R Z6620 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z979 91),Z4292,(R Z7770 u104 104),(R u91 Z979 91)⟩,⟨Z1808,(R Z4852 u8 8),Z1808,Z1808⟩,⟨(R (R Z2777 u38 38) u56 56),Z5591,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3495,(R Z6837 u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3522,Z6854,(R u1 Z10 1)⟩,⟨(R u52 Z999 52),Z4304,Z7782,(R u52 Z999 52)⟩,⟨Z1817,(R Z4857 u8 8),Z1817,Z1817⟩,⟨Z2790,Z5606,Z2790,Z2790⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3750,Z7004,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1152 21),Z4490,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,(R Z5078 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R Z5958 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R Z4020 u8 8),(R Z7160 u71 71),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1378 91),Z4624,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z5220,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3182,(R Z6166 u71 71),Z3182,Z3182⟩⟩,⟨⟨(R Z776 u71 71),Z4166,(R Z7540 u104 104),(R Z776 u71 71)⟩,⟨Z1520,(R (R Z4764 u8 8) u56 56),Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z5429,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3307,Z6654,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z6883,(R u65 Z32 65)⟩,⟨(R Z1037 u116 116),(R Z4354 u56 56),(R Z7811 u104 104),(R Z1037 u116 116)⟩,⟨(R u101 Z1898 101),(R Z4887 u8 8),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z5734 u56 56),Z2806,Z2806⟩⟩,⟨⟨Z320,Z3821,Z7034,Z320⟩,⟨Z1203,Z4528,Z1203,Z1203⟩,⟨(R u108 Z2252 108),(R Z5105 u36 36),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2978 121),(R Z6031 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z666,Z4056,Z7318,Z666⟩,⟨(R u27 Z1395 27),Z4666,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,Z5312,Z2378,Z2378⟩,⟨Z3213,(R Z6372 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z830,Z4204,(R Z7638 u94 94),Z830⟩,⟨(R u91 Z1585 91),(R Z4786 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2588 u98 98) u116 116),Z5459,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3326,(R Z6732 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z6924 u104 104),(R u65 Z116 65)⟩,⟨(R u21 Z1097 21),Z4418,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1970 37),Z4910,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2845,(R (R Z5775 u36 36) u56 56),Z2845,Z2845⟩⟩,⟨⟨(R u1 Z417 1),Z3868,(R Z7089 u71 71),(R u1 Z417 1)⟩,⟨Z1240,(R Z4560 u36 36),Z1240,Z1240⟩,⟨(R u108 Z2268 108),Z5146,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3075 u44 44),Z6078,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4094,(R Z7362 u104 104),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1428 91),Z4702,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,Z5335,Z2411,Z2411⟩,⟨Z3263,Z6491,Z3263,Z3263⟩⟩,⟨⟨(R Z908 u2 2),(R Z4238 u56 56),Z7675,(R Z908 u2 2)⟩,⟨(R u16 Z1626 16),(R (R Z4809 u8 8) u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2642 u116 116),(R Z5490 u56 56),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3382,Z6773,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z176,Z3692,Z6973,Z176⟩,⟨Z1113,(R Z4454 u56 56),Z1113,Z1113⟩,⟨(R u57 Z2074 57),Z5005,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z5847 u56 56),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3980 u8 8),(R (R Z7123 u71 71) u94 94),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4592,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),Z5180,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R Z6124 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z724,Z4128,Z7507,Z724⟩,⟨Z1504,(R Z4736 u8 8),Z1504,Z1504⟩,⟨Z2443,(R Z5386 u56 56),Z2443,Z2443⟩,⟨Z3291,Z6590,Z3291,Z3291⟩⟩,⟨⟨Z932,Z4270,(R (R Z7710 u94 94) u104 104),Z932⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R (R Z4828 u8 8) u36 36),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36)⟩,⟨(R u101 Z2729 101),(R Z5538 u56 56),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3446,(R Z6821 u104 104),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z6860 u104 104),(R u65 Z20 65)⟩,⟨(R u52 Z1005 52),Z4312,Z7788,(R u52 Z1005 52)⟩,⟨(R u37 Z1880 37),(R (R Z4863 u8 8) u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2794,Z5656,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3757,(R Z7010 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1168,Z4504,Z1168,Z1168⟩,⟨(R Z2195 u44 44),(R Z5084 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2950 57),(R Z5985 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4028 u8 8),(R Z7165 u71 71),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1382 91),(R Z4634 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R Z5248 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,Z6258,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z783 16),(R Z4176 u56 56),(R Z7545 u104 104),(R u16 Z783 16)⟩,⟨Z1553,(R Z4768 u8 8),Z1553,Z1553⟩,⟨Z2537,(R Z5433 u36 36),Z2537,Z2537⟩,⟨Z3311,(R Z6713 u71 71),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R (R Z6890 u71 71) u94 94),(R u65 Z64 65)⟩,⟨(R Z1041 u116 116),Z4364,Z7834,(R Z1041 u116 116)⟩,⟨(R u101 Z1903 101),(R Z4891 u8 8),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),(R Z5747 u56 56),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3833,(R Z7056 u71 71),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4536,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z5120,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2982 121),Z6045,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,Z4066,Z7337,Z671⟩,⟨(R u27 Z1400 27),Z4674,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z5316,Z2382,Z2382⟩,⟨Z3234,(R Z6450 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z866 65),Z4212,(R Z7652 u104 104),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),(R Z4792 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z5463,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3341,(R Z6739 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z6930,(R u65 Z130 65)⟩,⟨(R u21 Z1101 21),(R Z4430 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1974 37),Z4947,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,(R (R Z5779 u36 36) u56 56),Z2854,Z2854⟩⟩,⟨⟨(R Z455 u74 74),Z3876,(R Z7094 u71 71),(R Z455 u74 74)⟩,⟨Z1244,(R Z4568 u36 36),Z1244,Z1244⟩,⟨(R u108 Z2272 108),(R Z5152 u36 36),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3100 u116 116),Z6084,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z687 16),Z4102,(R Z7371 u104 104),(R u16 Z687 16)⟩,⟨Z1447,(R Z4712 u56 56),Z1447,Z1447⟩,⟨Z2426,(R Z5353 u36 36),Z2426,Z2426⟩,⟨Z3268,(R (R Z6503 u94 94) u104 104),Z3268,Z3268⟩⟩,⟨⟨Z913,Z4246,Z7680,Z913⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z4813 u8 8),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u52 Z2649 52),Z5496,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3388,Z6778,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3718,Z6979,Z181⟩,⟨Z1134,Z4462,Z1134,Z1134⟩,⟨(R u121 Z2100 121),Z5058,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z5851,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z534,(R Z3988 u8 8),(R (R Z7137 u71 71) u104 104),Z534⟩,⟨Z1307,Z4600,Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R Z5187 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),(R (R Z6138 u71 71) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4138,(R Z7513 u94 94),(R u16 Z731 16)⟩,⟨Z1508,(R Z4751 u8 8),Z1508,Z1508⟩,⟨(R u16 Z2450 16),(R Z5404 u56 56),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3295,(R Z6605 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u27 Z941 27),Z4278,(R Z7721 u94 94),(R u27 Z941 27)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z4838 u8 8),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u101 Z2740 101),(R (R Z5547 u36 36) u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,Z6827,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,Z6871,(R u65 Z24 65)⟩,⟨Z1016,Z4326,Z7795,Z1016⟩,⟨(R u101 Z1890 101),(R (R Z4867 u8 8) u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2798,(R Z5666 u36 36),Z2798,Z2798⟩⟩,⟨⟨Z288,Z3810,(R Z7015 u104 104),Z288⟩,⟨(R (R Z1195 u71 71) u85 85),Z4512,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2201 108),Z5090,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2954 57),(R Z6000 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4038 u8 8),(R Z7172 u71 71),(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),Z4650,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,(R Z5264 u56 56),Z2367,Z2367⟩,⟨Z3201,Z6274,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z790 16),Z4184,Z7556,(R u16 Z790 16)⟩,⟨(R u27 Z1564 27),(R Z4773 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 (R u34 Z2553 34) 52),Z5441,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3315,(R Z6720 u94 94),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z6896 u71 71),(R u1 Z90 1)⟩,⟨(R u21 Z1057 21),(R Z4384 u36 36),Z7841,(R u21 Z1057 21)⟩,⟨(R u101 Z1941 101),(R (R Z4898 u8 8) u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2834,(R Z5767 u36 36),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z3841,(R Z7063 u71 71),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1230,Z4544,Z1230,Z1230⟩,⟨(R u108 Z2260 108),Z5131,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6058 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4078,Z7342,(R u16 Z675 16)⟩,⟨(R u27 Z1404 27),Z4682,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,Z5322,Z2394,Z2394⟩,⟨Z3246,Z6470,Z3246,Z3246⟩⟩,⟨⟨Z887,Z4220,Z7658,Z887⟩,⟨Z1603,(R Z4796 u8 8),Z1603,Z1603⟩,⟨(R u52 Z2597 52),(R Z5470 u36 36),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3355,(R Z6745 u71 71),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3661,Z6950,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1105 21),Z4438,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z4953,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2858,(R (R Z5785 u36 36) u56 56),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z472 10),Z3882,(R Z7112 u71 71),(R u10 Z472 10)⟩,⟨Z1248,(R (R Z4576 u36 36) u56 56),Z1248,Z1248⟩,⟨(R u37 Z2278 37),(R Z5156 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),Z6094,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z691,Z4112,(R Z7376 u104 104),Z691⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4720 u56 56),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2431,Z5370,Z2431,Z2431⟩,⟨Z3276,(R Z6522 u94 94),Z3276,Z3276⟩⟩,⟨⟨Z921,Z4254,(R (R Z7697 u94 94) u104 104),Z921⟩,⟨(R Z1657 u80 80),(R Z4818 u8 8),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z5506,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3415,(R Z6798 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z187,Z3735,(R (R Z6984 u94 94) u104 104),Z187⟩,⟨(R (R Z1143 u85 85) u94 94),Z4470,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2117,(R Z5063 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2935 121),(R Z5863 u56 56),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4000 u8 8),(R Z7143 u71 71),(R u91 Z548 91)⟩,⟨Z1348,(R Z4608 u56 56),Z1348,Z1348⟩,⟨(R u101 Z2322 101),(R Z5198 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3161,(R Z6149 u71 71),Z3161,Z3161⟩⟩,⟨⟨Z739,Z4146,(R Z7520 u94 94),Z739⟩,⟨Z1512,(R Z4756 u8 8),Z1512,Z1512⟩,⟨Z2464,Z5418,Z2464,Z2464⟩,⟨Z3299,(R Z6610 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z971 91),Z4286,(R Z7726 u94 94),(R u91 Z971 91)⟩,⟨Z1799,(R (R Z4845 u8 8) u56 56),Z1799,Z1799⟩,⟨Z2771,(R Z5573 u56 56),Z2771,Z2771⟩,⟨Z3488,(R Z6833 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z6876,(R u65 Z28 65)⟩,⟨Z1027,Z4346,(R Z7806 u104 104),Z1027⟩,⟨(R u101 Z1894 101),(R Z4882 u8 8),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2802,(R (R Z5713 u36 36) u56 56),Z2802,Z2802⟩⟩,⟨⟨Z295,Z3816,Z7026,Z295⟩,⟨(R Z1199 u71 71),Z4520,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2214,Z5097,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z6026,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4046 u8 8),(R Z7312 u104 104),(R Z644 u5 5)⟩,⟨(R u91 Z1391 91),(R Z4658 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,(R Z5276 u36 36),Z2374,Z2374⟩,⟨(R Z3208 u94 94),Z6356,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4192,Z7565,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1571 27),(R Z4778 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u34 Z2558 34),(R Z5450 u56 56),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3321,Z6726,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,Z6918,(R u1 Z100 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4402,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),(R Z4902 u8 8),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2840,(R Z5771 u36 36),Z2840,Z2840⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3860,(R Z7083 u71 71),(R (R Z405 u80 80) u104 104)⟩,⟨Z1235,Z4552,Z1235,Z1235⟩,⟨(R u108 Z2264 108),Z5141,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6068,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,Z4086,(R Z7348 u94 94),Z679⟩,⟨(R u91 Z1424 91),Z4690,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,(R Z5330 u36 36),Z2404,Z2404⟩,⟨Z3258,Z6482,Z3258,Z3258⟩⟩,⟨⟨Z901,Z4228,(R Z7664 u104 104),Z901⟩,⟨Z1621,(R Z4801 u8 8),Z1621,Z1621⟩,⟨Z2620,Z5481,Z2620,Z2620⟩,⟨Z3375,Z6767,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z172,Z3670,Z6956,Z172⟩,⟨Z1109,Z4446,Z1109,Z1109⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z4981 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2900,Z5796,Z2900,Z2900⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3891,(R Z7117 u71 71),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1253,(R Z4584 u36 36),Z1253,Z1253⟩,⟨(R u37 Z2291 37),Z5175,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3124 57),(R Z6106 u71 71),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),Z4120,Z7390,(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨(R Z1499 u85 85),Z4728,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,(R (R Z5378 u36 36) u56 56),Z2435,Z2435⟩,⟨(R Z3285 u56 56),(R Z6572 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z927,Z4262,(R Z7704 u94 94),Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4824 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5511 u36 36),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3425,Z6804,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z191,Z3743,(R Z6990 u94 94),Z191⟩,⟨Z1148,Z4482,Z1148,Z1148⟩,⟨(R u34 (R u10 Z2137 10) 34),Z5072,(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2941 121),(R Z5871 u56 56),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4008 u8 8),(R (R Z7149 u71 71) u104 104),(R u91 Z558 91)⟩,⟨(R (R Z1358 u74 74) u94 94),Z4616,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2341,(R Z5212 u36 36),Z2341,Z2341⟩,⟨Z3178,(R Z6157 u71 71),Z3178,Z3178⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4154,Z7534,(R (R Z772 u71 71) u80 80)⟩,⟨Z1516,(R Z4760 u8 8),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z5422,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R Z6622 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z980 91),Z4294,(R Z7771 u104 104),(R u91 Z980 91)⟩,⟨Z1812,(R Z4853 u8 8),Z1812,Z1812⟩,⟨(R Z2778 u38 38),(R Z5594 u56 56),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3496,(R Z6838 u94 94),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z6855,(R u1 Z15 1)⟩,⟨Z1001,Z4306,Z7784,Z1001⟩,⟨(R u108 Z1853 108),(R Z4858 u8 8),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2791,Z5607,Z2791,Z2791⟩⟩,⟨⟨Z247,Z3752,Z7006,Z247⟩,⟨Z1158,Z4494,Z1158,Z1158⟩,⟨Z2188,Z5081,Z2188,Z2188⟩,⟨Z2946,Z5966,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R Z4022 u8 8),(R Z7161 u71 71),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1379 91),Z4626,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z5221,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3184,Z6238,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z778 16),Z4168,(R Z7541 u104 104),(R u16 Z778 16)⟩,⟨Z1521,(R Z4765 u8 8),Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z5430,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3308,Z6662,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z6885 u71 71),(R u65 Z33 65)⟩,⟨(R Z1038 u116 116),(R Z4356 u56 56),(R Z7815 u104 104),(R Z1038 u116 116)⟩,⟨(R u101 Z1899 101),(R Z4888 u8 8),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z5735,Z2821,Z2821⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3823,Z7035,(R (R Z321 u5 5) u8 8)⟩,⟨Z1206,Z4530,Z1206,Z1206⟩,⟨(R u108 Z2253 108),Z5115,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2979 121),(R Z6032 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z668,Z4058,(R Z7332 u94 94),Z668⟩,⟨(R u27 Z1397 27),Z4668,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2379,Z5313,Z2379,Z2379⟩,⟨Z3219,Z6378,Z3219,Z3219⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4206,(R Z7640 u94 94),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),(R Z4787 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2589 u116 116),(R Z5460 u56 56),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3331,(R Z6734 u71 71),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z6926,(R u65 Z117 65)⟩,⟨(R u21 Z1098 21),Z4424,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1971 37),(R Z4911 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2849,(R Z5776 u36 36),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z443 65),Z3873,(R Z7090 u71 71),(R u65 Z443 65)⟩,⟨Z1241,(R Z4562 u36 36),Z1241,Z1241⟩,⟨(R u108 Z2269 108),Z5147,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3090 108),Z6079,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4096,Z7367,(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1429 91),Z4704,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z5337,Z2414,Z2414⟩,⟨Z3264,(R Z6498 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z909 u2 2),(R Z4240 u56 56),Z7676,(R Z909 u2 2)⟩,⟨Z1628,(R Z4810 u8 8),Z1628,Z1628⟩,⟨(R Z2644 u116 116),Z5492,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3384,Z6774,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z177,Z3694,(R Z6974 u104 104),Z177⟩,⟨Z1114,(R Z4456 u56 56),Z1114,Z1114⟩,⟨(R u57 Z2076 57),Z5011,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2915 57),(R Z5848 u56 56),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3982 u8 8),(R (R Z7125 u71 71) u94 94),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4594,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R Z5183 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R (R Z6126 u71 71) u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4130,Z7509,(R u16 Z726 16)⟩,⟨Z1505,(R Z4737 u8 8),Z1505,Z1505⟩,⟨(R u16 Z2444 16),(R Z5399 u56 56),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3292,Z6594,Z3292,Z3292⟩⟩,⟨⟨Z933,Z4272,(R (R Z7711 u94 94) u104 104),Z933⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z4831 u8 8),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u101 Z2732 101),(R Z5544 u36 36),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3447,Z6823,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z6861 u104 104),(R u65 Z21 65)⟩,⟨(R u52 Z1007 52),Z4316,Z7789,(R u52 Z1007 52)⟩,⟨(R u37 Z1885 37),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2795,(R Z5659 u56 56),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3763,(R Z7011 u104 104),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1173,Z4506,Z1173,Z1173⟩,⟨(R u108 Z2197 108),Z5085,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2951 57),(R Z5986 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R Z4032 u8 8),(R Z7166 u71 71),Z618⟩,⟨(R u91 Z1383 91),Z4642,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2358,Z5257,Z2358,Z2358⟩,⟨Z3195,Z6260,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z784 16),Z4178,Z7552,(R u16 Z784 16)⟩,⟨(R u27 Z1554 27),(R Z4769 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z5436,Z2541,Z2541⟩,⟨Z3312,Z6715,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R Z6892 u71 71),(R u65 Z67 65)⟩,⟨(R u21 Z1044 21),Z4366,Z7835,(R u21 Z1044 21)⟩,⟨(R u101 Z1904 101),(R Z4892 u8 8),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2830 u56 56),(R Z5748 u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z326 u5 5),Z3835,(R (R Z7057 u71 71) u94 94),(R Z326 u5 5)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4538 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2257 108),(R Z5123 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2998,Z6047,Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4070,Z7338,(R u16 (R u10 Z672 10) 16)⟩,⟨(R u27 Z1401 27),Z4676,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R Z5317 u36 36),Z2388,Z2388⟩,⟨Z3239,Z6458,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z872 65),(R Z4214 u36 36),Z7654,(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),(R Z4793 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5466 u36 36),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3351,(R (R Z6740 u71 71) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3645,Z6931,(R Z139 u71 71)⟩,⟨(R u21 Z1102 21),(R Z4432 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1995 101),Z4949,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R Z5780 u36 36),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z462 10),Z3879,(R (R Z7107 u71 71) u94 94),(R u10 Z462 10)⟩,⟨Z1245,(R Z4570 u36 36),Z1245,Z1245⟩,⟨(R u108 Z2274 108),(R (R Z5153 u36 36) u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,Z6089,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z688 10),(R Z4106 u56 56),(R Z7372 u104 104),(R u10 Z688 10)⟩,⟨(R u21 Z1455 21),(R Z4714 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,Z5357,Z2427,Z2427⟩,⟨Z3270,(R (R Z6504 u94 94) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z914,Z4248,Z7681,Z914⟩,⟨(R Z1654 u94 94),(R Z4814 u8 8),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u52 Z2651 52),Z5500,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3390,Z6794,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z184,Z3719,Z6980,Z184⟩,⟨Z1137,Z4464,Z1137,Z1137⟩,⟨(R u121 Z2102 121),Z5059,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),Z5852,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3990 u8 8),(R Z7139 u71 71),(R u91 Z541 91)⟩,⟨(R u10 Z1319 10),Z4602,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2316 101),(R Z5189 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R (R Z6140 u71 71) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4140,(R (R Z7514 u94 94) u104 104),(R u16 Z732 16)⟩,⟨Z1509,(R Z4752 u8 8),Z1509,Z1509⟩,⟨(R u16 Z2451 16),(R Z5408 u56 56),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3296,(R Z6606 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u27 Z945 27),Z4280,(R Z7722 u94 94),(R u27 Z945 27)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z4839 u8 8) u36 36),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2748 u85 85),(R Z5548 u36 36),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3471,Z6828,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z6872,(R u65 Z25 65)⟩,⟨Z1018,Z4328,Z7796,Z1018⟩,⟨(R u101 Z1891 101),(R Z4869 u8 8),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2799,(R Z5669 u36 36),Z2799,Z2799⟩⟩,⟨⟨Z289,Z3811,Z7022,Z289⟩,⟨(R Z1196 u85 85),(R Z4514 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2203 108),Z5091,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2955 57),Z6006,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4040 u8 8),Z7308,(R Z640 u5 5)⟩,⟨(R u91 Z1388 91),Z4652,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R Z5271 u36 36),Z2368,Z2368⟩,⟨Z3205,Z6282,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z793 16),Z4186,Z7558,(R u16 Z793 16)⟩,⟨(R u27 Z1565 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2554 52),Z5443,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3316,Z6722,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R Z6898 u71 71),(R u1 Z91 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4394,Z7847,(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z4899 u8 8) u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2837,(R Z5768 u36 36),Z2837,Z2837⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3854,(R Z7065 u71 71),(R (R Z402 u71 71) u104 104)⟩,⟨Z1232,Z4546,Z1232,Z1232⟩,⟨(R u108 Z2261 108),Z5133,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6059 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4080,(R Z7344 u94 94),(R u10 Z676 10)⟩,⟨(R u91 Z1421 91),Z4684,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,(R Z5323 u56 56),Z2398,Z2398⟩,⟨Z3247,Z6473,Z3247,Z3247⟩⟩,⟨⟨Z894,Z4222,Z7659,Z894⟩,⟨Z1606,(R Z4797 u8 8),Z1606,Z1606⟩,⟨(R u52 Z2600 52),(R Z5472 u36 36),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3359,(R Z6746 u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3663,(R Z6951 u104 104),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1106,Z4440,Z1106,Z1106⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z4954,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2887,(R Z5786 u36 36),Z2887,Z2887⟩⟩,⟨⟨(R u10 Z475 10),Z3883,(R Z7113 u71 71),(R u10 Z475 10)⟩,⟨Z1249,(R Z4578 u36 36),Z1249,Z1249⟩,⟨(R u37 Z2285 37),Z5165,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3116 57),Z6096,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z706,Z4114,Z7383,Z706⟩,⟨(R (R Z1495 u85 85) u94 94),Z4722,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2432,Z5372,Z2432,Z2432⟩,⟨Z3277,(R Z6530 u94 94),Z3277,Z3277⟩⟩,⟨⟨Z922,Z4256,(R Z7699 u94 94),Z922⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z4819 u8 8),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z5507,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3417,Z6800,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z188,Z3737,(R Z6986 u94 94),Z188⟩,⟨(R Z1144 u85 85),Z4472,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u34 Z2122 34),Z5065,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2938 121),(R Z5865 u56 56),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4002 u8 8),(R Z7144 u71 71),(R u91 Z550 91)⟩,⟨(R (R Z1354 u74 74) u94 94),Z4610,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2325,Z5208,Z2325,Z2325⟩,⟨Z3172,(R Z6150 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z763,Z4148,(R Z7521 u94 94),Z763⟩,⟨Z1513,(R Z4757 u8 8),Z1513,Z1513⟩,⟨(R u108 Z2467 108),Z5419,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3300,(R Z6612 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z973 91),Z4288,(R Z7731 u94 94),(R u91 Z973 91)⟩,⟨Z1800,(R Z4847 u8 8),Z1800,Z1800⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z5583 u56 56),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3489,(R Z6834 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,Z6877,(R u65 Z29 65)⟩,⟨Z1029,Z4348,(R Z7807 u104 104),Z1029⟩,⟨(R u101 Z1895 101),(R Z4883 u8 8),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2803,(R Z5716 u36 36),Z2803,Z2803⟩⟩,⟨⟨Z296,Z3817,Z7028,Z296⟩,⟨(R (R Z1200 u71 71) u85 85),Z4522,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2222,Z5099,Z2222,Z2222⟩,⟨(R u121 Z2975 121),Z6027,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,(R Z4048 u8 8),Z7314,Z645⟩,⟨(R u91 Z1392 91),(R Z4660 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2375,Z5297,Z2375,Z2375⟩,⟨(R Z3209 u94 94),(R Z6358 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4198,(R Z7634 u94 94),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1572 27),(R Z4783 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2560 34),Z5452,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3322,Z6728,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z6920,(R u1 Z101 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4406 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R Z4903 u8 8),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2841,(R Z5772 u36 36),Z2841,Z2841⟩⟩,⟨⟨Z406,Z3861,(R (R Z7084 u71 71) u94 94),Z406⟩,⟨Z1236,(R Z4554 u36 36),Z1236,Z1236⟩,⟨(R u108 Z2265 108),Z5142,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6070 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,Z4088,(R Z7350 u94 94),Z680⟩,⟨(R u91 Z1425 91),Z4692,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,Z5331,Z2406,Z2406⟩,⟨Z3259,Z6483,Z3259,Z3259⟩⟩,⟨⟨(R Z904 u2 2),Z4230,(R Z7665 u104 104),(R Z904 u2 2)⟩,⟨(R u16 Z1622 16),(R Z4802 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2632,Z5487,Z2632,Z2632⟩,⟨Z3376,(R Z6768 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z173,Z3689,Z6957,Z173⟩,⟨Z1110,Z4448,Z1110,Z1110⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z4989,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),Z5805,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z3974 u8 8),(R (R Z7119 u71 71) u94 94),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1254,(R Z4586 u36 36),Z1254,Z1254⟩,⟨(R u37 Z2294 37),Z5177,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),(R Z6107 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4122,Z7503,(R (R Z721 u80 80) u94 94)⟩,⟨Z1501,Z4730,Z1501,Z1501⟩,⟨Z2437,(R Z5379 u36 36),Z2437,Z2437⟩,⟨(R Z3288 u56 56),Z6578,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z929,Z4264,(R (R Z7706 u94 94) u104 104),Z929⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z4825 u8 8),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5521,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3441,Z6805,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z192,Z3745,(R Z6991 u94 94),Z192⟩,⟨(R u21 Z1149 21),Z4484,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2144 108),Z5073,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2942 121),Z5943,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,(R (R Z4010 u8 8) u36 36),(R (R Z7150 u71 71) u104 104),Z560⟩,⟨(R u27 Z1365 27),Z4618,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2342,Z5214,Z2342,Z2342⟩,⟨Z3179,(R Z6158 u71 71),Z3179,Z3179⟩⟩,⟨⟨(R Z773 u80 80),Z4156,Z7536,(R Z773 u80 80)⟩,⟨Z1517,(R Z4761 u8 8),Z1517,Z1517⟩,⟨(R u57 Z2493 57),Z5424,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3304,(R Z6624 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z982 91),(R Z4298 u56 56),(R Z7773 u104 104),(R u91 Z982 91)⟩,⟨Z1813,(R Z4854 u8 8),Z1813,Z1813⟩,⟨(R (R Z2779 u38 38) u56 56),Z5596,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3517,(R Z6848 u104 104),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3525,(R Z6857 u104 104),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u52 Z1002 52),Z4308,Z7785,(R u52 Z1002 52)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z4861 u8 8) u36 36),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2792,(R Z5615 u36 36),Z2792,Z2792⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3754,Z7007,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),(R Z4498 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2193 u44 44),Z5082,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2947 57),Z5974,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4024 u8 8),(R Z7162 u71 71),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),Z4628,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z5223,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,Z6246,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z780 16),Z4170,(R Z7543 u104 104),(R u16 Z780 16)⟩,⟨Z1524,(R Z4766 u8 8),Z1524,Z1524⟩,⟨(R u121 Z2525 121),Z5431,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3309,Z6664,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z6887 u71 71),(R u65 Z34 65)⟩,⟨(R Z1039 u116 116),Z4358,(R Z7816 u104 104),(R Z1039 u116 116)⟩,⟨(R u101 Z1901 101),(R Z4889 u8 8),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z5736,Z2824,Z2824⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3824,Z7036,(R (R Z322 u5 5) u8 8)⟩,⟨Z1212,Z4532,Z1212,Z1212⟩,⟨(R u108 Z2254 108),Z5116,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2980 121),Z6038,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z669,Z4060,Z7334,Z669⟩,⟨(R u27 Z1398 27),Z4670,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2380,Z5314,Z2380,Z2380⟩,⟨Z3232,Z6380,Z3232,Z3232⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4208,(R Z7641 u94 94),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),(R Z4788 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2590 u98 98) u116 116),Z5461,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3337,(R Z6736 u71 71),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z6927,(R u65 Z118 65)⟩,⟨(R u21 Z1099 21),Z4426,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1972 37),Z4938,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z5777 u36 36),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7092 u71 71),(R u65 Z447 65)⟩,⟨Z1242,(R Z4564 u36 36),Z1242,Z1242⟩,⟨(R u108 Z2270 108),(R Z5150 u36 36),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3094 108),Z6080,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z685 16),Z4098,Z7368,(R u16 Z685 16)⟩,⟨(R u91 Z1430 91),Z4706,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2416,Z5341,Z2416,Z2416⟩,⟨Z3265,(R (R Z6501 u94 94) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z910,Z4242,Z7677,Z910⟩,⟨Z1641,(R Z4811 u8 8),Z1641,Z1641⟩,⟨(R Z2645 u116 116),Z5493,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3385,Z6776,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z178,Z3696,Z6976,Z178⟩,⟨Z1115,Z4458,Z1115,Z1115⟩,⟨(R u121 Z2093 121),(R Z5020 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R Z5849 u56 56),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z3984 u8 8),(R (R Z7126 u71 71) u94 94),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4596,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),Z5184,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),(R Z6134 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4132,Z7510,(R u16 Z728 16)⟩,⟨Z1506,(R Z4739 u8 8),Z1506,Z1506⟩,⟨(R u16 Z2445 16),Z5401,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3293,Z6598,Z3293,Z3293⟩⟩,⟨⟨Z934,(R Z4274 u36 36),(R Z7718 u94 94),Z934⟩,⟨Z1765,(R (R Z4834 u8 8) u56 56),Z1765,Z1765⟩,⟨(R u101 Z2734 101),(R Z5545 u36 36),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3449,Z6824,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z6862 u104 104),(R u65 Z22 65)⟩,⟨(R u52 Z1008 52),Z4320,Z7790,(R u52 Z1008 52)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z4865 u8 8) u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2796,Z5661,Z2796,Z2796⟩⟩,⟨⟨Z284,Z3786,(R Z7013 u104 104),Z284⟩,⟨Z1181,Z4508,Z1181,Z1181⟩,⟨(R u108 Z2198 108),Z5086,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2952 57),(R Z5987 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,(R (R Z4034 u8 8) u56 56),(R Z7170 u71 71),Z621⟩,⟨(R u91 Z1384 91),Z4646,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2359,(R Z5258 u36 36),Z2359,Z2359⟩,⟨Z3196,(R Z6262 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z787 16),Z4180,Z7554,(R u16 Z787 16)⟩,⟨(R u27 Z1559 27),(R Z4770 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z5437,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3313,Z6717,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z88,Z3604,(R (R Z6893 u71 71) u104 104),Z88⟩,⟨(R u21 Z1046 21),Z4374,Z7836,(R u21 Z1046 21)⟩,⟨(R u101 Z1939 101),(R Z4893 u8 8),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2832,(R Z5749 u56 56),Z2832,Z2832⟩⟩,⟨⟨Z391,Z3837,(R Z7059 u71 71),Z391⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4540 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),Z5127,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6054,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4072,Z7340,(R u16 Z673 16)⟩,⟨(R u27 Z1402 27),(R Z4678 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z5320,Z2389,Z2389⟩,⟨Z3240,(R Z6462 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R Z878 u85 85),(R Z4216 u36 36),Z7655,(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),(R Z4794 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z5467 u36 36),Z2594,Z2594⟩,⟨Z3352,(R Z6742 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z6947,Z141⟩,⟨(R u21 Z1103 21),Z4434,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1996 101),Z4951,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R Z5782 u36 36),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z469 10),Z3880,(R Z7109 u71 71),(R u10 Z469 10)⟩,⟨Z1246,(R Z4572 u36 36),Z1246,Z1246⟩,⟨(R u108 Z2275 108),(R Z5154 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),Z6090,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4108 u56 56),(R Z7374 u104 104),(R u10 Z689 10)⟩,⟨(R u21 Z1456 21),(R Z4716 u56 56),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2429,Z5361,Z2429,Z2429⟩,⟨Z3271,(R Z6512 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z918,Z4250,Z7685,Z918⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z4815 u8 8),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u52 Z2656 52),(R Z5503 u56 56),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3412,(R Z6795 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z185,Z3722,Z6981,Z185⟩,⟨Z1140,Z4466,Z1140,Z1140⟩,⟨(R u121 Z2106 121),Z5060,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),(R Z5853 u56 56),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3994 u8 8),(R Z7140 u71 71),(R u91 Z544 91)⟩,⟨(R u10 Z1324 10),Z4604,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2317 101),Z5190,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,(R Z6146 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z733 16),Z4142,(R Z7516 u94 94),(R u16 Z733 16)⟩,⟨Z1510,(R Z4753 u8 8),Z1510,Z1510⟩,⟨(R u16 Z2455 16),(R Z5412 u56 56),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3297,(R Z6607 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u27 Z954 27),Z4282,(R Z7724 u94 94),(R u27 Z954 27)⟩,⟨(R Z1791 u33 33),(R Z4842 u8 8),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2753,(R Z5549 u36 36),Z2753,Z2753⟩,⟨Z3472,(R Z6830 u94 94),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z6873,(R u65 Z26 65)⟩,⟨Z1021,(R Z4332 u36 36),(R Z7803 u104 104),Z1021⟩,⟨(R u101 Z1892 101),(R Z4874 u8 8),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2800,(R Z5671 u36 36),Z2800,Z2800⟩⟩,⟨⟨Z293,Z3813,Z7024,Z293⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4516 u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2205 108),(R Z5092 u36 36),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2956 57),Z6018,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4042 u8 8),(R Z7309 u94 94),(R Z642 u5 5)⟩,⟨(R u91 Z1389 91),Z4654,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2369,(R (R Z5273 u36 36) u56 56),Z2369,Z2369⟩,⟨(R Z3206 u94 94),Z6286,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 Z796 16),Z4188,Z7559,(R u16 Z796 16)⟩,⟨(R u27 Z1566 27),(R Z4776 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R Z5444 u36 36),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3317,(R Z6723 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R Z6899 u71 71),(R u1 Z92 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4398,Z7848,(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1958,(R (R Z4900 u8 8) u56 56),Z1958,Z1958⟩,⟨Z2838,(R Z5769 u36 36),Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z3858,(R Z7066 u71 71),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨Z1233,Z4548,Z1233,Z1233⟩,⟨(R u108 Z2262 108),Z5135,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6060 u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4082 u36 36),(R (R Z7345 u94 94) u104 104),(R u10 Z677 10)⟩,⟨(R u91 Z1422 91),Z4686,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z5327,Z2401,Z2401⟩,⟨Z3251,Z6474,Z3251,Z3251⟩⟩,⟨⟨Z896,Z4224,(R Z7661 u104 104),Z896⟩,⟨(R u16 Z1614 16),(R Z4799 u8 8),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2601 52),Z5473,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3372,(R Z6747 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3666,Z6953,(R (R Z165 u2 2) u36 36)⟩,⟨Z1107,Z4442,Z1107,Z1107⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z4964,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2889,(R Z5787 u36 36),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z478 10),Z3885,(R Z7115 u71 71),(R u10 Z478 10)⟩,⟨Z1250,(R Z4580 u36 36),Z1250,Z1250⟩,⟨(R u37 Z2287 37),Z5171,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3117 57),Z6098,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),Z4116,Z7385,(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨(R Z1496 u94 94),Z4724,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2433,(R Z5376 u36 36),Z2433,Z2433⟩,⟨Z3280,(R Z6532 u94 94),Z3280,Z3280⟩⟩,⟨⟨Z924,Z4258,(R Z7702 u94 94),Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4822 u8 8) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2700,Z5508,Z2700,Z2700⟩,⟨Z3418,Z6801,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z189,Z3739,(R Z6987 u94 94),Z189⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4474 u36 36),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u34 (R u10 Z2126 10) 34),Z5066,(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u121 Z2939 121),(R Z5869 u56 56),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4004 u8 8),(R (R Z7146 u71 71) u104 104),(R u91 Z554 91)⟩,⟨(R (R Z1356 u74 74) u94 94),Z4612,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2329,Z5210,Z2329,Z2329⟩,⟨Z3173,(R Z6151 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z766,(R Z4150 u36 36),(R Z7531 u104 104),Z766⟩,⟨Z1514,(R (R Z4758 u8 8) u36 36),Z1514,Z1514⟩,⟨(R u108 Z2473 108),Z5420,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3301,(R Z6618 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z977 91),Z4290,(R Z7732 u94 94),(R u91 Z977 91)⟩,⟨Z1801,(R (R Z4849 u8 8) u36 36),Z1801,Z1801⟩,⟨(R (R Z2776 u38 38) u56 56),Z5587,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3491,(R Z6836 u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,Z6881,(R u65 Z30 65)⟩,⟨Z1032,Z4350,(R Z7809 u104 104),Z1032⟩,⟨(R u101 Z1896 101),(R (R Z4885 u8 8) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,Z5724,Z2804,Z2804⟩⟩,⟨⟨Z297,Z3818,Z7029,Z297⟩,⟨Z1201,Z4524,Z1201,Z1201⟩,⟨(R u108 Z2250 108),Z5101,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2976 121),(R Z6029 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,Z4052,Z7315,Z647⟩,⟨(R u91 Z1393 91),Z4662,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,(R Z5299 u56 56),Z2376,Z2376⟩,⟨(R Z3210 u94 94),Z6366,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4200,(R (R Z7635 u94 94) u104 104),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1580 91),(R Z4784 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,(R Z5454 u36 36),Z2574,Z2574⟩,⟨Z3323,Z6729,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R Z6921 u94 94),(R u1 Z103 1)⟩,⟨Z1095,Z4412,Z1095,Z1095⟩,⟨(R u37 Z1962 37),Z4908,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2842,(R Z5773 u36 36),Z2842,Z2842⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3864,(R Z7086 u71 71),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1237,(R Z4556 u36 36),Z1237,Z1237⟩,⟨(R u108 Z2266 108),Z5143,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3052,(R Z6072 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z681,Z4090,(R Z7351 u94 94),Z681⟩,⟨(R u91 Z1426 91),(R Z4696 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,Z5333,Z2407,Z2407⟩,⟨Z3260,Z6489,Z3260,Z3260⟩⟩,⟨⟨(R Z906 u2 2),Z4232,(R Z7666 u104 104),(R Z906 u2 2)⟩,⟨(R u16 Z1623 16),(R (R Z4803 u8 8) u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2639,Z5488,Z2639,Z2639⟩,⟨Z3378,Z6770,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z174,Z3690,Z6958,Z174⟩,⟨Z1111,Z4450,Z1111,Z1111⟩,⟨(R u57 Z2067 57),Z4991,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2908 u104 104) u116 116),Z5841,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z3976 u8 8),(R (R (R Z7120 u71 71) u94 94) u104 104),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4588 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2296 37),Z5178,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3136 121),(R Z6114 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4124,(R Z7504 u104 104),(R (R Z722 u74 74) u94 94)⟩,⟨Z1502,Z4732,Z1502,Z1502⟩,⟨Z2438,(R Z5380 u36 36),Z2438,Z2438⟩,⟨(R Z3289 u56 56),Z6580,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z930,Z4266,(R (R Z7707 u94 94) u104 104),Z930⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z4826 u8 8),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z5532 u36 36),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3443,(R Z6818 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z193,Z3746,(R Z7001 u104 104),Z193⟩,⟨(R u21 Z1150 21),Z4486,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z2155 108),Z5075,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),Z5954,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,(R (R Z4012 u8 8) u36 36),(R (R Z7151 u71 71) u104 104),Z565⟩,⟨(R u27 Z1372 27),Z4620,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z5215,Z2345,Z2345⟩,⟨Z3180,(R Z6159 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4162,Z7537,(R (R Z774 u71 71) u80 80)⟩,⟨Z1518,(R Z4762 u8 8),Z1518,Z1518⟩,⟨(R u57 Z2497 57),(R Z5427 u56 56),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3305,(R Z6626 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z985,(R Z4300 u56 56),(R Z7774 u104 104),Z985⟩,⟨Z1814,(R (R Z4855 u8 8) u56 56),Z1814,Z1814⟩,⟨Z2781,Z5601,Z2781,Z2781⟩,⟨Z3519,Z6850,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38809 ok38809)
