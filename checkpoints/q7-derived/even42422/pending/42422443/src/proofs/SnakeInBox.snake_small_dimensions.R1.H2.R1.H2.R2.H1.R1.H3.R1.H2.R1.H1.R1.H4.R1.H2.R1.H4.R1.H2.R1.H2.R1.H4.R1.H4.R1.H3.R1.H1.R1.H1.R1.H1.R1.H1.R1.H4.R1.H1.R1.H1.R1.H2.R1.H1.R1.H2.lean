import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 17180917830) (lf 57349)) (node (lf 106113677910169) (lf 136352327729216) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 16577036300) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9150666052579048063144) (lf 990868890010042380) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110511187370117) (lf 3473779) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 9150359765465805717532) (lf 128104447402121) (lf 128104447402121)) (node (lf 22549241934) (lf 1153006175592538138) (lf 22549241934) (lf 22549241934)) (node (lf 1007715) (lf 9530032142) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 954870333855924252) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607913) (lf 1117002670025932840) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725718556701) (lf 15972810803) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 720660607472500762) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361941) (lf 116558702215196) (lf 6241361941) (lf 6241361941)) (node (lf 138001528610971) (lf 131956832010342) (lf 138001528610971) (lf 138001528610971)) (node (lf 7181475939) (lf 120955406614536) (lf 7181475939) (lf 7181475939)) (node (lf 141303956119745) (lf 9445777888822361391136) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335431) (lf 3227975) (lf 1071977664975962192) (lf 1335431)) (node (lf 1368227) (lf 139652339056726) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 98415820718094) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980467941) (lf 8191345237617185357836) (lf 16980467941) (lf 16980467941))) (node (node (lf 774704907278172292) (lf 3178881) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1342104577880981538) (lf 8412553052910864777244) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 51132995510293) (lf 98418102419504) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 8781650056275731136526) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598996) (lf 1135014319756378152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 1008916279237279788) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 6493884492663606050824) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 84667764621338) (lf 17249050845) (lf 17249050845))) (node (node (lf 990879889489035404) (lf 136350046027806) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362510365) (lf 1144052859924365436) (lf 4362510365) (lf 4362510365)) (node (lf 1876195) (lf 8559928838321111941132) (lf 1876195) (lf 1876195)) (node (lf 3424519) (lf 990888681219424304) (lf 3424519) (lf 3424519)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 8781650099156684619868) (lf 9463472261)) (node (lf 810742502202294404) (lf 16913399932) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 745551) (lf 882803943187972116) (lf 745551) (lf 745551)) (node (lf 1135035764260307116) (lf 8191020979543525720078) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 10403094675) (lf 12483387450) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 16577495108) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 8117360107336654782484) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 1135012668542779456) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 900822192135553076) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 81372987424776) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106302) (lf 8781641055673546145818) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357582479) (lf 13423181868) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 720650710592782344) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 6493947545257412608012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326223) (lf 999906875724578884) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 11745419399) (lf 6346436651858344083484) (lf 11745419399) (lf 11745419399)) (node (lf 13758931085) (lf 792718200235491354) (lf 13758931085) (lf 13758931085)) (node (lf 1080995317913796782) (lf 9445453619753585475598) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283283) (lf 1966219) (lf 117110136283283) (lf 117110136283283)) (node (lf 1071961176664227982) (lf 9150620974244193681436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967087323) (lf 140746078863411) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943288) (lf 990873288056635412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888236557) (lf 136355549569144) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 1117002671636545600) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329633) (lf 107761266884616) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680482238152835136) (lf 10738073632) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1318945) (lf 16107601972) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 1153019920025387016) (lf 4362477601) (lf 4362477601)) (node (lf 128108608659625) (lf 792710504929165324) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326241) (lf 9445723865418042146884) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 1153042459476590662) (lf 286727)) (node (lf 123705863938201) (lf 15302459492) (lf 123705863938201) (lf 123705863938201)) (node (lf 565315) (lf 1112511163147206668) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 1152998479011299340) (lf 1925227) (lf 1925227))) (node (node (lf 900812293645844612) (lf 3408249) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416524425) (lf 8412499009715336232988) (lf 12416524425) (lf 12416524425)) (node (lf 6107603027) (lf 135800424022048) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 1152999578522927118) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 1035913685531148316) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880044) (lf 6862999537914772619308) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839492372788973043740) (lf 999920075568562268) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 8560009910810986151962) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682651) (lf 126454307012636) (lf 121506840682651) (lf 121506840682651)) (node (lf 137451504287898) (lf 1144050658216755320) (lf 137451504287898) (lf 137451504287898)) (node (lf 15504007331) (lf 8781641045777941495816) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171569856) (lf 107763951239216) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1597579) (lf 3260747) (lf 1153043558988234832) (lf 1597579)) (node (lf 15369314467) (lf 136354475212896) (lf 15369314467) (lf 15369314467)) (node (lf 8412670172895966150788) (lf 12013649934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175112365) (lf 8781650055176219508748) (lf 16175112365) (lf 16175112365))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342130966965370914) (lf 900825489059872796) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 121510330785941) (lf 11811577904) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131093) (lf 8117261028144852451348) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929289) (lf 878300895061114926) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443154581) (lf 1117002670294368300) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811344028) (lf 76974940848136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 10335420442) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18144022421519) (lf 102265856147496) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389042221) (lf 16576462899) (lf 8389042221) (lf 8389042221)) (node (lf 1908965) (lf 5903624713299868942348) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 120958090969136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 9445804944504986124382) (lf 10000375941)) (node (lf 1026919682631024772) (lf 139654889193596) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1679555) (lf 9932529684) (lf 1679555) (lf 1679555)) (node (lf 69826438324271) (lf 7231817309306648477710) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 1638539) (lf 14161240211) (lf 14161240211)) (node (lf 7449468943) (lf 8265105201110486532124) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951382) (lf 12013142086) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 882786895523250196) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 126457260564582) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564823) (lf 1080969475765305396) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 9445399573259522048008) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 792721500045443104) (lf 2105473) (lf 2105473))) (node (node (lf 122608365609119) (lf 16107536428) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 98415418064904) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365787996386) (lf 84671790792716) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375385) (lf 13153992772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 8486258964412544385052) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 10335182874) (lf 5436465223) (lf 5436465223)) (node (lf 16175194345) (lf 96766553096206) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516071190661) (lf 16912572540) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622121) (lf 9298275991627431346204) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 655411) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185273) (lf 1153002877057892372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378261) (lf 1135043458626453624) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 9371954901322555981888) (lf 12416622745) (lf 12416622745)) (node (lf 70925010214945) (lf 8781532959386884407304) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002305) (lf 1153009474127659040) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 35736342749209) (lf 116560715481146) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 693631311851765772) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835915945) (lf 8191147079233580695564) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522857) (lf 9445777908613570691140) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 1153049056546455622) (lf 9518817198302440767492)) (node (lf 1008894837821505688) (lf 16913072252) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1728707) (lf 1112519959240359948) (lf 1728707) (lf 1728707)) (node (lf 876643) (lf 1044912086343876620) (lf 876643) (lf 876643))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 128105521225897) (lf 900818891990007836) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698602707) (lf 12013797408) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1152999578523009038) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 7084387488397454164012) (lf 434227) (lf 434227)) (node (lf 123709890977949) (lf 1071977669606621276) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 8191147086930162090010) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 139648446742556) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389140539) (lf 9298276029010826690656) (lf 8389140539) (lf 8389140539)) (node (lf 64328477483077) (lf 5460875833932270125068) (lf 64328477483077) (lf 64328477483077)) (node (lf 3162371) (lf 8781532981377116962864) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 127558113624156) (lf 7158066364012550996100)) (node (lf 11611218053) (lf 16107995236) (lf 11611218053) (lf 11611218053)) (node (lf 12027736550504384708614) (lf 999897533097164814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980418765) (lf 9445804899425009385484) (lf 16980418765) (lf 16980418765))) (node (node (lf 1216014783430770703) (lf 11275427880) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 368653) (lf 9298023790048298139676) (lf 368653) (lf 368653)) (node (lf 134705007206549) (lf 999895880608145456) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 87970862596116) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715631349897) (lf 1144021520219095098) (lf 101715631349897) (lf 101715631349897)) (node (lf 417831) (lf 9150620983040286703660) (lf 417831) (lf 417831)) (node (lf 1826911) (lf 8781280757807751200776) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 1071941381092147226) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52228882882575) (lf 126455112319016) (lf 52228882882575) (lf 52228882882575)) (node (lf 11658900736126495391788) (lf 806221308240166920) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 2007269) (lf 666609716033650700) (lf 2007269) (lf 2007269)) (node (lf 3260685) (lf 140749300564016) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 6912548903) (lf 9371954879332323426328) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 999897533499818004) (lf 1794243) (lf 1794243)) (node (lf 13503584176538449985582) (lf 8781343811501069385742) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190542357) (lf 14362435670) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458762415) (lf 9150593952646429409308) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 120958292295750) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 8191237155624174780436) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 138551888011388) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 8265006138411358617658) (lf 2023575) (lf 2023575)) (node (lf 1144037465621446814) (lf 8191047997842755108872) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023808609) (lf 107762877497376) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122606218043535) (lf 102266258800686) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 12013600776) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 8781343810401557757964) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277083) (lf 1071964470836330564) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188963496369373188) (lf 3539303) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 57727649128457) (lf 9371702679952213475356) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 990876586591281178) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 882783596988366862) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822122132367603810436) (lf 878288799225069596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369129474381430824) (lf 9371954882630858309662) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846119067) (lf 120952453726259) (lf 16846119067) (lf 16846119067)) (node (lf 1121531563521933496) (lf 8191345242015231868948) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 86871619387416) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 1144046259633373248) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 1044909887320539144) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358772929) (lf 130852622024736) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 53328528777241) (lf 16107651130) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 806241099718197260) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789388457) (lf 107761535320076) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 122052099571782) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 15570108496) (lf 1335429)) (node (lf 1008911880453062808) (lf 138552693194836) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1459212463387459588) (lf 1112470481350590478) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056427) (lf 122055186694156) (lf 2056427) (lf 2056427))) (node (node (lf 147336437276676) (lf 3391869) (lf 147336437276676) (lf 147336437276676)) (node (lf 3959808045) (lf 7084387479601361141788) (lf 3959808045) (lf 3959808045)) (node (lf 1744981) (lf 999887084515123232) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 130851414065166) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768329) (lf 1116979578335592478) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 8265006130714777223212) (lf 1482931) (lf 1482931)) (node (lf 123709890928845) (lf 1153057309863182440) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304224768221) (lf 107762474844186) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 720662262378037388) (lf 117658348077086) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3959791645) (lf 1117024664285020260) (lf 3959791645) (lf 3959791645)) (node (lf 1603345245998456900) (lf 639588118269378572) (lf 1603345245998456900) (lf 1603345245998456900)) (node (lf 3318163) (lf 999895880608301104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 130856782774366) (lf 4630585349)) (node (lf 15369314437) (lf 136354877866086) (lf 15369314437) (lf 15369314437)) (node (lf 127556839309448) (lf 1112473780288176148) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135039063198040268) (lf 7231790287708884205582) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 783713206178758790) (lf 11678081070) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879686285) (lf 1035937875927810076) (lf 11879686285) (lf 11879686285)) (node (lf 1098999269653364884) (lf 107764152582212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 7231916391796985692180) (lf 16712114405) (lf 16712114405))) (node (node (lf 828746454143238280) (lf 131954281373760) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 9372080991117006307372) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 5682263782215928414216) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578824415) (lf 130852219371546) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357615255) (lf 95669054717996) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 806225706286743560) (lf 4362592315) (lf 4362592315)) (node (lf 57731273482311) (lf 8559955859918876213260) (lf 57731273482311) (lf 57731273482311)) (node (lf 3211535) (lf 8781650074967428808752) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 11342766215) (lf 8412426952121298173980) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 1071955127537877012) (lf 1925259) (lf 1925259)) (node (lf 132507192058031) (lf 87970459942926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840616371454885892) (lf 15301959780) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855780697969049742) (lf 9150611967044938924060) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241869851) (lf 127550328717363) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 81369229738004) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 131956429316192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 1035937877941076026) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 792708306576998408) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 87966299504672) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 999873890375589896) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 87970325725196) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 140750642741316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 7822194192156302082076) (lf 11342766217) (lf 11342766217)) (node (lf 6375989263) (lf 1112516661644951578) (lf 6375989263) (lf 6375989263)) (node (lf 141303419314353) (lf 8560172033800502018062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7822230220957885309060) (lf 878304192388087836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 1080969474959999016) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133398294557) (lf 14765416540) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523833435) (lf 8560289130689348747284) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129505521677) (lf 94568469331996) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 1144037464077221984) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564941984) (lf 999873890375827464) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224686305) (lf 9445723845626832846880) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625756967207516225564) (lf 13423345728) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197630113) (lf 135799081844748) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803241) (lf 8781532961585907662860) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 14764703814) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 999920069864292422) (lf 155653)) (node (lf 123705863954585) (lf 138551351017536) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 990890333708189708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8855486620552901755048) (lf 999876089399001100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 3506547) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416589993) (lf 9297933718055750565916) (lf 12416589993) (lf 12416589993)) (node (lf 184724396580942) (lf 792721498770374688) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007667) (lf 999877188910628878) (lf 1007667) (lf 1007667))) (node (node (lf 10671562903) (lf 963877533110681628) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 1080989266169593896) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861204) (lf 15973376110) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 720660608143589402) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 117658213859356) (lf 6241361933) (lf 6241361933)) (node (lf 104466155454618) (lf 1117019164847833190) (lf 104466155454618) (lf 104466155454618)) (node (lf 6778806307) (lf 130851011411976) (lf 6778806307) (lf 6778806307)) (node (lf 141303419248833) (lf 9445804910420125663264) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1153042459476590672) (lf 1597575)) (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (node (lf 7822338331541218279556) (lf 135799216062478) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980467885) (lf 8560280119092047478796) (lf 16980467885) (lf 16980467885))) (node (node (lf 918820095354028164) (lf 3309953) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1342130966160048162) (lf 9150422815860589019164) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 64327135043605) (lf 135801497763888) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9445804900524521013262) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 837764098019508268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363716797751741530132) (lf 1026930677746794540) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103053717661) (lf 7231754255613330292744) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549853) (lf 990876586591436826) (lf 16980549853) (lf 16980549853))) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 8389140533) (lf 135798813253640) (lf 8389140533) (lf 8389140533)) (node (lf 15369789637) (lf 8781289767206029213708) (lf 15369789637) (lf 15369789637)) (node (lf 3178761) (lf 999895880608383024) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 9445732885811436437596) (lf 10000343173)) (node (lf 1026919682631073954) (lf 17047617662) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 876623) (lf 1112496870032703508) (lf 876623) (lf 876623)) (node (lf 1135039062795190444) (lf 8559955861018387841038) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (node (lf 61026184060943) (lf 1080980469271134236) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248672278) (lf 990899682174271556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 8191147083631627206676) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845128286226) (lf 1144019867797536832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466535) (lf 8264979113515059462196) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 8117233999950018412552) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099733975230) (lf 9445723842328297963546) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326807) (lf 116559775957036) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 806241099449761800) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 7231817308207136849932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227925) (lf 1044942872669372484) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 6862945485923151052828) (lf 15503581351) (lf 15503581351)) (node (lf 1810637) (lf 882803943590625306) (lf 1810637) (lf 1810637)) (node (lf 1144046262788374702) (lf 7231916388498450808846) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86321931657349) (lf 1966275) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 1117024659453181980) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 140749501890630) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515448) (lf 999880487445594132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2214830107) (lf 138554572824700) (lf 2214830107) (lf 2214830107)) (node (lf 8120639513) (lf 1080987068756918336) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 8117450172732132589576) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002361) (lf 990879885126402080) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (node (lf 8657575985) (lf 806222408020246540) (lf 8657575985) (lf 8657575985)) (node (lf 132506789404873) (lf 792710505600253964) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375401) (lf 8781650085962545086532) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 1044957166320730182) (lf 286739)) (node (lf 123708011454621) (lf 15436677222) (lf 123708011454621) (lf 123708011454621)) (node (lf 581699) (lf 1044933529236733964) (lf 581699) (lf 581699)) (node (lf 7449960547) (lf 9395896332) (lf 7449960547) (lf 7449960547))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637881001) (lf 9297942725255005323292) (lf 15637881001) (lf 15637881001)) (node (lf 14430150867) (lf 87966299349024) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 9530114062) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 1035935127148740636) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880040) (lf 7084360466799689891884) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441811996) (lf 1044956066809086003) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 792718202181648410) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 16107405340) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362559541) (lf 1117024664016584800) (lf 4362559541) (lf 4362559541)) (node (lf 8634112179769926238370) (lf 9445723832432693313544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506746634698944) (lf 8117450194722365145136) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1335443) (lf 3342667) (lf 1153049056546455632) (lf 1335443)) (node (lf 12148121763) (lf 138553498501216) (lf 12148121763) (lf 12148121763)) (node (lf 12027736550504854511682) (lf 9530433550) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980517069) (lf 9445732841830971326476) (lf 16980517069) (lf 16980517069))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 12013928496) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131061) (lf 8781343814799604269076) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954912905) (lf 131954483036212) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476296319124) (lf 1135017068803883052) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298167940976811278492) (lf 8117197971152999383048) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634747966) (lf 990876586591518746) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 34636831121423) (lf 13423149096) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389042205) (lf 135804450734131) (lf 8389042205) (lf 8389042205)) (node (lf 16443580645) (lf 6493920523659648335884) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 122057602613296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3178845) (lf 1155205) (lf 1155205)) (node (lf 1026919682631073924) (lf 1080949682676662296) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1794253) (lf 12013699092) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 693632412638461966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 1638595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 9371909845535072895004) (lf 97318524477583) (lf 97318524477583)) (node (lf 135254360342678) (lf 16576544838) (lf 135254360342678) (lf 135254360342678)) (node (lf 991351) (lf 882786896194338836) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501148690) (lf 16107765899) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023615) (lf 9298023803242437673012) (lf 2023615) (lf 2023615)) (node (lf 1144037465621479638) (lf 693629114774667272) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023841401) (lf 792721500716531744) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 136350985551916) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 135798813409288) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 8117261023746805940236) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408153) (lf 990899676335702084) (lf 3408153) (lf 3408153)))) (node (node (node (lf 747680011046158471) (lf 3359079) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26940786663433) (lf 1080956280014962716) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 12013748250) (lf 6376005711) (lf 6376005711)) (node (lf 17248952559) (lf 8117360104038119899150) (lf 17248952559) (lf 17248952559))) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 9372062967922403770396) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846151899) (lf 1466448) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284712) (lf 127553281785876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378253) (lf 1144050654123114616) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 1080989267780206656) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695200) (lf 9445615746041636225032) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358969569) (lf 120957017227296) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268019740704) (lf 806229005090111500) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608430249) (lf 8781442889593360089100) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162411) (lf 9445804930211334963268) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1153052355081388102) (lf 1106053)) (node (lf 8265006124671624773784) (lf 17047289982) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1859779) (lf 1153019920293822476) (lf 1859779) (lf 1859779)) (node (lf 1007723) (lf 1071933684510752780) (lf 1007723) (lf 1007723))) (node (node (lf 1171595) (lf 3539321) (lf 1171595) (lf 1171595)) (node (lf 128104984289417) (lf 8264952078723155656732) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430134419) (lf 16577200160) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 120955809267726) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 1134992877333479452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 900822191598682156) (lf 483379) (lf 483379)) (node (lf 139103053766869) (lf 1153042459476590643) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067549) (lf 8560081968405024210970) (lf 8658067549) (lf 8658067549))) (node (node (lf 121506840682645) (lf 102265185058846) (lf 121506840682645) (lf 121506840682645)) (node (lf 3959857197) (lf 9372063005305799114848) (lf 3959857197) (lf 3959857197)) (node (lf 1603345245998456930) (lf 5682236762817187397644) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3195139) (lf 96762392526896) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3260753) (lf 130856648556636) (lf 1089541)) (node (lf 15369347241) (lf 138553766936676) (lf 15369347241) (lf 15369347241)) (node (lf 128106595131529) (lf 1071955127135223822) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980418733) (lf 5682263785514463297550) (lf 16980418733) (lf 16980418733))) (node (node (lf 86871016292486) (lf 13087604776) (lf 86871016292486) (lf 86871016292486)) (node (lf 3288702989) (lf 954873082634993692) (lf 3288702989) (lf 3288702989)) (node (lf 134704470204565) (lf 1044933531652653104) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 8117288049742616723476) (lf 7852564533) (lf 7852564533))) (node (node (lf 6789122479188201341064) (lf 109964048818240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 417815) (lf 1144046258291195948) (lf 417815) (lf 417815)) (node (lf 69825498701911) (lf 9445363544462503018504) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 1153006175592775706) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86441664369572614550798358) (lf 16107503656) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11658900732827557789724) (lf 1112466082901360648) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1876165) (lf 81373255860236) (lf 1876165) (lf 1876165)) (node (lf 3293453) (lf 8191345257408394657840) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3162463) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 6346391615862070296604) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 1044916484390150164) (lf 1925315) (lf 1925315)) (node (lf 13503584176538181550126) (lf 9445426598155821203470) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 9298167905236374257692) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376104027) (lf 135804450734150) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 8560172037099036901396) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 1135023663659057236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 8412580091001303466042) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144036915530088606) (lf 720650712538939400) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808577) (lf 8191237162221244547104) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122608365592719) (lf 13423198254) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 16577003528) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 9445426597056309575692) (lf 1908841) (lf 1908841)) (node (lf 3293467) (lf 1153029265336959044) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1188972292462395396) (lf 3309929) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 10920940896786848227366) (lf 6420241642551826022428) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449731143) (lf 990890334647713818) (lf 7449731143) (lf 7449731143)) (node (lf 17248952553) (lf 882783597659455502) (lf 17248952553) (lf 17248952553))) (node (node (lf 7822230220957885309074) (lf 756690508633669660) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369129474381414440) (lf 1144046257351671838) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9224371956933029675162) (lf 135804584968272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 8560280123490093989908) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214830101) (lf 102264782405656) (lf 2214830101) (lf 2214830101)) (node (lf 12416524441) (lf 131956429357152) (lf 12416524441) (lf 12416524441)) (node (lf 141302345474209) (lf 1152996279988043784) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751857) (lf 140748226822176) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 882803942651101196) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899593) (lf 8117450174931155845132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 127550328799302) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 15972810832) (lf 1597573)) (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 806229005224329230) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943843) (lf 127552744914956) (lf 16040943843) (lf 16040943843))) (node (node (lf 147337511018500) (lf 3416479) (lf 147337511018500) (lf 147337511018500)) (node (lf 7181033517) (lf 900822190524940316) (lf 7181033517) (lf 7181033517)) (node (lf 51132995625029) (lf 1071944679626792992) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 140747018862606) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 1134993976845107230) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532083) (lf 9150449846254446313516) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 1153057310265835630) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599005) (lf 8191237158922709663770) (lf 16980599005) (lf 16980599005))) (node (node (lf 990879889489084564) (lf 123155906297886) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389091373) (lf 1117024664419237990) (lf 8389091373) (lf 8389091373)) (node (lf 15638241507) (lf 78074720927756) (lf 15638241507) (lf 15638241507)) (node (lf 3547567) (lf 1044931877553094704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 140752387571806) (lf 1409392645)) (node (lf 12148121733) (lf 138553901154406) (lf 12148121733) (lf 12148121733)) (node (lf 127556839309448) (lf 792714901700608020) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135039063198040236) (lf 666610815545278478) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1812111379) (lf 13087653934) (lf 1812111379) (lf 1812111379)) (node (lf 1417357) (lf 131954818383900) (lf 1417357) (lf 1417357)) (node (lf 1098995421161226388) (lf 135802839941188) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114389) (lf 792714902975676436) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635278472) (lf 131954483134528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 1080969475362652206) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 5903624711100845686792) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824383) (lf 140747824168986) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88521357615247) (lf 98967589650476) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 1112470480947937288) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 8781316788803793485836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244303) (lf 107757508804676) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 15503532199) (lf 1080950782456741916) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173263921290) (lf 1112519959777230868) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 140203907735727) (lf 8117288046444081840142) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (node (lf 1071961176731410598) (lf 9298185919634883772444) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8255168603) (lf 127555362160710) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 9932685332) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 1117015865977405536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543129) (lf 1135017069743407162) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051105) (lf 96766150443016) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889394241) (lf 10737991712) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140627843104910) (lf 105565196386356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 999897532694511624) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 8117288045344570212364) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178785) (lf 8191345268403510935620) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110511187370119) (lf 3309935) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637749927) (lf 8264916049926136627228) (lf 15637749927) (lf 15637749927)) (node (lf 7449731087) (lf 1071941381091909658) (lf 7449731087) (lf 7449731087)) (node (lf 1153054011731804336) (lf 8781532962685419290638) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2080579607) (lf 109961632899100) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607919) (lf 1026930677478359080) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057749) (lf 14898937907) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 8781650059574266019860) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241394717) (lf 95667980976156) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 1035953272043389028) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 1044909887320621064) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224686273) (lf 8781650066171335786528) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10625756967207516209176) (lf 123158187999296) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 869299194036617376) (lf 9395658764) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506789159081) (lf 9445615748240659480588) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309873) (lf 14898937926) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 1044956066809086022) (lf 286725)) (node (lf 123708011454623) (lf 139650862661696) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 1112510063635562508) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9150666052579047833768) (lf 1044912086343794700) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 756688309476966532) (lf 3252619) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879653513) (lf 9371720694350722990108) (lf 11879653513) (lf 11879653513)) (node (lf 22549364817) (lf 1112485875721568288) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 1044913185855422478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 1008892087766876188) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320616) (lf 1080990365681238056) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839366271999406669852) (lf 16577839214) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 87971265249306) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521223397525) (lf 123155772080156) (lf 88521223397525) (lf 88521223397525)) (node (lf 137451705688242) (lf 136355549610104) (lf 137451705688242) (lf 137451705688242)) (node (lf 106993846205060452603936802) (lf 140746616209416) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9482770506747171700960) (lf 882802288686039088) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1044957166320730192) (lf 1204363)) (node (lf 11611218083) (lf 126458870415456) (lf 11611218083) (lf 11611218083)) (node (lf 8412634141899923931268) (lf 78070694699022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980517093) (lf 9445723834631716569100) (lf 16980517093) (lf 16980517093))) (node (node (lf 918828891447050372) (lf 10201686040) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1342130966965370924) (lf 9297996768450533867548) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12544308438262509879316) (lf 96762392371248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 693635711173345300) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929301) (lf 864785695783780396) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622741) (lf 1035937877001551916) (lf 12416622741) (lf 12416622741)) (node (lf 9298167940976811344076) (lf 630578719320277000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609606975708) (lf 1044919782925189146) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18144022454287) (lf 139648580960286) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362444829) (lf 135799215906830) (lf 4362444829) (lf 4362444829)) (node (lf 16443580645) (lf 9445372553860781031436) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 1044931877553176624) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122437) (lf 3473751) (lf 8781695135152958406748) (lf 1122437)) (node (lf 1026915284316078212) (lf 138555109113976) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 876635) (lf 98416223371284) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 8781316789903305113614) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 12886040640) (lf 10403111059) (lf 10403111059)) (node (lf 3154436111) (lf 9150539909450900865052) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631447) (lf 999906881429028932) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547861) (lf 8560081965106489327636) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404368998033204142098) (lf 1144021520621748288) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466519) (lf 9297996781644673400884) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 8559955857719852957704) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 8781650062872800903194) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014166282383) (lf 123156845821996) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 882803942382665736) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 693631313126834188) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277077) (lf 1071964470836248644) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 900812294920142876) (lf 15503515783) (lf 15503515783)) (node (lf 14832738445) (lf 98416626024474) (lf 14832738445) (lf 14832738445)) (node (lf 1144046262788341934) (lf 792711604440793102) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339658901) (lf 16644137080) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941189365801) (lf 1135039057962696732) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846135515) (lf 140746079264838) (lf 16846135515) (lf 16846135515)) (node (lf 13872496543863466164280) (lf 1044916484390387732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129505521691) (lf 139654083993726) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 9150593972437638709312) (lf 12953526453) (lf 12953526453)) (node (lf 53332555735073) (lf 8191237149027105013768) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002353) (lf 999887084515360800) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 35736342749213) (lf 105565599039546) (lf 35736342749213) (lf 35736342749213)) (node (lf 8657575969) (lf 1112467182681440268) (lf 8657575969) (lf 8657575969)) (node (lf 132506789404841) (lf 96766418878476) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408169) (lf 9445732872617296904260) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 1071978764487606342) (lf 548883)) (node (lf 123708011454617) (lf 1966280) (lf 123708011454617) (lf 123708011454617)) (node (lf 811075) (lf 1112516660705427468) (lf 811075) (lf 811075)) (node (lf 8255299691) (lf 990868890010124300) (lf 8255299691) (lf 8255299691))) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15637749897) (lf 6862999529118679597084) (lf 15637749897) (lf 15637749897)) (node (lf 14698586323) (lf 98417028759584) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1044913185855504398) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 131951865454620) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564863656) (lf 900818893063749676) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709890978005) (lf 1112516666074136668) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 96767358402586) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362559533) (lf 1135039062526099552) (lf 4362559533) (lf 4362559533)) (node (lf 1876069) (lf 9445732839631948070920) (lf 1876069) (lf 1876069)) (node (lf 9482770504547611443392) (lf 8191237171017337569328) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1153052355081388112) (lf 1597587)) (node (lf 15369412771) (lf 139653010145376) (lf 15369412771) (lf 15369412771)) (node (lf 12027664488512300269574) (lf 990869989521514510) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980517037) (lf 8781695091172493295628) (lf 16980517037) (lf 16980517037))) (node (node (lf 1216014782356905990) (lf 10604339230) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 401453) (lf 1080969474154692636) (lf 401453) (lf 401453)) (node (lf 134705007206597) (lf 990888681219186736) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566565) (lf 720657308937617428) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349909) (lf 1144021519816441908) (lf 101715631349909) (lf 101715631349909)) (node (lf 466995) (lf 1144024268058640428) (lf 466995) (lf 466995)) (node (lf 9298154428528259072156) (lf 8190984947447971807240) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 999883785980477466) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52229017165839) (lf 123156577386536) (lf 52229017165839) (lf 52229017165839)) (node (lf 8388976669) (lf 135805256138803) (lf 8388976669) (lf 8388976669)) (node (lf 15638241477) (lf 7231790286609372577804) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 127555160834096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3195229) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 900822190256504856) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 990873288056397844) (lf 1925325) (lf 1925325)) (node (lf 13503584176538450182222) (lf 693632413309550606) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 131403519221927) (lf 8412724189696705167388) (lf 131403519221927) (lf 131403519221927)) (node (lf 135254830145686) (lf 1466438) (lf 135254830145686) (lf 135254830145686)) (node (lf 1040503) (lf 107762072190996) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 16107765955) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 1135017069340753972) (lf 1368215) (lf 1368215)) (node (lf 1008928926708973726) (lf 84671522357256) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841377) (lf 96767761055776) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105014032031887) (lf 138550008840236) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 74772159815688) (lf 12953575583) (lf 12953575583)) (node (lf 1108013067185963174) (lf 8191048000041778364428) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162395) (lf 999906875724660804) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 9150341751067296202780) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449747535) (lf 10335739930) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 8191147080333092323342) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136348821) (lf 17046790270) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369121227842879528) (lf 9372080982320913285148) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967070875) (lf 974928) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302812360888) (lf 130851816718356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 1144050657881211000) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 1117024661869101120) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490653) (lf 74772159971336) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969537) (lf 122056528871456) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 53330676293663) (lf 125356808634426) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 1112473779751305228) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803301) (lf 882782497476739084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195179) (lf 655430) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 14764703824) (lf 1138821)) (node (lf 1008911880453079196) (lf 123159530176596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 1153057303689166860) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 1152998479011381260) (lf 1958123) (lf 1958123))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 128105521160329) (lf 1080962877084827676) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698569875) (lf 990879885126164512) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 122055320911886) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 9297996777246626889772) (lf 417827) (lf 417827)) (node (lf 121510733455517) (lf 1071978769118249054) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025499227619420) (lf 882790194058133530) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506840682637) (lf 13423067166) (lf 121506840682637) (lf 121506840682637)) (node (lf 3959857181) (lf 9372081019704308629600) (lf 3959857181) (lf 3959857181)) (node (lf 1603338648727339076) (lf 7231763265011608305676) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227907) (lf 11811733552) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3293521) (lf 140752253354076) (lf 872488965)) (node (lf 12148088965) (lf 139653278580836) (lf 12148088965) (lf 12148088965)) (node (lf 15570903236) (lf 1153057303823384590) (lf 15570903236) (lf 15570903236)) (node (lf 15369609389) (lf 5903624714399380570126) (lf 15369609389) (lf 15369609389))) (node (node (lf 95667109314694) (lf 11543863340) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879686285) (lf 1008916278163537948) (lf 11879686285) (lf 11879686285)) (node (lf 1098999269653364932) (lf 1071953475719815216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 8560009907512451268628) (lf 7852433461) (lf 7852433461))) (node (node (lf 720660063086346376) (lf 109964250579008) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123072213014) (lf 9298276000423524368428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 5460875831733246869512) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887615) (lf 120956614574106) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86441664369572614550765582) (lf 136350717116456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11658900736126092673052) (lf 806222407751811080) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16443547845) (lf 8117234002149041668108) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 8560280138883256778800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 7895918118056491204636) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 1112516661242298388) (lf 1925339) (lf 1925339)) (node (lf 140203907735787) (lf 7231844330904412749838) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83417800140907063963435012) (lf 15033524320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 9371954881531346681884) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869907) (lf 122057803939910) (lf 6241869907) (lf 6241869907)) (node (lf 2089207) (lf 8781532965983954173972) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 1135023667417153620) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 1080969476167958586) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 87970057289736) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 8560172043696106668064) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7010483411371519295630) (lf 16107552814) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 990866690986631176) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 7231844329804901122060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326235) (lf 120959433146436) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188972293469052934) (lf 3211631) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 89464347826477860678582280) (lf 6862963500321660567580) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302181903) (lf 1112510064575086618) (lf 5302181903) (lf 5302181903)) (node (lf 16175145137) (lf 107761669537806) (lf 16175145137) (lf 16175145137))) (node (node (lf 7822230218758660702340) (lf 878294296783290396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 900814494748737576) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 130849266335795) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8781641052375011262484) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521685) (lf 86871887822876) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 1117015866312949856) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668572) (lf 9127460872) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751841) (lf 8191345248612301635616) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 53330676293657) (lf 138550948364346) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695665) (lf 1112496869495832588) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899561) (lf 8191237151226128269324) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178801) (lf 130849266335814) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 17180917840) (lf 1138823)) (node (lf 319523) (lf 126458199326806) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 720654009127665678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846282987) (lf 130851279847436) (lf 16846282987) (lf 16846282987))) (node (node (lf 147337511141389) (lf 3359103) (lf 147337511141389) (lf 147337511141389)) (node (lf 7181131821) (lf 7822257242551085383708) (lf 7181131821) (lf 7181131821)) (node (lf 46734814781461) (lf 1112496871911751728) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 8191345238716696985614) (lf 1859763) (lf 1859763))) (node (node (lf 31338296188949) (lf 1144001176099864606) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466531) (lf 9298023798844391161900) (lf 1466531) (lf 1466531)) (node (lf 123709890928797) (lf 5460866824533992112136) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050869) (lf 8781532969282489057306) (lf 17249050869) (lf 17249050869))) (node (node (lf 990879889489084556) (lf 126454441230366) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389091357) (lf 1135043461646352504) (lf 8389091357) (lf 8389091357)) (node (lf 15638241507) (lf 8117206980551277395980) (lf 15638241507) (lf 15638241507)) (node (lf 3358983) (lf 1071953475719970864) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 130857453863016) (lf 4630618117)) (node (lf 15369412781) (lf 139653412798566) (lf 15369412781) (lf 15369412781)) (node (lf 15570903176) (lf 806241100255068180) (lf 15570903176) (lf 15570903176)) (node (lf 1080992568731861164) (lf 81373390077966) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1812127763) (lf 12080734260) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 1117002669220626460) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 107764152664132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114357) (lf 792714903646765076) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635262088) (lf 1116998270033264704) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515671) (lf 1144046258425413678) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 6493920521460625080328) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140203773386943) (lf 8191345245313766752282) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282395) (lf 102266124582956) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 693629112828510216) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 9445399575458545303564) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260687) (lf 13153910852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 11745419427) (lf 9297870667660967264284) (lf 11745419427) (lf 11745419427)) (node (lf 14832738501) (lf 1153002877057654804) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 8191075022739054264334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 15436177510) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071953480082833550) (lf 9371972895929856196636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376087579) (lf 135805256138822) (lf 6376087579) (lf 6376087579)) (node (lf 70926621122665) (lf 1071938082557181972) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1286173) (lf 1144037463741677664) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 9298167921729048674362) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 882780298453483528) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926620958785) (lf 1044923081460072480) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191210140627843072142) (lf 13423247412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751483038) (lf 1071931485487259656) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1621361843598311524) (lf 8560009903114404757516) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211553) (lf 8560280149878373056580) (lf 3211553) (lf 3211553)))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 8412490002516081475612) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 1071955127940530202) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 9445615749340171108366) (lf 958563) (lf 958563))) (node (node (lf 5838675991) (lf 109964250284060) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 1035937876733116456) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332555767837) (lf 16577708126) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 9445732846229017837588) (lf 17114833147) (lf 17114833147))) (node (node (lf 1946329101) (lf 102265050841116) (lf 1946329101) (lf 1946329101)) (node (lf 516155) (lf 131956697792612) (lf 516155) (lf 516155)) (node (lf 140752589652128) (lf 1071931485487497224) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224555201) (lf 9445732852826087604256) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88521357631641) (lf 126456722931776) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620231119024) (lf 12013633548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835670185) (lf 76971183226892) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391797) (lf 15570108486) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 1071977664975962182) (lf 155655)) (node (lf 106113677893785) (lf 15034024032) (lf 106113677893785) (lf 106113677893785)) (node (lf 1597507) (lf 999897532962947084) (lf 1597507) (lf 1597507)) (node (lf 9150666052578913616040) (lf 1071933684510670860) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900803497552822404) (lf 3375481) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15637815465) (lf 6862972507520915324956) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 87965628260384) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 1071934784022298638) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 1008913529384468508) (lf 14429659287) (lf 14429659287)) (node (lf 1080961229026328744) (lf 1117024660258488360) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839492374438441861148) (lf 17180917811) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 8117288053041151606810) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223397517) (lf 125354795368476) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 138554572865660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 8191345235418162102280) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 882802289357127728) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1071978764487606352) (lf 1335435)) (node (lf 12148088995) (lf 16107962464) (lf 12148088995) (lf 12148088995)) (node (lf 8412670170696942895236) (lf 9529876494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112397) (lf 8560289126291302236172) (lf 16175112397) (lf 16175112397))) (node (node (lf 918828892453707914) (lf 13087473688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1342130966965354530) (lf 9371783744745506291740) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 121510330785989) (lf 96765009854512) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131109) (lf 84672327663636) (lf 8121131109) (lf 8121131109))) (node (node (lf 84122774184073) (lf 109962706640940) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443187381) (lf 131954818514988) (lf 16443187381) (lf 16443187381)) (node (lf 8265136760400524181660) (lf 630578719991365640) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 1153006175592693786) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165851) (lf 94569274638376) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389140525) (lf 98416223772692) (lf 8389140525) (lf 8389140525)) (node (lf 15638241477) (lf 5682263784414951669772) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 1071953475720052784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 9445804943405474496604) (lf 13221568645)) (node (lf 1026919682362589316) (lf 139654620758136) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1486246157188972610) (lf 81369229582356) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 61030076833839) (lf 6493947546356924235790) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 9298113862040845713436) (lf 7449600047) (lf 7449600047)) (node (lf 135254830145746) (lf 1112519962998456388) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443547829) (lf 8781442893991406600212) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501156891) (lf 125357748936804) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564839) (lf 8265006135112823734324) (lf 1564839) (lf 1564839)) (node (lf 140202699612319) (lf 8781316786604770230280) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 9445777885523826507802) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606352326799) (lf 125355869110316) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 74771488727048) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526567) (lf 693631313797922828) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326229) (lf 1153029265336877124) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134610055) (lf 3391845) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 8412471988117571960860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679501) (lf 84667764465690) (lf 1679501) (lf 1679501)) (node (lf 1144045712696983726) (lf 792711605111881742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622125) (lf 1144046257217454108) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853147) (lf 140754065293382) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283625) (lf 1071938082557263892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944730714125) (lf 1135043454868357240) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 9298167925027583557696) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313249) (lf 8560172030501967134728) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002337) (lf 1044923081460154400) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 53328528793629) (lf 13423296570) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737953509409) (lf 806225706555179020) (lf 35737953509409) (lf 35737953509409)) (node (lf 136904835915977) (lf 8117360102938608271372) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457321) (lf 8781695121958818873412) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 1153043558988234822) (lf 548899)) (node (lf 864779649745649816) (lf 16644636792) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1614019) (lf 1071955127001006092) (lf 1614019) (lf 1614019)) (node (lf 909419) (lf 999876089399083020) (lf 909419) (lf 909419))) (node (node (lf 900812294652502148) (lf 3473785) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716705222793) (lf 7084360458003596869660) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295916691) (lf 10737836064) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 1071934784022380558) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 1116978478823964700) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 1071977664975962163) (lf 139103322218715) (lf 139103322218715)) (node (lf 9372081034554964132026) (lf 8117360110635189665818) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230797) (lf 138548935098396) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362559517) (lf 1144046261780856928) (lf 4362559517) (lf 4362559517)) (node (lf 57731139264581) (lf 9445804897225986129928) (lf 57731139264581) (lf 57731139264581)) (node (lf 9482761497348356702400) (lf 8560172052492199690288) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597603) (lf 3211601) (lf 122060555403356) (lf 1597603)) (node (lf 12148121769) (lf 126459138850916) (lf 12148121769) (lf 12148121769)) (node (lf 12027736546106338197510) (lf 990890333842407438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16174915757) (lf 9445777877827245113356) (lf 16174915757) (lf 16174915757))) (node (node (lf 1216014783430647814) (lf 13087522846) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288702989) (lf 9150449837458353291292) (lf 3288702989) (lf 3288702989)) (node (lf 121510330671253) (lf 1112510066051481648) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 720657309608706068) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 131953878720570) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 9371954890327439704108) (lf 516147) (lf 516147)) (node (lf 9298167940976408625308) (lf 8559919828922833928200) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457101795695841518534718) (lf 1044919782925271066) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882915343) (lf 125355600674856) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658630516849915559964) (lf 135805658841139) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16443547845) (lf 666609715362562060) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 130853695766576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 1080966175351324696) (lf 3154452519) (lf 3154452519)) (node (lf 1679499) (lf 990890334245060628) (lf 1679499) (lf 1679499)) (node (lf 13503516619794991923246) (lf 84671925010446) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015240155279) (lf 1080987066340999196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 2023494) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 8117450179329202356244) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 136352864755832) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023591) (lf 9298167918430513791028) (lf 2023591) (lf 2023591)) (node (lf 1144037465621479582) (lf 8117261021547782684680) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841345) (lf 882793493264105504) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218076303) (lf 139649520484396) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 98415418146824) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365787996326) (lf 8559982881516640485388) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3195163) (lf 1044942872669454404) (lf 3195163) (lf 3195163)))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (node (lf 57728186064937) (lf 9297915703657241051164) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436465167) (lf 16577151002) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363561) (lf 8781442890692871716878) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369129474381430828) (lf 1080969474288910366) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698569883) (lf 2023504) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 140747421515796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241361947) (lf 1144052853146370172) (lf 6241361947) (lf 6241361947)) (node (lf 12953526425) (lf 1135039060378615872) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212065) (lf 9127378952) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358904001) (lf 127554087092256) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 35736342732825) (lf 126456320278586) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 1112477078286237708) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789388489) (lf 882782498147827724) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244331) (lf 120952453726278) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 14898937936) (lf 1204357)) (node (lf 1008911880453079192) (lf 16107864148) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221260487139394) (lf 806225706689396750) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925347) (lf 120955675049996) (lf 1925347) (lf 1925347))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 9297969746852769595420) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8043744303020015894674) (lf 1112510064977739808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 127552879132686) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768341) (lf 1144021518205829148) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 900825490133614636) (lf 417811) (lf 417811)) (node (lf 139103053766813) (lf 1112519965414375528) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050875) (lf 882790194729222170) (lf 17249050875) (lf 17249050875))) (node (node (lf 121506572181645) (lf 116558836432926) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389091381) (lf 1080990369707769956) (lf 8389091381) (lf 8389091381)) (node (lf 13134604255219359170628) (lf 639588117598289932) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3252619) (lf 990888681219342384) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 127558247841886) (lf 1409359877)) (node (lf 15369412777) (lf 16108011622) (lf 15369412777) (lf 15369412777)) (node (lf 13490487432) (lf 806229005626982420) (lf 13490487432) (lf 13490487432)) (node (lf 16980222125) (lf 6493920524759159963662) (lf 16980222125) (lf 16980222125))) (node (node (lf 95668115988618) (lf 13087637548) (lf 95668115988618) (lf 95668115988618)) (node (lf 1450157) (lf 1026930676673052700) (lf 1450157) (lf 1450157)) (node (lf 990909030104334484) (lf 1153018270220443696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980582645) (lf 8781370836397368541204) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278484) (lf 1008913531800387648) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515699) (lf 9372062976718496792620) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 78074452492296) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 122056126218266) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 86441664369572064459407374) (lf 138549740404776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 666607515064238088) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 8781641067768174051376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 11745435815) (lf 8264852999531353325596) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 1071938082557026324) (lf 1794187) (lf 1794187)) (node (lf 140203907735783) (lf 720654011073822734) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 8486529180390187106332) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255152219) (lf 135804584968262) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 9445615752638705991700) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 131956428857440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 9298023806540972556346) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051153) (lf 9445453616455050592264) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590881) (lf 9445615759235775758368) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191075032088930599054) (lf 136351119769646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 990890333439754248) (lf 12819226783) (lf 12819226783)) (node (lf 57731273498665) (lf 720652911562194956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408159) (lf 130855037943876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188972293469052932) (lf 3244399) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879653543) (lf 900814493943431196) (lf 11879653543) (lf 11879653543)) (node (lf 7449862223) (lf 999897533902471194) (lf 7449862223) (lf 7449862223)) (node (lf 17248952497) (lf 8191237152325639897102) (lf 17248952497) (lf 17248952497))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 900822191330246696) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332555817045) (lf 140754065293392) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523849851) (lf 9445723839029763080212) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214830093) (lf 92369446043676) (lf 2214830093) (lf 2214830093)) (node (lf 16711622809) (lf 1135030264822464608) (lf 16711622809) (lf 16711622809)) (node (lf 123709958095008) (lf 990866690986868744) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224751809) (lf 8560280130087163756576) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625756950164884652056) (lf 139650460008506) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695649) (lf 98415686500364) (lf 141300197695649) (lf 141300197695649)) (node (lf 136905372803273) (lf 8560172032700990390284) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 140746078945350) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 999920069864292432) (lf 1204359)) (node (lf 811043) (lf 16107880534) (lf 811043) (lf 811043)) (node (lf 125908377215173) (lf 882803942785318926) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980517099) (lf 140746884644876) (lf 16980517099) (lf 16980517099))) (node (node (lf 1206988891270258692) (lf 3383707) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7181131823) (lf 8264979100320919928860) (lf 7181131823) (lf 7181131823)) (node (lf 64327672045637) (lf 96761721282608) (lf 64327672045637) (lf 64327672045637)) (node (lf 1728691) (lf 8781641049076476379150) (lf 1728691) (lf 1728691))) (node (node (lf 31338296188937) (lf 954870334661230632) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 9371810775139363586092) (lf 1466515) (lf 1466515)) (node (lf 139103322218701) (lf 5682227753418909384712) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719069) (lf 9445615755937240875034) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990878240020267148) (lf 16107421726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362510381) (lf 1144050660901109880) (lf 4362510381) (lf 4362510381)) (node (lf 15369789637) (lf 8190993956846249820172) (lf 15369789637) (lf 15369789637)) (node (lf 3383707) (lf 11811815472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 140753461313646) (lf 4630683653)) (node (lf 15369412741) (lf 16644964472) (lf 15369412741) (lf 15369412741)) (node (lf 127556839309448) (lf 1112485874916261908) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135039063197843628) (lf 8117234003248553295886) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 3288719375) (lf 1135017067730141212) (lf 3288719375) (lf 3288719375)) (node (lf 1098999269653250196) (lf 13154803780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549861) (lf 96766955749396) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 7084387492795500675124) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 666607517010395144) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106334) (lf 8560280126788628873242) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326811) (lf 105564659515436) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 806229004821676040) (lf 4228341791) (lf 4228341791)) (node (lf 61029808136231) (lf 5903651734897633214476) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293455) (lf 990899676335620164) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79187223900077411688054791) (lf 3490145) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15503515811) (lf 9371657643955939688476) (lf 15503515811) (lf 15503515811)) (node (lf 1679557) (lf 720660606197432346) (lf 1679557) (lf 1679557)) (node (lf 1144046262788374758) (lf 8781370833098833657870) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 15436636262) (lf 99516339626131) (lf 99516339626131)) (node (lf 1071961176731410574) (lf 1080990364875931676) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 104576584825608357357961242) (lf 130849266253875) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515496) (lf 9932767252) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143888236565) (lf 136355549110392) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 1008916280579457088) (lf 3825541145) (lf 3825541145)) (node (lf 53332689952801) (lf 882780299124572168) (lf 53332689952801) (lf 53332689952801)) (node (lf 14167680482238421270592) (lf 1153009474127577120) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1071955126732570632) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311464) (lf 7231916387398939181068) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3277089) (lf 8781641078763290329156) (lf 3277089) (lf 3277089)))) (node (node (node (lf 92919001325701) (lf 3391859) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 1080958479038251036) (lf 128104984289447) (lf 128104984289447)) (node (lf 184724396580942) (lf 1112519960179884058) (lf 184724396580942) (lf 184724396580942)) (node (lf 958515) (lf 78070694854670) (lf 958515) (lf 958515))) (node (node (lf 5838725143) (lf 954848892238331932) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607917) (lf 131954818482216) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057693) (lf 16577790056) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 7231844337501482516506) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 13423050780) (lf 51129237020685) (lf 51129237020685)) (node (lf 483355) (lf 1117018065336205412) (lf 483355) (lf 483355)) (node (lf 6913040483) (lf 1152996279988125704) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250817) (lf 8781695102167609573408) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 106113677910173) (lf 16107700288) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119008) (lf 9396215820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579048063176) (lf 9395814412) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 15972810822) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p30970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1524736476783de23a489881e503c21df488f88ac8a93115c2a7910d0a9507ce874889c83cb15240f2876703c20254049845703ae152c087912b11aa23140f981f511524484452476783de23a40f281e10ece44ac2a4845912363ec43bc8663225a22e248dc74922062466369907a8ecf0254049911083cb15240f288c51f6207bc22b87671c8e154c47687530db207a4472913511d11d9e48e891b0ea62464369913503d107962a484572266078404a80911cda07942b6819c8a9307bc0f0854921c623a43b381e1221215f289ac37720f544b6049912ca267153c736512d9cd20b247d7510d812a024c1e6810f03a915262a488c4a14b0f3c3b7840283df07bc46a910d214a44d445250a59cda44b488681ef03c242948994e6d83c2025404981d71cd944d60f081eb115a44ac1e683faa14b0dbc85280e7026d44b60f7871108ae113c454852b225942960148027002a007408390a4a26707bc46a871108ae113c29288cd09f63ea2886c1ef03c22354462910d03ea07cc89588a51152040c890d121026d07be0f79131812a024c73481a51e1925963a5896483df07bc45650e581260f2c872512d812a02448988dc102f23c3a0f7c1ef225a23143c188e0a25b07840f7911f118944ae04a8093067a0ce40ea511f812a024c88f41efa25a44ac0f08095012222b489988a503de06744545133812a0784049810303aa0f4c1c888c0a26305840b28de6a25f227c44e512da2560f7c0f080950122068c0ce81e4a257009c00a912b225a15b47d881e90e9e1d6447088ed11ca1b541bb90a30dde17e42f686bd048d44b68958e6d915a391e04a80931c8e3c440d28e6c9c8f025404981a7035a391a895c1e1012a024c87181d70ada3ec43a788eca25313740d78144a24f0d24201512584161002891c0bb0289448604a8093020603940ea88bd07a60f34460838b1189205644b8814a23f0f34201833d03a944760a2911ba0b61eaa88ad115013112fe2fe84bea233043c88bc48b0995445620c91138f6a202c40d511187ae0b641a681d4a21f208444287ba8a93078404a8029004e005400e8093221a075c2a483db03aa429446a81f51149443645681ed11a907a645681e91149442e1eb82d8a21314840f2c8a903ca22b22f2c5e52201441e04a880ca20b0d9c14b5103918a23943a988eca203096c2e650fd879643f287fc3490265433e3698375219d43f612b82f705b117d636985f50dd943ee36990cea1f31b4c1ba86b70bf21bb287bc6970e49255e1ec86609273255c4af875d127143d61b683cf06020ff2879c0eb0a4d41c636586a920b21b94420d0e910811f8e139833520e21f8a878c1811b9543861ea90e0a1df1b5437e873e83cb0794462483b913620ea876c0950122082c0cc50eb86320d94361832aa1d3227c443427586c21b2c13a50e791d21d6446250e588060cec16c50e3812a024c2a281d6a1c3025482ac31b20a94376013801521b9222e446888aa1bf1afc39250d9812a0c6c86c427584ea1b943f3c7e710fa223a444c31906ca0caa0edc88903b54376314824691131d74492862d12711ff63fe888883b71d5c3ae894083af075c1a481da8fbb1eb444b87dca1b71b0c392480f8d861bf4392479b8f36203a86cc3c9070521be43e886ea1af1b4c35e836b0dd943563fe87caa1a7161c2e647fd91361ff23ffc7090e851e7e3cf87ff066921ae44f886aa1a3048419a90710f91196613186590b9d433e35b86eca19b1a641a9496b8dfa1a824b3c31b0daa1c24350493d92ce25ac3a7893ca19721ac44f87e2a193227c42042df8dfa1d0216ec2dd068e0b7a863c1930431431611082668f8b21e43e250a189ce05525cfc31b070a1a441a9480d86361c0c1c443eb86360e0a1ddc3bb07d60cd4838880c880b1b4c850413d8dae097c2c485ca826b04f419e81348803101419c8400973b2db45ce874f173d430e1b98296a183064485fc0910092028a85ec13b03920d4a85dc36f040204ea439c3f507de0d4a3ccc79910e542e604882bb08ce012c0524817910a205a85bc36d052e42d61a383fca1671194024819701451bce1b886f2a1631b4c25f50af8122013423080a4897f0dd437944b7896e1a3425f50ad8d121a5c25a50ab856a0292854c25b0b9d429e1ba86f0a14b040c080854d08ae00c2851c3770de542861bb86f0a13f024c05a509d84c6161c2e5509b8d721baa84cc09b05da425e3d688970fed425644a87eaa1270d941ff50918f62423e43c884ea11b0694845c05b08ea02b23f8c7990fe1422630a845a8f2f1e5c40b508789d21a823f6c8970fd9421602d9083858602ba840c4ed08b541fe02c8072a0fb183c16082a2a0f71adc377507986de100a83bc4c30d0a210c83ac89b10fd1e5e3cb87af0135207644a881ca0e7008400c8088a0e3227c3ff506f87960b82836c285011141ae3f588950f5541a602d80aea0cf0a340445065807a026a071c3db0dfa038a831c443054541863d5905f912a1eda82ec12906a5416e44a87cc90bf218442f5059890e130a071c6d50a8a1d9c3a140db81b6038c01850578dae096c1a950558e120e1a11cc229047200c2829c36f040e04da1dec3bd03da0faa828c6d50cba2e6e13185d0960f2e6c2eb8b06a09f041c264427f852209fc1a9504d8afe1702825c225046200c236fc6cb0dbd) (ReplayFast.packedGroup 6 0x209e42c88a2901321644044585910a16123cac8850f29208644288208f3b22543ce4791912a1e42412c89510a51a16441868490032204342458590c6161226fc84909bd111e41484468f43209c223479d904a111a19ac8010669017e3ce805e8f271e8402f40118f2600423cac79500211e463c88010a3d3061c051844b02a941a623a9068a3cf011c21251358da644d2880c6d72201179636b85e48993124c26442df8daa0b7a2fac3750be9196636b8658a1a71b5c86950f58ede43d2850c0952141428e36990a2a1371b4c84d46f38da61bca853c6d3214d427636b909ca1531b5c8544157812a055a0a9c09502a5056604a815882b702540ad40b9812602e239fc6d50e7d0e2618d83888e8f1b543a347418daa1d020aac09502a9125e2088496814f024405340a9812202a2050c09101411bc636986f08ddb1b4c37646eb8da61baa211c40f08451d1636a874481970c7c065432b86320caa2e6c6d70b992e6e36b8b9a8ba31b5c2e845c98dae17222e5c6d70b95173e36b85ce8b17104c2c54421881e1082214c40f0851109e2078426884b103c21240b3812602ca052c0910149028e04880a2a09f1b6482744c78db2131a267c6d9099d133636c84cca3c3103c8f05111881e444287cc77321f142ce04890b290f31264293485790f2215a88ec1670176447404f51e586a604b419280eea3c720543d251e180a6117425685b5085146fe27291bea29b024c8a651df85960d4a43dc85910f5477622e91db881e10f421251d98e521942890c4e10ade44828e6c12b2399475e1f991cea3ab013c12251cf80c6473a8e9c3ed05a20c2a8e8c5b70c05473e0328352a39b47340785145812211948a247e3a27a01c41af87e2a39b007c04250cba19609ca8b6c09108ca06548b651cb807a471a8e4c035238d1ea640587a8a38f12048e2c82f011f1eb404c408d811a004c04751c380b244f283ac3350d0a41d4400424b85160d4a121c24b0032090a05ac09300d20b5405a51c183960d4a8dfc4e30d4145fe8bf847108e6409a8dec19d12f1467614a83529e073c0c0bb919c9e07375c0b58f028fa71fc43e94803866a204440147cf912e1f3a8ddc4370c0546e63d287ad912e1eb28d2c41108b525162078053084924fe01a91a4926f24dc4a28751127d213e427887910313cf679e8e2102de373279ec16b03063cf28a6c1bb2299462e38387428fd7462c3f551b7a12e0bba8d7c061008602128b1c73505ae198a783c3cd235e07721c3c31b07a60e1a6e5c09122c536fe6df817702c605ec6e54dbf9e0e060c0b78dbe9e0f376c0b58f06a36b1a5430e85cd0ccd132e36c868d099546ce50289fb0ea228028d8c31b070d46be19e83faa35b005c0158244a357052400582a6a3530a240978084a34f19bc3748786a34b09c483f487f90fe1a128d1c37f1e6546860108244a33f00841204a7f8f0629fa8cec1631b8d466e2829199909a20ba8c9c4990a5901de22e919280eb01dc0008074a32f0d241fd5193881e464c29250bb820642ea8cac37b075d464e25684a7231144668a987330a961b6488c51918f161e141b883faa31f03643e1c8850f85463605d814890bb222c42e518b912a204a3edc25705b50e1618d83848f9b1f3444a87da8fc3202c3f05189a30e116a88bc6d9222d461e30e861b0d4146160e3913a816f024c05b518387c207e28c0c247064a0d4a8bfd17d1fea11dc7f8517d88da11ac806517b8326149a89dc571227545e639e854ea2ef01140988289011d45d63998662a2e71b0435051718e060e128b7c4130d4145b602080a2900b225c402516b86de0fea8b4c5590a0d459e0978352a247110489151658256021a692c2711a49458e02580a2a2c3018484f480790f2201a3dac80b0f69457e2b484848fbf21e43ef515d8fee0bba3fac7eb112a1fd2426c8971099456e2a7855109d2456636c84caa2af20bc242515589c2153a8a9c4e10e6615b42a75149812245228a8c3e305dd453e04a914d818242828a5c09322930184059514782ee02728a2c1950145450e01a809aa283121417987fb106944fe22586d90daa152a89ec03500e51f4643c87d0a2771ccc2a7513985b2199a89bc3f107ee0d4a899c449089e44c618f831d006144b681785651ed944ae0988086a13300d413890988ff721643fd5121838e153288fc83710a211fc2208504a22b00f488a511180a211742578422a21b00ec0b88098838307040e28352a213094482650e98aca12124b7c4550a99195632a845a8993042c26447ff8daa0f543ff47438daa1d0a4a1c31901ca0da41954941812a0e0e18d8382927b24f44b789410e96250a4b7c7530eb225ba162c2c50775439e03887b78f6e22543d150e3812a024c0efc33d0672077a83dd0e711c920ae41584469e2720544174e6d807a391e04d889d88fe1d9e3da880b106d0e0e1e983828ddf1b4c37741e583ca23a43b388e9113a3ec446a88bd0e9a0dc4476891d879e0ff225fc6d3097d246e04d87af00e61e9e44287a6917b23943ab88d4913b436422c844f11d223041cb839b117a22d411e86390efe239444e90d906fe230244ec8e908b2113c04a8397073622f445a822f047a22c431c88d90ce6176c7894767a1b22304105839d115107960f28f4c83df126429241e583de23a40f281e108021d9c0f281e10ed2)) (q (ReplayFast.packedGroup 6 0x1ccc32f531983a6452298bc15925860552841c47b21054b8e16490688fd71fac20d40d7a5c6035a98ac52b0a4e1b0437f86a0a5c7001c038474181764b8a1eac70907aa1d02989c3d302b1491601f9244a623073c8a4530f80b200dc8e09219256d448e01b8057256e1e943d187cf20be448a986c5ad048d4c2603091df04fa4c22985c353261304bc8d75307821e13328cec28123394c163d6910ca60711dc3ce52f580c24bd497c51df8166477c84f530186d20caa97fd297013d4bf616a82d706a54bee2549292a5f301848e452f783a2074c1a952f58166427c097812723bf0f5c8ef52f3808a0184836449389264562911c55b24454bc615e909ea5df06340608158a5db116c0ac870b07094bae3d292e98f5a45f2973c22d00614b961108352a5c7069c26e8144a4b705c492d92b6a5c310bc218847109854b7e033806906a54b0622f92c0a3af014c22584f109de16d421451c188e6475a41fc1cd23811a1641f8684a5bb0adc12148438b26216441e483b890e130c252883b10854b6e304845aa5b3257c2a952d78f9a07da96ac4d9034a48240a252d3825e473a423c021048d200e08f8803108d4b460d180aca59f011404352cd88f24b32891c1a5224602b2966c1ad01594b2e1e98384a593016c23a81a502c24b1e056906101314b1630a9081812a4202961c3d310c14b062d99228a57f16cc8b852bd86d204ea95dc05700e14ae694b8098a56f046c03852b58082028a959c4671b95029e15c80a6a3e3444c8f852b181324abe3e287b0a55b1c8448c52738d7a49ca44ac1af11294aae22f85a723cd48460229210a5530224953c021251d4a9623c81af01614a8e07786c901e10e1e3818386a543071c8a5529f816a07048a5529d8ae614aa94dc4730b7610aa94cc09b252f444c20d52958f721eb404d52938c324a4630b86a0a4f7118c93d528f848209142d8832aa51b10bc15e85b70cc14a2e023845f0b660adc1428429048609143648021010a04ac098832aa5130abc30791430f6a20aa943d1bf0d42186422d52858c1e1e72941c09324df19a430a85a924dd4a0630787a0a4ff163420d527d881e117c22d527b8c7a1904390867aa4f3434c330527784d201ca93ac5d7085d251622f8944a4a711e4929527386d61bba938c0c3092d25162d98944a3ab475419540f9885e443c83440f381f2005c079526f8b3a498a936d143237244f2935c2ab0135188638d86a0883f117c2cf85af083e46fc296862108b549a627786a0a4cf15fc12885c10d62499643688290b25498e2318639234b1c8c38d91bf234a1a82930c1bb23fd497e15b8287009e091401580f0a4b30f44430493fa4b224fa8b9c48d22e5497692a8098a4b746e404c52298c2a0adc9145259a372450a92bc17f0942445292ac7af0f4e01c2929c1af015949463d5924fa0be48ca8fdc1a323f521de327887510ee1fb4410907d001210ba926c71d0d41492e23192498e4218e2151c7b30f561fc482f82a2a48f41ac83e524589421062921c2b72211490691987b90f5a027291fc3670d920caa91ec2b9215d45ce3809172a4771c4431c52398f56027a91bc0530b6610a23a3c3d50e121d1a91ac5870b9520062c98859100148ce15f9068a4631d8c392522f88f60b24855522d8166019c1a9522b8c2a48a6336863ca44f1f4422352258c2a19a431e51d389b20522884c0450cda0a1418391d3061a0b3482e9108a447134c282505d82624172910c7b50131487e33a85a90c79487622f85af0c821b04214408f811e207a90dc6c10e49486640e87a2a42f117c33a85a70c79485632085230851484e02582b5014148461468084a40319bc89d87332401152e399854aa41f1c341c3520d82120434018520ba0be02b2904c7d10f7a02b2903c689097614b28f1d1e3083548168e78084a407118402680a2a403115432f459d844616728ffc185236947f6149830aa3f70af405c51f989b2051a8fbc4ab0d4147d60bf803b013d47ce0288428a0b3061482c45b58b4616d435051f1894210728f7c7330f15479602791e4801b416c26c800d028947b682d84d902920036006879ca3d713648c651d78b7610ba8e4c045050a02128dac0c102a945fe1f691d6a2fb00d404c517188ba01442578428a29b0b4c84f512989ba225288ec057015944268eb8084825b049409683528b3b16742e1858aa17b0b4c05b50ab80ae02ba82cc0c101e141362e2826692cb026c00080ae92bf1c241ea838491470b0c834489f835e44a4147c007015909f613e828f06a5226e02b87ab20be02ba151c0af00120a8a3f1c0350fc5226608190bc912f1a448da489580764472446c469239122162348480910725944af48818d9e442243fc091215521f6367904c8b831b3c2e044198812106220ec4090839105e20484168837102420d44c38da2130a434c6d120b11b8e36586e28dc31b2c37046e58d961b92396c6cd0e591cbe366872e8e571b34395442b881610aa218c40b086110be205842e90cf17545c2432386220c8a216c40b0859218e0c2914c90c30c6c8b84811a2fe202e234917c8fd320443f44793911a1e4a3f9c80b0fe51f5640587d48f8f202c3e347c190161f023d0c8970f41004644b8010907f218441f485990fa21a2429c89b10fd212644d88989053226c43344df913e137a02fc89f00bd) (ReplayFast.packedGroup 6 0x199a0e6c1cd01824bb29cdc60f2735486602c9219110952063bd8218a8ff0dfc153547d80b647028f6c37f0c1e47b2a3dd1990a0d4d2e9a5847c8f471e8c0385479818247fc27790a1254612d40784b618eaa2d828d0c013234151de23985ae8b0f161c2e4547588de015c2409219a68a01ca89ec481268a44f283fc05920fe48648e054738fe20a9aa38c37f02de0522a37c0c503720552a36c17b230551ae13c8221048151a605f812701e9519e15f80aea8cb0a14186543b8c1e50ea2efc5b10b421a822eec6db21ae177c2ee82690b1a090a44ec89d2769518e2ab846b09054fde16493f6a8c311b42358fe2a6f311a49bc537788964ddaa2fc047084d517623692451e264dfa998c039105e20b44188815103a1e9c998841aa8b711b42415459855e026aa2bc60d100151562d4846705764892946c05b20be207494680ae828b13640b28144a8a705dc04f545180721062a27c03d0831479e21991e6a89b118c22a861f0a5916be02c842e8b3f167c2d791bf0a4921e60ae8878a44316a431d48518a0e4884428544b8192125a9a0c4e10ada4d029e9d3d301392bf61ab8afca89303fc434544786b21b8aa22c0352865510e01d809928831d9c4425375831e4dd2a1fc89f0f5550f60e7815aa8771ca43265439a2f21742a1bc05708de1eac3d7905f0f4e02bc056807327f603ec1e1824f06be4342549ca9f15560e2c5495435809a10a2a19c05708de4dae9b58070803300ac00c80f4a86309cca17c7e70dc950b624384a4a8570e140ac5429906611fa935c7ad24d5509e1e681d9067a0ffaa12c89d0131508e0b093aca8430dbc1ff541f820e4562a0ec349067204eaa0dc013108d50662ed85d7147143fe1b790ff07fd505e3fe8322a82b117421452cb82b24b2c0aa5413809e03d4a08c02b048d503e1c689daa81b1174a05c04708514c2623a9308a81311bc23f5407835e4472a02c6a90dc515162a283db0e89500e04185fb087950064f089ff071627c258ac05308512c4615b9394961f015c3d1807296172c2c58e8b0f07162c52585d40116220e5c585540187220e8c58453ff8a6a20ea8f1c03923c64fea080c105020200c29fecf1308fd4fee01c8070a7f311bc05753f788de439e02b90e7015d4fd64168480913f416c82f8479113d1f463e88832a7e71eb44178480a7e319ac9ca53ef8b3646fa95cc03d2571042e0858030a7db1a2c19553eb88aa1b5c36a866690b744bc42d43bb85d2093c1dd53e988de02c25adc3ab072a2d6a9f3c46f09014f9622a844b0cd618e256fc5d915bd4f8e01e879708314f8636b86d50cbd4f7e02b8072a7bb013c0775323809e03cc078831926454f6e8e7808aa7b32bfc5be85db17094f5e0e7914aa7ab05fc9da93d3a12214129e8d347279f20bc9e6c81524894f2e269846b0f414f263d787ad102e20bc20c847f09321554294452f80b610ba294c529089614ba9e3c3d705b5448e0af9122a6db00f49b653c5808221fa9e1d05b02854f060c490a0a613016c21651eba3d603641cb8508909f10644278504839707340e59308a77f06ec05953bd8376452a9ddc467217d4ee6416847ea76f0abc15053b5807605fc04c53b380b210b29d8cf1308314ebe0b693ad807a02629d5c269227921fe233887ea7530c8c86a8122a74f1d1439f83390d121bba9d2c5fd214d190e35386de8c7718ec22686428b97098c2e553a389da055a9d0c031226209741a9472b8dfe1c0422d43c5878a1caa9cfc013004209229cec2d7038a02da9cdc2c105494e66207845d08b52dfe35586e496f71d941ec865b05bd2c06361894295fb034c0904afb96f62c0457e85d515f52dee5bf85db0bb22dea5bfcb830bae2dfa9cbc46f09024d3405753958c2a18fa9c9c6fd0e8545a62699168a723138422d51dd80a647729c7d1c1000202629c6c66d0cc14e2e2368480a7134d34834538780b24e168e09383a67e22129c0c179238a4d1a9bfc56308f9004618b8010a6fb012c43f537b843e08743f244d580b2134c26a5313a62646d23f2c2730fca164a9bcc05924b600e420487a5103e20bc038842d08fe04642af81f1013244543d7883b102e1ac420d537788aa18f29bac4e70a4d1f9641487e4a6e71154293454b8ada152a0cbc049032e02a295bc037256d47de25991f6a6e34dbc3b39346a6df00d49b6c17901314dae9a2847ea4170654909496f8e6615f44b747a3a4161e8a223c447211e140a0dfc185037e46d292fc5a924bd4da694893678da61802948c6430c7a1bfc94853658b4e45c29b1c28726c30adc186535f8f2a1eba9aec5a724494d6e0e380b2a6b31c842b9852b08aa18e29abc6190c2e12b49aac4a70d414186830922ea6a70fe418653518aca06949a7c46f269211fa9a6c7c1106d4d2e3ce882ca69320b482f911ca68f159423f53458f5220da998d331085d4d0e02c925b806a496a9a0c7210a494b762d992dca3bb16cc8ee533f904220c299ed1990a154cee01a9339910a4cde3b3809aa66b13643d053338076026a998c5d720fd4cbe1b48136a65b417c845532b803e022a994c4ed03b94c9e30a8662a64b0a2413c904b264702fc1a95227a44e0522990c7110c814c7e2399280a63b074405945b589d613a42da44d589ae135401c842d00e203f420c841b085a10bc24f857f20ed4aae21992aaa637))) (q (q (ReplayFast.packedGroup 6 0xa841648d012212190c643871102ee0ecaa65cf13083551ce3d9860f28e52ef601e8409062e0c5402d94ca97572ef45d5803d061e0c4c18a8311050a0ac404d87b30fe220249db82a10c1e0af4680866d22120c1464a83df02ee0ebaa65c7910f565326158809aa987118c1498675008a16a41219229048a0884111863b0e4217449398600a76f0c4c18a82b1054d4ebe155858d0c81474e27381890a55446e01e93b720d65162634c3e905dd312620d8f1327152f66146808c979b0acca614bc182da4ebc88d91d2977b060c2048c4926be4eb48c780570f561eb45e68bb720b620bc2379463268e474c5ec8bc1037e2ef2624cc4926da1eb441794a319d131262049115275a463c24c87ab20b6474c6348c49191e4166021812b20b1474e18b831323a54d7e18b8315007a4d7c9d6495792ae197a636c04518d9513e8e78086a31f00f418b8311276a12848c751f1807a47c49da53b786260c5415f93b6a31f05fc8c787ae90f3513c43c93aca98f102488a54c58aca14128a7c18d229d4abe95780d4a9870c4c188817707c20ebaa60c05927f552fe23485aea91f134c9ea5165808645928e4c12b2391421602d8475291e4212836c04520d94f1e8a593c722c152f688991f4a9774d1c3b3948aa39b010c8e654b98b7628da990d293264152de2c6922aa96b0374018450f8a1e116aa53c46b294d52ce2698506a2df10448b754b1834602ca3a0c15f0e81447e15d86408f8f110423f40d78aca00e4250811b02ea447c3d487c701ad52be35d86eaa313103c253850d231152b62dd8a0aa957102c26984710f39476e02891daa95303b412141bf89da06faa14c5b70b5d4dd6282846b211e50a291bc45f246d4d262379349268d483e232937482a3054490754a78abe11faa52c15702b603040d054a388de4d1aa4fc4790159511e15f906328cd4e962699302a60b01848a652eb84025082913c37f0c1e489a958c0c102a5495604a80911b7d44ee36480eb2601152622b85490402153a370c6a70bb60d843705107923218e2876c3d105b1438e35d93a48bf317e485850958eee0dc448c4ea78a4215f2683c0e5026d33ee07281988d571aaca234c6d850a0912588c6b70dd5254e1ec874492831bdc396492f87a2198a484d09520b60a94150844500160522468c37f125d23362ec890881c74d34952406f812201bc04a8dc90126038c6cd48a5a60a20ba441c6fb0e59201e01a805725d601ca321c66d16210ffe2c692b8858b1af416243bb879a0ffa1adc36b06550b161b586f083d311d494641df813e0ecc0edc8070f6101be03789530126077c6138c2b05620dfc45a88c1045e076c45841df81c601ba0edc8a506be025487090d9220e25041f583d111da231447481e9115a22e43a780fb0775038e4a98457012a0dfc46090e121b2441c4a083eb07a223b446288e903d222b445c86cd058a1d3c0d782c91a02323c683913b19f501be158809518da31a40498e4f01c6254c0138015003a009445288a9116a01bc27a81df118a0b1447486c30a4252640fa8f050326085c19590e306ce0dac11e85311162239446c85db03b615ac42e8642858b22941ad809507222304870894107d60f4447681e9115a22e43a780fb057e0b120efc06f01c622a445a832107be150c466809d0f661ec440487df03be0ed22a1c6c901da22220efc71106ca0f7c27a88a912a6229404980951c9e115c22784990d5e14942aa90ed0416033478281f901f606b479b883b0ada23448928f3b0a860bfc44186bd0ddd01be07188b5013a025407188a9012206740f0819f01da03344a988a518da31a40498e4f089e005400e822f047a021445884291a9a01bc78c94371e51038e04a80e302d6060c79a40e381c6077c257849902d6025415893e31e31077e07186c912a6222404a8ea702ba024c10c820f0a3615bc2b981df0dde49540b3907b1e75495683d8eee81c705744a98457089e025400a802501e214b436190eb01c63a9e753816102ce3ac2753cea702e23c12071c15d089e115c2968527004a005407880950126083c2b7857301c6077c377925502ce440c79d5255a2063bba4a9d2552562024404a8dc912a603940758457089e0dfc0b788c11c2e441c296525592a6039492a816b11514956a4f8953022a02540498e4f1e0a04ac6a6803500ae0ac492a54a180ae495692a809aa93f4ac404a8091293e058c6e4549f82ee4ac64a980e5115149061e883ea92a70da404a809112a63724195868906fe0e24460495386420454920809512a63a9c794803b238f11bc0be91c692a705ac190811512a6009c00a92b1275a45f404e8ecd1a820aac1578ebf050a16cc12252b1864204544a9949f25623afaa4fc321022a49044a987ab20be1ecc3f88edf08de0abc15f946700120dfc150549d8aaa120a958c2b1056e22d2920c0950122024c71e8d9b1c9e254e01d80bb02ce4ac406a4913855e490247fc8ff09fa13fc4a948ff91fe13ec489549b8822507aa4cc8d711aa00c248ec3710eda24728f4c1bb23d2525e00f80b2a92b0bbc84b809ea9270bcc84b809ca9231aec202548fa21e4702a46c4d906fe51c43e9939a86e70dcc1a9548b82f202729c4d389110902a60c780a8a9130acc0c1809ca90f021c2fd8084a90b11bc02b827122794fd682f93f4a80f11e4a03548388a6) (ReplayFast.packedGroup 6 0x1a0ea6594a68cff11ac1d9c4dd0f390ec608a826900e90be6121939f05f2427a1d7c4d30c1e4c0a199c67524410cc602c91c0865f13740d38146865b1f1c2834311863e0c6c0ac41df8abe15a4821405f9756309c01e8409062a0c5c02f82ab01361eac3c880550f661fc418992f10541076e0e780b280bf2eac02f8c26839b06240dd9497214106de1448084836b13c4934414980c24592084c03d0291017e02f858d021200f46548149a52e2eba02fc10900be32a42318313007a0524159809b0f6620240da86410c320e244de41b585660c4c18887110e420ecc1d8816b07c632020a4c10900be0524654803d0312139c0dd8155005a0acc04d87b30fe2118c04992db276d05260848ca9007a0acc04d87b310122f34647405f8212017c0a48ca519e2077c5e0918f0e22319c6238ba924c1052602f81cd021200f40db8149178206d415981df01361c4c3d68c81105e19aca688c7a836b463c20481bb036a0acc0c181df26be1c4c02a8c5d0172452c33982bd176e426462941b5a4c2112c22a86410e22077a0a4c1e117560ccc18b8683065e19fc1898311007a0acc04d87b30f56202482d81db18e205ac0a1814907660ebc26e83e3036a1c5442487d683b700f42048315062e0acc04d87ab0f2201543d9880906260c440dd81db189a05f41d783e31a26452c05c867317aa0af484c8d0a83b706ec01e8409062a0c5c159809b0f561e4402a9261030a112c22a92b10172496432041b7807a32b45ee8c25030606fc196809880bf04240db805f194a322c9b681db1799017e08481b7178207345d5805f18c2320c3d9880906622f3462f433199061ecc3f88109039a3184189831505620cc40e79193016d320e01e809b075a0262630cc830e264db465b87ad0cd620bc65a846d268d315e20c8c3b9e261212612cc3b231e32b25eecc61178232b25d7c03d28b12ea622584550c810cc601e83311932518c3c9c76728b10cc6189831526da1ecc3d687f1105e4d1c22182af054d0cb63d68cb1105e518a0e6c10917564ddc31d8711065a07340db805f03be32920e6c1cd1782463c19881df86260c4401e81de866331849308c3a80bf0c4c188803d036e017c64181df8566060c0ef432d86260c5401e84630c7a18241589108839b0c4c188803d195a0acc04d87b310120ecc0be816b189a498463841cb8126453c0c681cc836f00f46568c9505662f340ed809a80bf4db40bc856500be1ec49b8908f0882141a02fd18f17820ccc1968331065e10249b681790aca1ec43d6935f0fbe423c4178507299e134c3c9805f0fb21f240db812303ed04265d58c270212072c33694cd17ba33d466f8ba385624cea452c1c7016d1fbe00d802f04811fae060815a8f2b22942424109861e08e408487eb060e0c241b68317062a00f420480b7213e015403487950fde2e8a3f5c109061e08e401e82bd05960b3c5d4858d0fd6309418683f3175e0c4c4f84c25984a2ea25d7cbaf07093096188823713c12ea65d4863a975f1a445d647eb86260c543f58c9a975b07049164ba3861e326c5d781c082130c3c11c8d010126072c1898311007a2eb483582bd060e0c241348277046e0a0c5d189d9079204241a9806701712eb631d871118492ea61898c5684730b4c30a810da4ae45343318307061202dc08683db06da415a084c30f062209dc11b8353117e0434084823897472e8c5d68baf20fe2ea23f5c60f0fd60aa2643c6d726cd1fbe3f78c869a030c4c6805193857a0a82680c5a9050e18ec1838c57859e534a612c313062200f40bb80990f66202462b4c1d88ee47625d2c127235d072e5d59193184a464c0e58463174a53646804ba597562e9418792292486163460e94db82ee4ae2a6cd38b105e1fb464354d782ee472a8c9d1930cee018497c828520d60af405c92eb060553563948a42a327072c03083130166427c1eb82bd2326534e43089f0a327118c18983150c7e18ec30484550b1a464c154506b86260c5401e82b1013641ac1504d0f807a532c4424c2d886a4bca0e5cc2d0396343a982c41b22373c4ca314d0f9756309a616cbab185a4c14687860f00c20c4c18a909f057a446a62bc2b10765072e8c78bc106260c5403081cb0166427c15e860f05521fc43d9883526da315c0dd94d1a716319a62bd38b1915072e03080b3260a0c3c5d78c57039631eaa3cc18528f147b60b791eca7530d5c9d452d582ca4b524b2c46f12c95236156948ca87711dca1d54cf88d24d1a44ac4dd11294d662319358a98711b49bf5471856e530aa35c4d928e1514e01a9452a8d319d49b1525785a64e3290fc2b7243d16162049256881b10342c252eb879a4baaa1ac04328d1220e022946a8a5f11d429743c18782220a5bfc35916fd22062eb8880832f11940cb51d58eea44d230dc4612869167630d859c89931b6426445f58d7217d28c9c03d0fde1fc440b87b3083a4eb40ae9192a2370aa43f88835271633c264fc313062a183c1534a05948e28143ac8a48977b532c2404bab97562ef464f5067808a419a64fd11b193d2f1e8ea824297572eac5de803d08120c5c18a82b101361eac3c88057178d2eae15b8baa990f183c9db4bab9756118c5de8c8692470ac449154cd807a0c4c18a82b10c1e442604d906b054d321e01e830f06260c541888ba90562026c3d987f11012)) (q (ReplayFast.packedGroup 6 0x3962ab0c2b70c75554601e809b0f5e1e9c9f184991d0234dc0c9803d00b25544038555f886e181aaaec38510c2186431c4c239842308c350555b88aa14b2aacc46d1d4147462c691d0aa57183ca9541eba28600f40f59436a1a303ec1e190d08a171c4c28555578ba21802aaac15d07fd554e40b883127cd54d60958435011930ee61d841a83e354d404c41e788de00f40f1847f03ce07c43d15551822a497aaa7c7170d41553634984b4a5a7010c04492d30119532e2db94caaa9749cc37786b9048d0c2e1a982cd061652861e78662859b0b34a50485b863e216aaa4c6d70da61812a95c03d2a5553e618c831d048152861688352a813528c973c76726d94b0e0ac80c90d41460602792e70042019c8c0507fa29e3acc961907e866b0c64a7c41eb81361eb441787ab20be11bca50911d023b07aca044117822e04741be8334aa8f20743d5506b80d241aa93fc81524fd078e237882f105a20c43d6905f0f4e45f488e81e32575515e01e952128ad551639391b30ea61d545145543850a01145e04f2b830605ac79551e5830a4792a18c361286155062ae847c98ff31f463f8352aa7f11e43ce47a380ae1e8aa9ec6d50cc954ee26985029def05f40c18ef6a3cb03048f25457a8ae3a6294cc58d253154e601e9521203154de10c8103042954d63d69533905e4f9aa98c43f141954be80a84a11dbd54b6095808caa5711ec16482a38546026aa94c1b502b54ec69d88480aa4f21844af878aaa4b180c2db852eaa4700f4a90c46f184d431e09590c6aa3f11ac2ab8e6c8b5716ac3618242aa3b0b4439a8664a4734e2c74c490986fe05ac4849238aa371eb440a8878aa3309849d0510982c2069c8845517807a1494295849902ba31c283fc18d20fd54562358c46aa2700f499c551188da309aa87c21b18cd543622a8497230d542e3fd82f0a967156ca595201838e4802a84c37f1211541e2369502aa0b0184098929eaa070abc6134f8383123e0a9eec0bf27b954061e48860a9ff064c2944f679ece3b92647c18909ce323a067c0cf00e13d9e7f98f67268635ea8efd1df0f6553f62098223006153ee1b186e490b70c6407a460d8c1a136c3ce472d8e5a216c2b5545788da311a305c60b28ad53e61b28352a77f4fcc999526b807a343c442858d105e49ac12251e9a77e47a28bcc56f09c245e2a7bc37f273553d60e380b88cbb196c32e8600a9e71264a2853bf80264efa079c32501e553c636c86d50aa153be11780f2a33b467482e808ca9db0dfc53a54eb8ed20b7aa74c1bb2781539e6d98e191c2e4ff69fe9244a9cb44ec19586c30a5104c60228131036d4ff62ab93fca9c70f2c1fe54e187960b6a933c3e31ed149960d1914ea307058c93387cd8f9a460a907c555241d1fd683e87f524c9537e95b8ede89ab102440e84d50f3941de24f849b20ed53763c18400a9b31fec93254d3879e1d12a68c07100e604541349412a99b0ebc76150e9905e43a2865c88104a2047c86554cb857a1992a5ec5651f51525e3858388a8e7069c26e853ea89b058c933c37f065d1f5e02c8469007220bc41688310fae205440e87a728a2106c2d7926700e54f7606081d88b17088c2c542f187c2499214dc29b05e14d9e13585c08d0b121c342942ca6771ce438743b583f60ed407d93a8a4cb0b0415682ee819f033c3c8488f8bae17062bf92650b8121be437888ea66f214c4368880a63b4adc6d95315a67e529a92bc12f24ad4c0e16089d4a44f137491352f1818a00c2977c06124214b9e18c831d048d4b6e234846b1f314a1e2dd8f40a4d3183c327526199624766144827906a520fe0e8883f23b1495e19293dca45b16ec5c05223824e02fc0895183834e460a903c83523bf21ec7a051d9974a07628d4c55f22590f461e882da83a3011403081d123b120fe0228061235220fa7a0c60f1e8147668d48352a307058c8c15193839e525c0ad516589b245928c7c2c10ca145960b2850481531194054511385ae074c05c510987d215840fc424b84f6092a006d347001a20b284cc0c502b541fe273852ca0d717148624f8389ce055a3f5c4ed0fd53df698a845a9e830b043274f1382ee07e20e5c4e703953ace27392ee9aa3159c69cc3e503f1344e0bb817d1d5d342e0498061008a44c2680c23f25cd33d612190eb061933c614183250485337e0bb81831ec532de0d087eb033932b601e816d195a32d6848809e9963019c98e4cad89b205b42834ca98daa1b640e38552993710e44654c998896115431f4c9580d2477a647c1bb02ad322e0b581831e8109fe15b86750b520a1c6438243063209fa641c4630c7651343204c81830605f4759448b891612d263dc16b02fa34e2630c1bb10c6139c0c490a102ae007c0648c61070a21849034c71813e444c20c4c67807a05ac1bf9473013d318616781c50171317e26c84d31aa13176236846b20810a462ab85631b1909fe13f82cb059e2eb41f98291061909fe84f80b7060e019c0e2827e98a733e42508c4a861304ac8d7423985a622949ce86150cda198c11c83090d320fe43a14c4da97a4912623c03d184f4cdc2404c259f0615747bd4bdd8aae158c7be4bd59eee05fc75a4bcd80c2010c5e0c43501112ede2319286975f05e49114bab88c618e422a8524909311cc9d947d788d21f1e02c93308e2b19dc169861522e9) (q (ReplayFast.packedGroup 6 0x47c153401180e20044153812f08be0df42d991da86fb117c02885a7085212ac25986750ba60adc143921f1eaa0b1e6439292802300446f8807185c601c2152c4c124e106362d9811988be476a038c60f00b211cc01a82b128a61ecc3d587af0fe220743d393b7066216bc03886cf0b7e04643f182c706fa0a9208fc04910fd004685c818d094a00448bd82b11aa500469c3860f08e60b8c70b803900b2102c9a3882f105a20c440a881d0f4e514420d94bf298201cc24f86cf023e13549bd8010894b06343078059054e0334239840b1c16337c9af9115275a4ae43d587af0d6220743d38817066216bc42486cf0b7a1354421418d854e0adc0c6938709ea183c01c80cd08e6102c77293790f5a20543d0809928a2106c0b086b10912129441c883d10b2164c340857f09be4c54a5f4ee5a70e105409784371dca386a7aad4f9050e302a0c6c2b709ea0a9c0668473081606347818e0b222a4eb495c87ab0d62207419885af109216f4421c84328593b961438675066616a43038cf12559063620a812f031a382c0bb82b1086e29da6a9c03901361eb49bc4d45910a4d1495b42a7a1720a9a6a0c1cf1a774b648c9488b8cf246ea1ffc36929c90a9e4458e0b111604bc8fe8d3b1aa634fc6bd81710b7635046af8439054e0ffc15b8eb5025e0adc3228d7f07ca0ac458b8b27164a0c042e785c904860cec9f64d41825e55ea69dd1fd111604bc69d8f670662207c3d68d13275934ee02c91fd111604bc69d8d451a823b9419888230f52537a6a2d1dd1e9d34ee8fe888b1a763abc7728ee10662551c9b74d41a61e406269dd1fd111604bc69d930f1ecd34ee097957b1e9d222e69d888b2aee4e1c70d488b9a76222c6a0812f0cea4c726a0cdd91a77222c09791fd1a8234ec6a282b12aa93ad633b95789a7734eca214d41a70e35049a18eea9a834e1c2398eb5090220bc41887ad102a1e9c8be945101a25302445cd411eaa55da3ecc88b0fb13d567aa8d411b660164ab74f559bb235067aa9575025e55946a05575a6864e1c8fe8eea9eab55d49c3812f23fa3d54abdc43d12894c76694847300b24c746d987a50f4e046c9e888151062478c70b94512ace11fc2c684991c3e15543908baaaaf31c8431d531d80b24c72326d45b105e20d4416887b103a4a6c26084730816183c98f83af0c9a134426c8d2d0e4e347c0e78552aaef04bc6945575825e3552ab9d3471b0155c60978d74aadf4adc9a2938aaadb073c3f552f986c209ca97ac3af109652ca616c82f110904be97a812f185a4bd6142956d25f130b614280452ade4bd4616556f856e53e2ab6d237056e16cc89d8242aad7174c21a4cc186f6323a097c12f198155a6207804722612f363d68bcca5cf4b9ca3147d38fa64632ab3c5690905559688695638ece4e2aaaac46d184e00049c25551820e1332a9ccbed17d60d4aa92c04529f130b68fe8c2ca61711b42358e28a5e7058c6ee50f78d1a43da973c3af10593aa61fc8573043133d60b581831d51320e3948a2c979b20bca534ba5974a4c2a165c03d0f5a205404c841b08320574641412f850a10548b0812f25e60adc67a92e6825f0adc02294f925f20b3c1658bcd174a04bc2d48675190e0d4a973c415086945ee97394cea19b05c4a2141df8aca077a780c567203d059e0b3817102c23a92756c1791dc1396e5558ad30e9e2b520b3cf0102ce3ab26bbc691219934ee0bb817d1a752e160c181771cb503c625480c301e12bfe5c28b810bb22bfa222c46322f50a9e6bb85851a7d051e09e8bc68287050c0a3800b088a0a9a94cc057256d4a369948158a4570af41bd82a0a0630cec09c4989850609dc1a9428f92ee175c4c44145834a0a3c0a2405fa4564a3402f8eeb0b0a40c2915d299251a118c15882b7007a026c3d7881708361634915952b2079320e2c6849919054a6674b928d80be47f615b8cf49b0f11a423f4cf58cea0a1c2d48cf506653266182832d8676361a149c4630c763264aaa852a815f034420c405f815e017c1589538815f0cb402f82b1007a549494c803d015e548c66f809f0f5619d47f6905f08ea4b8c80d8615251902be1498675190e0a4c021812b010a015401e809b27c61eac24c905f10b645fc8fe82bd20d202bc2378fecaa4b51c419651698ad240025cdc6750c7618f4915830d060e185c84a8b9b0c01434689a90950431361e19c82e0865b017c158832d1b0e35d283bc61320ed41d61af8057215602b412790d09b0f00f48a187ab0f5e1e9c40b841b0b1a4f7c134881d0cea105421b95251fd934de0608cb5830a0562148c2911b0e15746c5432d8562548c02fc2b100be0cb474b4c2b869e0b82196c03d01364f8c3d78499102e106c2c6947118560cb47454c2b852619d464380430256021442d917f28d1017e02f8e969237157473643c3807a060c65a80bc80bf0ac402f8e8b2aa20cb6749803d01361ebc40b841b0b1a1eb441787b1211e19d472c856502f20cb4388956080bf0ac402f40bd8e2645a202fd5511d1600f404d8d3700be3a4c61587ad105e518c74a81bf1c9e05b49f1849b007a026c3d7881708361ac43d387ab20b61ecc3f8890928d60dfc0058007017a47e4153807112360f0c309858106be093c83a555189ea00f404d87ad2aa2558aaaec4631d66453c1e9955caac73a2c69b8e8126f2) (ReplayFast.packedGroup 6 0xadc0b040d783ce33e4237831b26924dc406b41e7983e306c6178be3081e117c9b8846d08d630cc9628c3082c30c7418c8161182e30bc5f1817925721634027824882c300e40b08c0303ce07c20b0c31b28124d2406bcbeb17ce068c0d687eb180d01260068c9119560ae49e2887912e20cdc1a2831b0092033408d813312e60ae49e28971023600e423380d71ac6306c02b93f723c652dc63e40d781ae046c01c8c2f08de015c0b087a3259a068c0fb40498092012c050884f161e313c6b18c36961f065c0c58c72909f01240258039063a0c645878197109e30ba587c039063a0c6460b884f88de069458782690481012618d831f109e02840248c1726924d440d181531765213e2b2803902ba2efc5d984d9109e12649a88c170092216c08a8bc5105e20c43e787a728d6001c9fd4bc58d3a1a64347869f299e308a5dfc31b063e062c60b9349034606b40ad84ed18a12ece2b28039183630dca519433009220bc08a881529e6216a4b8cbb508de25c45eb93d129462ee4417882d00921f3c82f80a1028a062c5df4971832e2ee401f8173063a0c6402592b30492063c2c68bbf0836069405d837f2786204a43cd3c5057221e460f8bc508de015c43f911d26921eec66187a7032e4adc620487f86360c7c0d181a5035a318c5d98cc490f30d0c1a293c5009a0244207806b226107de18d831f18e62ecc684416188de4fd207ac31d06324c32008c2852a4900366488cab001a00440978bd1081e024c0b08051226201546668bfd08d2014418c831f006a4dc40fb80f501ee04540ae925c83ef12bc67c4161999a3d5402c81611a8a2f9a0b0d3431895004600681f7195604bc43c887f02c200445ed8bcd1761058618d831f17ee311466a858519a21384a1e816080232ff49a1917b18a2313c23184e1002121fe5e28bf318824d0c65c4879801a07dc6558cbf063621fc7598bfd09ea04bc0b08bdb19aa25c463b416188c610242708bcd002231940b0917d222a1eb424c882f090a1f5e23185550ad214943908ce2802313d4008846926f21eb440a87d7293a21e25e6c12f228e2f2438a846917c215a45d7c2b11cd925c60b092e926f121fe5fe8cbf19f2004e9b687ad21d1003665581f7001a4534009887f1955047e232937c801b0c6c0068d531a2a004466a400d92e2068c0978337068a0c6c8a3811f00223194307800d02662ebc622400d88da42cc0068cd0823f0d0c1a08337068a31fc08f9147025e0cdc1a2831b026631645d7c11b12e70dfc4b949718166004c43f41f799560d041a2853103ee07645d78bcd217a3b948598971034e31f40088c649dcb34440088cd092e3451c0978337068a04cc4b8811b1dc92f360978c6b179a2ec48a3816109ba069c2af846b025e0b4c5e4840b0cda185433187270a7e21543d687cf0f42027414e832e979b2ff40b08bcd22f92ebe5d7811f025e2f44235946326e220b440e9028a28f04bc5ef801117912ebe0978bd1068a0d0429881d9217a518c41788310f9e1e9c5d78ee598b200446224bafa56e1d0402c8c6483ef32ac09781f719f2518c41788310f5a1e9c5d78ee51eaa42e45f392b700b22fda5d7ccab03ee33e4a31882f109a1eb40979147175e047c5d84bafa6da2ebc5e29193893248da8a3ccab03ee33e4a31882d103a11ac9b8902903164eea814cbf7002252fc60785b71ecf0b4c30a938c9eab04bc5e84ee5a21a4dbc5dc41f7825e0c6c18f8eb309ce222c0ad818f03462ff4625815d0abe00ec04c87b10fbe07dc08d8bd09acf00eca124d63831e222a6a9c4ed2325352e0309568976713b40ad4b8395620e5c54c4b818896056a445c4e70621210e01e82b1013e319c3d5800b20b651aa3f1c46325221c8c31d47c98b4a2eda006c165001919363d5936c888f111c80b44df8aee1e2a26acceb0d41130e811855b2051111e2ad9014854f0a9c08f812f0022355426184d50562111a26ac0111ec1130e0088dd8888f00d426f437d806a309a038c7c92192130a008c07106fa0044153812f09aa06340288473025e4d94223845f0b4e10a4ab984ab096620bc3d691470556485c33a828729f20b1a2dec2b1228d111e239936500a2102c097809317662ec4695856508be169c33a8429093212ac259860f252618e4388844709a249f226ac0112ae10df62de837d002204bc26a864d0fc6359c6b1938b02f220bc41687ad103a4e3a326c12f1a5e34ac2dd85650c99135609785bd0872004415386451a4e35ec02784d4907b1c4c1f2875e8b7b16f4153483982f24d1c41786dd8f5a1a06158809c8b7b04bc143804f0c8a19d415b85a9066633c412285ab044608842e8860111161bba1bec2a7009e04bc2de843906fa004432286810dba0aac25287e3295a359a3f1c47329ad1b762398c472aaa359a340c04f025e10e427a80cd0c8a348c69785bb0d020aac2528b810cee34cc2b4945b105e20d4416881510f61e6440e943b0bba470494d8b830002017436e883b08311a0669785bb0c8a0adc2528b248b7b04bc32285bd054d16fe2d293ee8b7b118c33a804f050e0adc90f85a90c2e091411085d12375137e2398c2686fb00441538645025e349c6af804f06fa10e46bd84d58b760adc25282b1164912968548587027a09121bec04f025e0a1c33a82b70b52557412282b12a1e352a008c01100e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2e22c4c25f0b121732249c12f00bd0d5e3bf85ed0dd9041e083813b0926173403d808104be00c2191c3710d721e0437740d386ae034c191469f8d9e15fc99b468f896e030492b80950d3e1a3c8568045239e2ec4075812706a64764110824700621b148b74bb1896e030485692a3096a1234a15469f8d0e5532347c69f0d1e12d2082cae715c61d445674103820604140594b09961240d42ab901c974f1d2c5014b0faa8a28b2584c5590aba40524efd03b202e158c81749db869a40c24b9c29913cd25c6903938a91cb1d8c32f488b80b211a4998848090b7138488c4847a13e0f5c059417582ea2f546ee417582ea388c0b88ef282eb05d40bc8db88ff30114423808a8fe7150422d47d58b66014c12247b588c61c849f8419183224ad235dc16d0131118602b949e87631aec3774343855e522a19bc7d50fe646aa18ed383297d0c3e23090c080eb0c6c18f81bb030a054a008c01100ea32fa17cd38b105e309c3f68203800a41f2077c46f215501d607782f9007a0ec403a858504060ac404d800d03c20c3c18e831903ce0adc124804f17722e9ca1b8c16840703bc1d882f900ea1614006831d06320adc1248239009e3164158803d08da102404d93e31cda1eac27b928480eb1ed407783b105f20ac417c87f9007a00343478337063a026c3d787ad0f4e20bc03a938b1a220adc5e3823904d24f7c617407585f200f404d87ad105e4e2c3d7800d0406118c3d393e309321a3c19b831d06360c6415b8bc724520d0c1348c5918fa01d41bf80d316111fe601e8bd70562118c04d87ad105e4e2c9148bde8f6b079c07743b181de163417c803d0836206c3da94c885f30c7418c81e7056e42e45d880390762303c9c58c49105e20c42c688150f4e090c124945104d2013ca3a807517ce2f8c06982f913c10ec600690b90632079c5d88039056e08e45f1846f28ea1204134882f24fe090a1a2c2b7050e16a41214343809e25c41d8885a81df03bc1a287f90b1a23941a183370b520a5c4458c0b1a1e336a3fcc31d0632013c4b8824904d20aac15d87f9176200f499c8bc88ff3003401c921928ea30845fb8ca12a2a49b43fc8cd500aa0af4a7a48e586860cdc2e9829711ca25c618e8319009e091a472c343066e174c14b831d06360c6402782410c5218cc4f089f1072e290225dc46721810d160778343066e0d142e982970976222e18e831900960aec12044bb897632ac157888a897712ec5d88bf104e248645fb47f985da1fdc3fc87fb0fda1e9c41a80730902002483148dda69a4b8a34cc2af2a550d1607783450d3112ee01c803f17710d1601e888b068a16a425d488b807a4ce466644bb86320aac1218269055e2f0c90c8ca0868b0abc65940ef808a03ba101c189111507de30a8463272103be008800d03ee30a4347869f06320c7c04980612262080c4678345097612d40c980ee868b1a3c34f812b0975080e04980612262452c228913309320d1446e81fd0406149c62948dd863222fc45380d318950d16095885a83ef0044006868f0d3e0c6418f81f7025603bc42d8193096907de85c8345007a07dc61e8c450d3b0abc99c434597e201245fb41f7807e471a0c3c9eb13be0e5c5154033830e4ad2008c05311ba1a740fb8033068602ac1a082d9081e0d1400888e517e107de5e8805703ed239615f806b117244c234ec8dd00a61a74472496593ce27741c589f891cb4aac05583430682079c4a2897105b232cc03e82bf117255a246ec96518511a76955869d068616cc91b894512e201f487185cd2ad2239446e85d511b12596029840f063a0c7c0498879006201544b28bd103ef07dc936826912e107de15581f692e30c7418c85b3048d25960088bfc90ff155ca4748798126352a427c82f105a1eb482f89648faf17343334407807a4ae404d815d2791053e22f85a70c7102c60a7819c801b003464883e105c6101c1a0833707f602c431689fe8f47015ca334407801a324420382e306820cdc1fd83e1137d101e2038699a1722ff2203c2af00190c4623493d083e30104052416187c2231a058c31b063201364ed89e5072e280a024c2bf2711004602682bb03ed0036648800d002230a40d28341068a04fc0ea831b06fe264a019c2b703ed00460248cab192200340198011016231ac1a0834506360c7c0a99329062102c606681a0806732ac0068c91009200441a0834506360c7c63584e702b6068c0ee803317fa44343d5905f185211bc05882c91a05035e158952a80670c7c18d84e702b6068c445815d012a118c30a90812732101c019866d08c6035c0b08be32572163491441618c2a07a43d5910d17f9035e34e86990d1e1a7c6118bf708de44546b384990fad00ce60f8bf3197200cc88640118636004406b8eb318d5035e18d831f17ce305c61b888b09ce05740ad81a3056202743d5905f21163112019d32d0f55004606b816100662ed46178be3184211a49a3882f0f5a522c1558010806707c467c846f294605e4417882d0f5a417c04c809d000200cc15580ad10fe07de18e83190b6609220f8c46f06362ec45f58be718062fcc04a94a32ad220b402a905f03ed058618d816108de07c45f58be71806528c4168bf720be016c0fbd2cd015a301c0d187ea83e350245eb81e7856e00420b0c69d0d321a3c34f8c2f17c645ec61140d781ae) (ReplayFast.packedGroup 6 0x8343c194210df610d4a0a857c8df741b4a0e43c5944627b43a885d30df6271c5338a8915820d842ec86a90dc62b5c443813d225e19141e249c785fe0e644e34b9f8daa0f3c19a4b9986d20cac343831925d60804439822119652df61b4813906d20cac3438b0705fe31b4110833507da04da583cacb06160c1c147823d14612c0e03d80b700d52b2e433830b05f624844d989d78bb228da490c3cb0dae098c19a486790ce0bec51f486782a227cc43389d71395075649081d4943f0f341f692b11b7d275e14c89d6942f083409d4867851e08f417f8b988b9f081c0728132861708dc1808a31051f44ec1b48319051e0c04142830b07da415c43385d3246e10fa185c28f050a4af2147c58d0ba644ec1b48319143e285c565840f00a62c54226828f0dae162412282ff026e1a9418585ce851f285c89d858d1596186c029941516061c2c17f828e960703940d0428f942e44ec2c68acb0c36014ca0a8151162a112c8d68159051d2b6e1e680b6959755ac5654aa781ca414a147cdbf051d285e50f858d02a20fb41008207142e1124225815715b62a9c5654ae195c22c0c6d3816f1b692c0e0b490f095c305f467a4adb86d208ac11d82ff0e161b5c19a82650d4a29b40184aa78b1a0fb42e98a7d025610f253ec36906320cac09c868720ba08846364a1787da163489d8369162a285c17f8aa714f92b2e50785db13552b2653285db15792a9e2e980e90256091411083350dae10ec57d4a7d86561a1c19a822118da04e2536c32b0d1a032a50bc58d0e160fb436b833504c60c1c11d826504424f6489d8b150ba60da44b48a1706561a2c2e44a1f8b1a005401382b70489285e50f843892d304ac21f4961921e176c479495596fa219e4338a0a92932b842eb8a6c928f2a7c5518751154d24869468152923f2b6c550839b14f91a9612f86a48fcf103c2e9843b128e219c4a4470b96062c1c5cc46a584ca32aa0a8c3c906d20c6464b8ac9070a1a440a891cf217519e628084ff142919c697c86a50fcd05464aa90d906d20f241c28d7715960fec64b8ac90d120cac12683190d222624385869512be21840a89421173e44ec6558267089214b43388663142e247a338c2ff0cf219c42c38bc6923f0da41fd8449014e0cac18c898905c644ec33185c912d2247a3f3c7e70dbd247e09d806d198a24844b086a5199a09d448f4ccd8a02385c0bb8f6a92d30fec4c485e725a604ea4aac36907920e146bb868906562b2c1fd870b10c22e7c86c82f504c20bec65584490c7d24864aa892112d21aa413a4cc591ea240448a89110d5e09d264bccc51285306e60d8bef02f6301260dc18302ee325a565c201040e2b2666683c9159246d41f54ac988a2306a52fccab08a246d479a4a5787920e1252aca5514ae2b2429d8ad494af14dc29a8aca94ab295c52a853314bd33361b483c9065633163448384998732fc4c284fb130132fe4c78a1909fa28aa50fd04d1781285e2e985c8933f285c4d9899f143e28fc07f836120e132e653d8a8309f629e2659c369065604cc3638c6c973f08845cf427d86d20c641a9827d13b6096412a8cab81d252d2632c25918c93286442933f2611318e269855718c5324688d924483c700d40f14c8d8c3a116a60dc44b183531fe15d8244987b016c61e91c098fb00f494a92cc98ef255c9c94c7380724a5c8a140f980b611d407c40ad88de0694056905f105a528a1b9c061016a021c044884702060dca635c1e9105a2212632c2550061131e98384c9098e12440ad47058e0a1cfa295c46309c21c84362852b09320574a6343af88120eba631c4a127a9166e339859a98b3024c8444b978aca4cf49a347378e6e0f5c2a745a5889a4dca2cdc59b25261c742d2863a8b3718f431f85a50b36553a5b3c40f08752d3e5a7838b16cd2c1634d868b09692c0e5cb8b030baa2c125cbc5db0bb22e5a629c37f1e8d306e1f58385018213c460d414588de0514a514c5188d2472a627d08b269a361a625c1c303924762047c035011e14ba622c61524f931061e683fc987b4cfc9f34be180b22f823ecc6bb02da50fa139c24f05ca09ca0d9c0ff03661f643714b4586320d9c1a94b3f87520e6c59f438d871a0e9c1cf8b44986f4b349a694a6980f069c6034bcd8ea62f325e1c463178530ce13d906a986307848d44bdd8aca2f72617c40b263d0d5e1b883568d6b030498940f580a603d2069c6b501a530a60e491789843018c9114333856e0cca60fc00d1919146628c918898370254976441f881e107a2eec5d30bb9305e382845a8fbb1f749d64c0f80b61ccc07cc6630cbe0af42db80f88a9b112c2a64c0b816a4e745d64c078e82157c0af811b25ad2fde0e4820e97e71eb48ab4bf180020014a234beb80c244ac94f4145905e051441647c98b361f225f3c481268a4aea5f1c2ab24492f86234936a97bf0aec31e4bdb92ae0b625ebc69b0d1612e25ead10f26112f4600b801f01112e861e583d7042d2e765028b9d17a21d4c5d04bd18e962dba5d0c75917412f363a5875116cd2f2681a8fd909423bba5e2c2f706da538a019c467006516062c0880097871c8494e4bbf87ca07ea067c037019d05163e7905f02892ee69ab9398976b00f420484d90f3a1eac35d41db83b6073c6a9806907a202da5d9c57123dd2ec601a809e8d8b118c9a045ed80c2)) (q (ReplayFast.packedGroup 6 0x5c22580a3209e1114710817d1de119e60ae83ff25662b822fec15d0cf232fa2e7c17d1c7d14d66a7816b1a5513fe0c1816f1b810c2e0a88b9f04fa0bd41a583cd07e20c2c939815d256244ec2e785490aa2526c34b85fd0a6a13fc0a0872b21b505060ae89f5197e050479a44ff89fe0e744f98757206917f64f5854f09d6436c2fe46978896153a2e7c15d2562173c9dd8f3c8b9f1114827868d0d2e1c942e789eb0bfb0e7451545cf8a6a14dc4fb839d149114d64cb89a1134a13f43a89034888b266c29a89a50a662662185c15d22760c6429486c30616088c8df8444861744ec05b812b061611122d2ce1902d63cda29ac5350a6e2882185c15d2276270c22b806b19550bd61b4808107f60cd4343832b02a2080410392b1041a0ff45cf913b06161a1c19582f5051f1c84294427d973e02040a8913b06d20f2c49094e307f60cd41068201040e1b6434394f106564ac416d827d051e0bd69dd89d084fb14a42d2877b0cbd099e158890884c30f2c1308334847f0da406e8a6c83ab2c244ef4175873629ea099c75115d904163a58ad481972b943a58ae68103099c36d808101ba03a40ea8175026608fc171913b06d201bc065822d047a08dc08280310df601ec09d90bb07da25ec03780dd01d20bec130827d173e0c2a082c8f5120217f435489212862094448540cb80de099c36d808101d20754909810502ea04cc11f82e302a244ec1b4831905ea173c43980cb079625ea065ca1b066a032ca768c6e90e70a1c041822716ce32aa2e7c07b234204ec1f685ce85eb01bc36d80dd01d20b8c1b482fd05ea0bfc11589b90bfa00c403d813b10e60fb419a48738d4a180421e45fd91ee23d453c890084cf020419480e902660da418c8a1f0da60b142f985fd0dde179c1fc88730276088450d807b05ea099a50fc1d502ea26324dccc8719fd173e1438cff1311032e50d833505623002040c369027204141b4832b0d1a032c36386bd0d0e04cc0ea90eb02ea08fc171913b063201b4041808100f604dc1f68a7d20ba08ac1268cc5056b01bc01841d5820a081c072819b023e0662082c13302a204140ea80832426250c07286c7056a4df45cc91ad17010756082921306d2173a082c15106d2041406e80e52562080453b81d4820b0da40828136934f04bc6d084931cf104161b4832b0d8e1af4344868d0d0e05d40a8913b063208341f68201040e0fe47c189892746055c3a18a1f209e475c15582ff14aa04148218e2b1dfa31347f24175847e05441b4831902ba0adc4dc8ac71596269c1958b9914c205d434386c707da262450f49a7958e05740a880dd25623acc0ac82010896269a565c15d24252b1e0ae9213158d09f61b4833504fa54641834ac7847e26e4565820d158e04ac21e8132958f05741ff8ae0937319d44dc4ab582ee05ac77f4a6186d20ffc1068136943f46b40a94a1b844209124e8c9d1030605ac63a49b9850e16a44dc49d1869e0d2c602816f2a71270e22484510a4d26e615b83690632321c4dc86010d7a2f1c939822110e526e615b8af4934f0da409b815d02a20da418c80dd217e287c60d8a61066904ce037823f05c6054489d813305fe0bec1808a1b128626e495e83f924e6269a4dcc30105f60bfc171906d23420d5c4d3c97b134e26e44e88a7913860e644f449d193960e644f949b993a20e644dc49a7934e0e644d44a9d849e50c24bdc977130225ec4c68a79849e4be41b086a9285d286e09986c70652286a530d2b1040232540ea4a1b86020bfc1b491a120da04e2302cab5157a1d5c55f444d889a556a29dca79153a0e6c56343ef8a765122099c319047e0fbc34386c30d7a1b1c19481330c0a286c1f6898914c20bd431d4a61856e0c1a50dd053242605d44bf4133847e05441b4860520a60ffc909820d026604bc1428bd103aa428456f43ef86d20fbc19583f924e618144a1820d025608041f680dd01d208fc0a8913b06320adc50d94ff088a1c6c271937719fe177a50dd237056e181419592b12426286c1108c9b04ee09146808261060d286e5cf83351a32343463c8c0d02da04121f7c36907de04ea302c2870c0e181411e8af4933728b450d853b13350fbe1b4832b14c205447598943047e44ec90983ef15bf2b2c4bf43ef86d22b7c14283ef0c0a2bd6490830695bf1bbc84a87810a510fbe1429549063208f4969860707de1bba565cacb25e6373a565c16b02ee3c2253ac6d30daa1e12530ca7514c12ae62d4860694c305444a1942106d20cac9098a1f12fd19c6530839b15462a1c3388a6294c329845398a810ce3093c3384ab3aa1a198a544cab3157e13ec55a4a6594ca3c240b78f7694d70dfc5354a7586d229d4142813a94eb08fc53a954919fd29de097813a94eb0da418c83ef06564b4c95e4a6b856229d2532c17b02c63cfa11fc5d3058a08fa486d2551219285e55f8a9b073629da4e3cae315be29aa0eac3cd03a908fe2e9913b047e48dc21a4867a06a387c1588cb886171b64a78828f94aa33f211fc15115962c1c17f88670616271c2e9828f047e2c1c17f866d094927b613285cc938f27b44e38a16946b29942ec8ab8942f2d642ec8af693db2bd42ec8b24938f0a644e946fb80f6285a1e2c4970e1e1a82147c15115962c1c17f886706160a3c2e9913b23422df407480e5048a08845cf8a35078a) (ReplayFast.packedGroup 6 0x20403c834707fa0fec103877f131501fe2e982c500fe0da40408079068e0fec103890880ff174c1b4808100f20d1c1fe83fb040e0d3c0a8913b0d8e08b4195812b058a01bc03f876f0ef60f14132843d12e90286274854e80ff174c1628abb138e2d9c3524079820a174c1628105027e03944cc823f0142020403c8107089e112403f8d01121101fe17a80a1027e08fc0728999020a020403c83cd04fa01fc581830a80ff028409f823f01ca2664082808100f2041c31381f280f3174c861807f00f2020c11388fb11fa00c2083c105027e03944cc80a1020e242209dc13b12922b6209dc13b14ce1754534413b8bb2176c56b4107827e03944cc8175020a174c05082f5079a0d2c13e8b9f02a2041c869813b16060da4363832b045a44ec1e2413b921e2334479410786d21b1c195823d0102041c2648175020a174c09f80e5133202844ba923527e2100409586050275041e082813f01ca266405081f3014204fc0728999020a0ca49ec89c70ba644ec1b48b15020e0cac34585cc820f05d408285d3027e08fc17a834b04fa2e7c040815122760da4338820d0df6041a194c96111b1041e19480e906d20c641e294fd005e04f40838ab28ce31e144b4840082eb028409f80e5133205d44c541f38ba608dc86989c682eb02048758105027e03944cc80a10ef61004312913b0ba60da40958297061617cc21f410586d2041436181f302ea04fc0728999014244ec29dc9810d5226320f9c7770ddd05d6040810503e605d409f80e51332028417a83cd173e05444c283b7836619c44be41f3841a1df42004175814204fc07289991319041689d8151173e0bd41e680a1027e03944cc8175047a07cc1db81051542296456e8ac115b22b3429b86af07fd04161db81f3027e03944cc80a105ea0f345cf8151227623d429d89470d1a21cc0828ad091eb1a9c3588ac490cf25f40d9898d0ce30ffc4c8453b876e05445cf82f5014204fc072817503e6020409d853b0ce11a363468aec8ce304fc0728999227607cc29481750556028417a8369022a0c8409b83f10ce11a364c18ad307fe2ba2338cf3b1c3e3bbc81a80bb00764abc8fa413b827e03944cc913b0a52028417a836902760fc466190348a7704ac2008785045626641e683c10a76154433990368be7117c8f9453b869644ecaa88549078a01ec4bf43c18a62554452a43b783e60da40ba823d027e03944cc80a105ea0f341a58b9f02a244ec18c86bd065608ac11786ef226e1dfc162813b0782554452a83b687830f341a585490aa20f14a0f807b0d361244a1c8602876f14a481783b7078a01ec54443b791fe24120f9c13f01ca266405080810992262a0bac13f01ca2664050827d010205440f9858d076e05d4264863a82eb44ec29d83c10a5205d42f984fb1bce29ac78745f3954a0a6454143b7855a0eda1ffc7510d190ede050813f01ca26644bc439b931e26443a5898c83e704fc072899901420bd45cf815122760da448f853b0d8e0cac0f9820d07e253fc0ba9273073623d4099886683e7054411b80a1027e03944cc81f3142e17cc16241f38102100489d8151014204fc07289990a760bd41e683b704fa2e7c35781f287372a8c574839b150107ce3a483c103e619c45748a6f07fe2a0a338c7490ce225045298a850a6e29fc53d494187360b9453143c1950e2a2c1cd8a7283e707cc1e08a8707362a2a357c6a90d5e2ba21e0c1f307822a8c1cd8ae887831b7c1ff888714c629c489783c083e72a0c5428a81128207cc36f4999840e33ea072caa701c909ce1b0827287ff0b9454e40e581ca266410690b307fd266607290b3265d265e1b0940481cb039458092b281cb02845cf808101ca1004103913b13021004103820d131e49cc4c288f589f640d4439c7570e9a2baa072c0a1027e0c6417a834b226e039447a8997047e42fc22480e510e625fa4cbc36906320bd41a591370275260e5698a5d0a6e2bb20baca9f02ea2b4a4baca35157924264c3898d0bb625da47ac36906320bd41a59137026d21ce025809100f6242401840e581ca066a09fc2f5079a05441b4813f08aa21ca09fc2f5079a05441b4813f089621ce4398156827f0da409f8873840e341a147c5d30b9a2bea09fc081051e04fc264c20d29b904fe0a882f5079a054c9d180a1173e04fc2648a54836726144ba8537132104fe0a882f5079a054c95893a3027e13240d9468d8dbe11360f983c086172b2455b41b386d20cac36386bd0d4643ac05082f5079a0edc09b81e1036608bc32041b3931a26144c18975131e25dc3ab836103650a3e0a882f5079a0da4958832b0d8e43ac31c40a185ea0f340a8836902ba0a3c10680a1256204da050d13b01020a3c10684010f061df4185844d02ba012c050444da2760204147820d08021e0c3be830b05ea11341b4823d227605440408b9f051e083420087830efa0c2c048878105ea0d2c115822f10e61bec1e28136889b057423292b528390c2e0ae8dbf089a492c11e84630c7d0a3e0ae82f5079a02040a8913b0616100434692b111ea0a3c6df497b889e115c293490b98623daa484c22b01410f1619480dd01d20c6465594fd08a2114ca4d83c491eb1a34233815d217d21ce9ec860714c91a36997830b82ba0bd41e68b9f02a244ec1b4830b065643ac1ff868d0bfa19e40a981572746))) (q (q (ReplayFast.packedGroup 6 0x8ec01844479862111a4d4c33d224d269616493e893472e0c1c583a31549142e2b1850a9333266496549a18b52386a4cfc0392609266e9a6938a8e771cec9934999863e03242ef499786760cac44141b9837242624c9c5a90b66247c022843e930b49146dd498388d65502481c90302ee05ec0b98db4930321f4869865e92f71b5c3698afe92eb1ddc29d4969aa5e3f224b0c4e90bbd252627585de928f3e4415f8e7a92830acc7d8491f8c4a283248bd18b122b0d1c2e6895692230abc639490f827a48d412349098e7a198a483c36d06024292139c5db04e524163bd836505f6538a481cc811b5206046ed4901855e3b0247fc289008a02348398369048123f604a806325e123ee1e683cb016d1b9635486e491f30f2c17b840291eb0f241fe414d829a0e1a479c36d05fa0ff2103c20722d523c61b682fd07f51ae61b283fa86af1ae41ab48cda7e60272456d2df0171226e7b08567203922461b283fc824b049400f42638dae098c1a945ef8bde10d243ec65f04c6198a43ac45f0b6618f2436c45f0845219e2c485cd082600c242fc6150cd2197a3fac3e3055a1fd233ec6730e2e18e22ccc3e102ee524a2cac5950cfa16623c1d16104ae4f1a3bfc7830efd217607194629083185423193e122de46fc62c445788ae3162415c46f1c8d20a65c58b8d0eb22d8a2dfcbc30ce616fa40cca2b14521d644fd47898cae1e223f3d09b295e50522dfc5bf26b1089e24c82268f9321d460e47c5894e46fc7be47b7905e0aac165479f97262e543ac8b688f2f46fc25391872731077619e833903b908261048ea68f071e0c58e874b16351e0e3a9874f16691dfe59c8b1f0eb22cda22bc4e308ae1f222dac5b518891cb61b2836d048d1bee1558c268def17c404446e38e2e1c748b746e18d860caa36fc0bb09b2128492288131032416c3e2908f23d51b1e1a38339052d192e129864b10f9140e26885028d5f155c2699374862748bc3df887b0c1e0b2423d83130c9d1a964428343905e1eb41a1468d8256484233cc5571139147e30a851e8ce300f415895208c7f0ac499c4605893211f2295c56d0a5517f642381d888fb466c23e45cfa3be51622d2c19d1b7e25fa2cbc6c1091a12e22b5c58d2495147602b93df0f6e420a09bc39113cd0406080813680ef147428a852300ed1466256851884070abc10194588a9310f4503451f8cd645d2287c51f0a1d0fbe35483ef10821b8a29dc3710dd90ec61b88781076114a61e7918a8707034c86a8afc86b71af41ad4111829a0e0a085c11102151406080801e89fb1c14877863e85034cfc2154087810e0194031919c810f021c044828120b913ee237846d1b45089e2c68226896b146c25a44738c1e11cc415445983d21eaa20ec43d14190f1e3d3858d093253421e2c20501650c4e01c922f0f721eec40a87a70626106a1dfc01119910ede2b781c722a90d8644d91428653015c1649396861700d4185809a8627175c9ef430ba372470a17ac86d1052165a15ac01119d509f6477875311cd0966237837c84ab26d44d885d5135d09364f1838b13e908fe5148a2b0e9628b211ac9d7147d089e01e879708390806387916e83e70f2c17d840283631d2c4e74175879e1d0a0a9c707210d054634984b881d301140744141879a0f2c2f6410788de2f9a082c45708a200c2074c2791435039602291a1011103767568eae81031d5c4c64079889e11643204029841a1e0c201401f81020da403c834707f608341008207003e03940148279027100a689d852904aa096406680e901ba041408385fd056a112485f80291c2e05ac52f410780de3194a4d890111e2245448389030d5e13ec07f93fe820b09ec16240e580f2007c12d825504b20da4040834707f6081c100820d07fa054489d90eb0ed21ddc3bd823704f209ec11a80dd01ca01bc63283c10fce041a072c34707f6080410392b1041a039403fc40f1935007e1b4808100f2054489d807f003e43ac07480dd068e0fec1008207256208841fe877b0eee1da410688e301ca0994082915b02564ac4aa885a5061e10dc57f899e820b14c4aa8844481cb526401880910a9223b44bd88ad0a6e3cf200fc07f06d2020403c834707fa054400f877f01ca0e744f840e586d2020403c8347003e0ff43bf8a40803f0544072801f13ea05444f9807f02a204144d4413f8dee14dc1e3872c820b0da40408079068e0fec106815113d60544040836900f20d1c1fe83fb03c2080428089930e92265c448885f0ad614dc1b4808100f20d1c1fe815113ee1dbc4f8401f80fe0e741b4808100f20d1c1fd820d14560da40408079068e0fec10089a300fe039418983bf136e0544040836900f20d1c1fd8201040e083489d8529003e4ac40a0401f82a202041b48079068e0fec1008207041a44ec29481e107fa093419586a30d8e19e427e874902a6055c00b801f089602cc0518a33148a176c37086cb02ea0d84443879f0362173c6ce40e5a276286403f815122760e744f4407f86d2020403c834707f6081c89d898106d2020403c834707f6081c106810501ca01fc1fe820102a204fc3b7898a82eb1b7c42e856a827f26144c687110d5e0eda082c0e500fe020403c81510209041e47c8901122e241c48886a907fd04161b4834707f608041fe8207041a44ec4c78769130a14ec43340e586d2) (ReplayFast.packedGroup 6 0xb8c01488e70eba01fc17f88bf06321b0c50f86770f190bfe06988c711ce0d743ae80290d56224c3cd83bd071622bc461814d074222aa0f6c37f1e15043e471835900fe07b41b1802908261dcc3b284bd070e17941ff80d300521144208810f029a085c2a782ff209e239c47788af119e1324469410f805e006c011802d2932239c47788c3021e22fc22686aa87ff034c0148b01042e08dc0a6802f0036008c016949911ce23bc461810f11b6237c35385d507fd0e1e01483630036008c1c38b01010a27421c3c3870fdd13261ae83ee870f18b4014435981a60d64463838711ad0d6601486b7096907b61ac81ed096b0e3c46b41ed80fe07b401488e30ee6239a0f6c359096a01fc0f68c1f0052132445b8359096a01fc0f68c1f01a61b6c0148a1f0c5a1e32264c4c9190a1b8a264c2af17de1b8a25ac6db096907b6014836301a607d458088d7118e00a40f688bf115e05341c588c286b300a435b835911ce235c03f80d30eba231a1acc36306b200a436188be86b300a40d086b711ce03343a486a306b112f606988c6896b034c014896d126d0e3e06988c700521d544b688ee870f1d74473436380521144016931706c6034c0148215070e230c463838f11550d8e6df88aa81a700a429b8029056a034c3608a1f11de24ec1b188d6878b00a4207841109690d8e014840f082212d406942ff81ce0bfa069c0d3119d0bfe360840f0822148c25e4273a19221a2069c3c50052034c403827311c50bee35b88e684e7191401486fd0daa09a42098411056a195c35088df0d7e1adc36185d911b6239c45f888110de2dfa069c8ef11c600a4312877b1276235c4ad88e7078a103c46d88cb0bb6034c45d82730c96237c2f1843484e7034c45d895b11ce0f1446d85db10e221ac3f4888704e60d8c45b88a705fe1322069c77b12b6239c1e288db0bb61aa401482fb0796241449a88bf114e034c3fe94fa927701fc014875111ce238c41f85f711951dee01485378ef6238a087c10f0a6d0f1645983c511c600a4180877b119617ec33d43c5916600a420988e30bca1dec87c8a1900fe239c87a88ef29061d4487e83c511ad043e2988533021e234a49ac20d20f124c601e92fe8a6f14dc45748eb85820b2473340298052238a267c33d069a0a5a1acc359282e1aaa087c411021e133a0fac02f0036008c01681f4805300a44e341f5918e52640fa88a6805323ac3398028925b104c12782511176414446f467d8c3219f23c1c12f0f0524ae15694f688e7102c23941538daa054a483c467223d216e1d38b3e8dcb00f420d436386c61b92421c45f26b90b5616a8c32907f1adc4ba4807879e53aa014c7110051074e184883e83a3074c0e846bd88ea303a306c477244d01a603491808bf315b442d45ef82d6210a229c46d2acd0f3623b860c868305ec6a842fd8562319a100c1e7248500a603f8341005200bc00d8023005a239c3ab9498805324ac10088e305fa0dbc2bd845305fe429401483cd100d114e47182fd1196500c017840f0bde27da17ec8cb11c624ac100840f0036008c17e890714590d062fc88e2864706bc7824201840224aa17ec32311dd0806229832305fa0d041e783c9040224c435e839712590bf617e845306e20ff217ec453126a0bf452f493588a649cc4ae492b9256231a229c92b118e01fc4738757064600bc00d8023005a526403f8757126a0574228802d040a0554477839d08a6230a49ac9b9041622aa25fc3c91121114e1e7905486470c8c4758a1700fd0806229845106960f241004323a4e601fc2fc893b126a00bc00d8323129a12fc123493b92c61d344ac45f9926a0dc4017801b0bf124d6495893b14c224d2495c92b11d527d62fb94ae925727d451a9273125527d651a895b94c2232a2fcc5f92a9524de4ad893692db1b5437e82b522dd24ae1d1892a92bb00bc00d89f50491256e4b6895d0ea6256a4b6c75d0eaa25b2530c40f0bee10d251aca3500fd297e017801b06e2552a52ec3cb294129661e582d8870703ec1c143c580460f12529d4d9106929261bf8f16896b1b0425a4947928e0b241608e62946b1d644734a33802232f2516c085086d288619d90b4943f1b5437e916e9433114c0f9c90706da07cc3334a178e96239a2ecc5d9116527de00d824493eb17d412049f39fce0b2473c49e9835a4b1a03fc07f2001277e15789de93af130496c407f80fe387c2078fd913ae05dc628901c91f30db447c49dfa4a241922ecc5d911cd201e228949b0aa5058602d8c7c822300d4873407f88924df4088807f1ed205847d8411182223ec4224937c822301fc4ef8f5f08d2238c171844900361204416905f080248cc73088071aae07c48a480a3118e18b408888eb0722230a403c07f13be3d7c234840f1eae120441887a70072222c02c80731f0209a440349e38dae0d2c1a786d52271277e171807f02c310040b049d780fe3dca4dbc1e91059201e017801b0b5231fa047c807011e175c95c49b588ea472a03fc9b7136a3ec4207801b004601fc1428bc0936f26d47d884530892487a4dac449081e006c4db9145218226d24dbc9b71c3d27462078437119526de80e9001136e273e1599512938f232c2078434937300bc00d8023005a526236fc169007e1b7a4dac4b7136926de2078fd8936b2f2446749b1812613ac64649af8456)) (q (ReplayFast.packedGroup 6 0x387441a87fb105a024c234804f126a01848f68937039e55b406085ed006208841e8493785e2370249ac101299e387441a87fb05e23482496c531299e20d43fd82731bf20a9c1788dde9253024c0fb49059c5a4aac6fc48fd823638f247cc7cf0fda050a47bc615249109ce01c8273243123be2b4903e91cf0f841f28fb091c739d49558e9691bf1d3c52148db828223c246bc5690abe4122469c2d90cc9233e22b896f03d1232e36786d10855231e30987a09007016401c8be1297e01cc865841a862b102c01c8be128a20c5440194489187005c99548bf90621e9c02c803924ee20bc4168815103a106c8e8842e8e2b185438a8d9d03d230dc4168e211b0e15ac2b48e248e2b3d9c2db81f50ad2157c71287151c4122ee39588a6916f4b8c6c448b38202533c416881d0aca185420a8437140e15dc2be87330cd6197c2db94bf1a5122be2be840107c22d7a455c8f915b6100a453d3e10ef7421c22d458188361064358849b0b0104060808f5a884b011c14283a082031dec08088a7084a04bc9608f6f1cb230f47b843a188ba0adc91b85b3094e4d5c320871b0741229e3bd92ab084913c62b1942482033d3436c81010ef60abc99c803b09e248dc25780491c6913c61579339055e11a424088cd105a417c41787ed055e2fc45c241019e9a040436c877b055e13c499c803b257e3ac2278c2af2672000401d8eb108d2003422f886b0c2a48dc2d9848d09662214466882d103a10bc2db858b1ed605b478284f119261a82449c1831199006e00d89ae910f006c47e4877803626c2287c01b0a1d21c600d920c8a03006c280410b8036042a437c01b195521ae00d8c5890d3006c96247f380361fca0fbc01b03ed212600d8d0a8397006c0e5480780362eda3fec01b22611cae00d872a8fdf006c9c847e980364e823e2c01b2649195600d865488b7006c22d40db8036036a1ffc01b209500c600d803082031b643bd83ff1aaa3d3495582af08d2309c2408001105e20b440e842f020216ec7b841018fda1eb41018f7e81d7006c02384330b5a0a343e28bd928be41cc00e941b01d60da408047e58e6615da3e2c43320cd1e6e41694628f232f747bc47898f120aaca894789859630b23bdcf510eca1b623b9c055234247042c6881f102a1b923b2c2b12a251d5615b85a9066646b49bb93168e3f0ab4160860f10ed1c6665084a905491c3614282b7008a16a41a28cf1024e4812371c285025e0adc33a85a928d20c1c074906e8db707a42b1882d1b0d1b6685c8dd88d7f185463546bd9b7e46f2355c5890ccd1aa6269847c82970afc0a5467d93364b8a2a5c2c3272d052e1bf84dd035e4a943dc87cf0fda152c0a5464b87c62c6230bcc2f0f71178e927882c8bc348cc9a694628bb30ab4417882d0fda417c83e80092105168e44f882c8ad7185433586bc8a97002c1504537a9861c4c2b1947a8a4f48248fc45198e1a0e22264c4d30aae141a212c3ff1aa9108e339924a80ef006c8f0845d0126109421185a300ee14643e2447398ee217a19bc60f09b20dfc19b8472897b1b5ca9e44b58c2a19d47b393e10b860fba203ce5d0aba39821ffc06d07fe55ec20383ff00da0f161e291fc88af016482f881d27f2532ca5f44518e6626021ffc3ff1ea1113697b88ac87ff11341ff840705c6104c7ad43bd877a0cca226c4070893119c9be441388d22ef49d8888511160c7490c857f0d6220c412887a70fca0d7ca60441189c2152a207cbbd27621ac42e044079e9a3d6c85c8407006a3762203c4692a0637621ffc03500723752139c469110a2ef49d8831d105a20c4358857f04a220743d385930b822124a60886501fa09ca1f7c01b0c2a024c231845724c50f1615b845f0b66476c1438b9a824f049c00f43bd8cd218541a282d3056e0a1c33183050dfa1da486d43a1848a090c11186c90d410e5600d80c100a200c218bc18525610c5618a83170f21096e12d85e121a50a4e390846305260aaca8b8407071f11542b543878c2e49f458243638e9e1d4c522400380b611d496a800325910d76231907e86b347142294355a56247fc2788a5684cb27c44c5839513c1097e00d825f04ca00c218dcaff213a4f6218cc01b2316305c3a142ff9462176c51f42fba7b2434c57f427d8f121e3a13ac2bd271108260bc89e883eb11a46c3933f085d053601c810681a7518c1d7882c814b00fc5de407f84ae1982017c33d232d00b619f834b07f900a62d4867c80470acc6ff401b91c6256c011801b1195008e1e2802c8037238c2078435086e01b42fd85d3097a239c467807f11661aa400d892d05d209d200dc02911c60ad450f86c316f600b4017840f086a006c0118437290e082425e8929074223da03fc4bd005e09f403f402f805200b43bc88e2805b034c463802f0036008c0169499014a00a41c7875d05f50296052802905fe148c4678413082201fc38f871903ea22fc1aa838b11860c6c0a689670d4222bc47786d90da6234c1f788e685ff02940148451089222ac29386c1096a01fc0fa83a1117d07d601480a50e321c7c069841308220c64350833f0dc20bfc0fa83590a46086464943599386064c64942ff88a2112458090f2821f1bf435b9230814b00a400d8449021e029431688e2821f00a408782ff0d6e12d403f877311c50bfe017802d0036008ca4c80d3118e) (q (ReplayFast.packedGroup 6 0x4d5c211840e8b03125c3708533802e5042282d0b90a0a387227bc039102a135ca28858109ee1e82282c101050204fc4ac827f217211a4442882f106a20b443d881d2766130430981c70a0a37920a2c6190289141630782c1185e194426887270aa50a0609f90b91c3642e49c38e1c827f004408090b9027e0a042a692a1025e01842fb921103fa386485c8e1d217222146f290b908d220d443d840f9c3e1ca4307918e83fb15cc339831103fa452a140d0b9050214cc2a64281a1720a04496840f051a0c24a31882f102a25644c28904881f134c2ab90b9081e38b2140d0b91a6234ac2ab8504827f040485c8971027e0a04299d2a11c310a0685c84691a6234b42dd912127161304140413f92e2174c08090b90a9a04bc4ba89ad0a6213d40808a370cf61d242b98721144a28ec3b78a3d0a6604fc50e930713391dbe3a3876f13de0e444fe4971820242e4234899b135e4a840978e291bd216ec4b849afa17211a46988d2d0b764e2c9c2883500aa21eca7a82bd24d126b62dd8e1c933742e4205893692eb018409880450b0e172409e90a90d16091c184832a90cf097c433429b85360bca4b7ce2b03ee389226bc4d7118d25b66fa856b1bf516d622f80111802366c70c809310d64a8443485b509a204046e4940b0aca05943024937926e38724b3cd31025e368a208d1530822068c2608bd52115258e15988cc92bb05e45cb495b8e364d5222bc0592172417c22b908b24a61ffc0d18f831b85034e0698e2492b342e42058937a5ce385a36dc56b0db634ca46ed05f20e9233e1d189dc910300f4a81479ba74a1e6a415c7170f0d021e0308086900b1eb43f682028e3f108c70f4087908e021a368c6c9097119be85c8e1c8c2742e470c45fba172366a2fbd0b91c35170e2b4882a8a9b42e4694407780ee153421e45ad831e11946e545a3a99a3b1a2a6d1e10b3a16b43cb84288a0716ec38f442b832a4aca19bc16913150c762b281008337168ca3140a39d724aac76240418082119c0cd80a2862b46845e043118e4229d42df42f59026491214ac66b1f61094630a866d03d1076e2348481105e20d441693b1102a1fec40e8001082e49d417941d1825653bc8e640f381e64c8a0d5c61d11761c942e1931a83534a7c14a8308828b13ac22d411982de0cda075c251063902b620088e713f1001e85c80ad000e03ac70d4007815a040449681452172386ca67800703b620b2003d4cf000e04bc6cd40079342001c6cd805d105a20744178469001a06a400081190b6e10ac3688df1102a102c70c8bfb2796184c2c0411985aa0a343348c870c2a04620d4c28d05aa19a4643861508d2003421785b70233255c5d240079b36001c02ecdf1062236ca003c8370fc220b440e882f0fda1f3c036856502320024000800700ba06a46ef82ad28da51ac0d18dc30bda48acab641a9819a20dc3f0882f102a20143e785650832379424f82ad07c205eca3581fb1b924ea48ca956c82330a3416a8669190e1854234800d085a10bc26085b70c02217c08781d10e6618e42be854c815b040449690b908d2046402d80ad1a5e533c9a49351186e20b441881a31b9e389c40e87a709da4ecc95b84c10a0636e2056d0b91a52040449694cf105a207408c94bf2692068c0a290b9015a16b420a85650c8a06a42bb82f5144d06a6234881d27661304a5f85f7119d02b602d856508d202b40d48d231a3e0c44a678c4f186e347441681a31a5a1fac40e84ed13ae10b20d4c05b0aca11a4a679349186e20bc4168831034606a40d5881520be20743d39069276652fc95b825309821b4418a8dc31bea36b427685038aa6257c3f541db8c2a19a40f44119925a051485c86450202140c6978059299e20c43d392b71b72076c08c8df68a0704044968503299d17de2d684150c8a19bc2be82f5940e288c2fb85fb0afe28a44d686a705ea2202281d0b91b3620bc4268101125a15940a288dd012618543349237029e49f424c87110a0523760a290b9125a23744598d2291bb051485c8101125a19140ed8df084c349f48b9814e80c7008403182610481200e22a895f0ccd1876275861d08b5076ea6788310f4e20b440e882f102a159402c880300725144a5f841b00e6127c9b3414583b611a408090b9028a24dc7118e2d1b4223749a3493788d2040495583c51c2e4d1c416905f1b364b8c9198dea828b076c85c81011c2e366c0a288dd299d051602d85651bf20c44a678c4f186e05146dd882d034638a46e8881d0fd613b44eb9308920b24146984119934204620edc101125a076c85c8e1d054e24dc2698565081f103ca2d49379bd224d4a67492da172385a282d45b09a6103e617882e87a300e43414251807211a490c8251081d076e85c84690816040470b83d10a0a076c7168d2f268e183c417933527ae373a0edc1010aca11a495592371a6212641539347105e21348b281db1a3d14161e881012172385c2b28093001a0164a67882f106221343d392b7125a0a9c23494cf105a20749d984c1106a1fec417884d0aca48dc24c916502f614142688d41126d25360e784ed1a7524b66088dbb246e126425584b322ca4a4c6e884ed24f90f4608090b91c2e159449683d11bf20a9c6ef893ba8b624d6a85883487a342e470b8e1d054e040470e94cf106a1fec18883d105e236aa1e8c101299e) (ReplayFast.packedGroup 6 0x1e003867d0149001e85c8d9b000e03ac85c803f024504fe25892fa8247001c85c80eb08d2120441a87fb1c3a0bc46f240a5800e19ba01fc1e1054e3872006c7490af5001e00380eb03c200fc85c8463001a2684914861311ce100446281f700b627fc3348c371c4d00362e9803f00b6001c23180eb03c2003485c8469186e048c33692c12452190c2d885a10e3604fc60480a5237e177c38c8db6827f07dc21a894a824703ac01f805b186e42e409180491bd102962c685b3014a37d2091c0eb03c200fc003841103ee239c02ec401118900fe0038463217200fc4d0922901d60784309840111ce003402e8165024604fc2af81a7039e07e43ef88330909073e0b1813e82cb368433489fe827f118c43584e71b9e2fb4941412398124a0c713405d88c613840fb886b1b4219a4470403f800e118c07581e1001a42e4234805d0cda4b0415b92290c861ed42c685b10b421c6c4208be51b2a36942ef91bf22be15a4417882d1876205440e8001007e105c2168d9109320a9202ec0eb000e017485c812302be04fc6cd8469090220bc3e780eb21720594a268dc082cb03ac2348481105e1f3ca26800708c621ac268840b08d21204416879d0c2220bc13784e309ca03ac2af881d1196209441a87fb019a13d40f0800d21722fa45f685df22e2184c6e18dd30f8e0fa468f8061071210041568c6903b60af414f80b916a6068c35886850a79057e30a8463012a139c22d413f88c613d40f0800d1b3e37a4604809310d6139427184e70bbe3734309896f0ad20fa41c4840106fe058c54c851116a1048e23184e110d6366a02ec469090220bc3e790b901d6001c02e84630816048c2fd886b09ce513485c8dc8824720d43fd882f0f9e20b423184f503c200346cf8db71bd23024049886b09a2139427184e70f3a177c6e6861302be25bc8c6829d053e31a202ec46303c213840fb886910d6364c6c8815f033222a2003c05d00b603ac0f08007270a19bc02e805b01d642e4091813f1bce30dc710856b1c4a178c8af413f8246017402d80eb217219b438a412380ba16d40758469268e20b4128805da172366c85c8e1701d6078400390b900ba4e1c70e80eb03c2001c2349347105a20742d785b70ba601b42b285490aee15f439980fb8c2a19ac32f405d81d6078485c805d01f60a9c4b340fba172379407581e1000e03ac2349347106a21ec85c92871c3901760758469268e20bc42680930c2a0f9c85c9577217237c407581e1000e42e402e8de503c215dc2e984350aca2dcc33588ae80bb03ac0f090b91166379402e80eb03c2001c0758469268e20bc40a81f5009e20b440e88cb106e1f8441a87fb1062159485c840b01f6184409140fb89ae03343f6884d17f6073c6e4816522ca4cd424d813f10a61f2c1f080fa839f018404981cf018255b42f6803106f60af4156821b0541017630a80eb08d24d1c417884d012601741f3d27d246e134424c817b2989017607590b900b90a6e39c88968247087c2dc858f081903ee0fc81fb01f6048a137c4db118d07d62c8849f082d04fe13783e7053503ae207813f007203ac1718412827f07d4207841501d604fc08090b90c2a19b4231921f2452268421a854d04020a144bd41f583ea03ac09f81012172185433684f71a56115c36d8d2c89ef19b430a93e10401115e0fa813f01d619b430a90b909ee34aa207c1f50bc2103c03680eb056a04fc08090b92582185433682b708c61ed490f92290c8637ec21c85b10b421c6c4a588a71bea115c41689828bc307d4075813f217211a496086150cda37cc2f0896d0ac607a49dc45e18c2a13de4db9462881f03ac09f810121724b045fa92c10402348a0fad0b9020204fc07582b70472366a075d0b91bca012427b85e103ea04fc20784630c2a004432290b90ba616742d486690c721c6c391884101d63652207d0b90bc2103a309c4630cd623da2fbd1e100a650542c593548bc316d40fa845d00a604fc85c84f700da366c6008bfd012601da27bc13f020242e46cd8c0117fa541469441f583ea42e409f8e171bca178c85c846926fe518c70f856b1c3109869f2871d117507d62f085d321720984008813f0c8a0404234840b1c2e366c6008bfb1be22ffca828d2903ea4dfca318d871c32387c27b9201103e50a22f0d0b904c2103e008813f0202386c6cd8c011be254144458d2884c3098409f840f2172385c6f285e10c2a19a491b8e19029e15ac90d873901f10986207813f217200442ce8d9b18021854334923701260982207c40f00da55ea207c40f0b6b42e40248de4881f42e409f8101081e42e4080813f002211a444291990c2a117c4a285b3246e10f424c85b50e2218e433587131b4a3054a8245b58b6a14162ab953a881f3014601840e83eb00e402c8469081620bc418881509ae13dc3d39451083607d4039849f09361a7a207cd9d2a0a34aa181c4a7246d04fe09f866e850310948ee4275808a0a145e0917f04ea0c0a09fc13f0cfa17ea139c5bb04aa28bc2ed8a38827f42e470e850502020a0413f85d3027e103c2fb90b904e637c22fbc27f081e004485c923701263864600842389c22ee2207c423110a01b421b90b908d220d443d8de51be222fc339840e884716a485c9237084648dc2d4801121721214600855d26ae1c7a211c01108d220d443d8de51802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe1f78099007e4afc0e78f88807f01240038469007e4aac05183ef02764e1400082b1184d028e01f92ab0092001c234826f03b63eb201fc099009200fc0038469014a028c0ed817e81470a3400382f9030605dc08082b10612548c735403f800e028c01f83ef02ff060c7c5403f800e0fbc01f813b83063ed201fc007007a02640248469270a4ec401f800909320404178905905fa3c3a051c049000e11a4137813b03b63e3a04cc0490c8a00440bf80a3050a0a74139809925ba0a048f0833f06550266003817d013109ce024864501460a74097817f0022073c1398281183230f462a42739c7230f476940998c8a09bc04c40a3800e09d413992ab246e16cc20a817f00921914008800708d20fbc0518c3f270a4d5c00086fb24f509ce14a827287df012417cc00708d2076a14ac00704eb00ec31f4273839e3b320edc2af05f105fe0248645008a001c0ed8295050a0adc14e84a502fe4b742d982c504ea0a141398eea82ff01243228295053a0a140ed8045000e10340bf8bc1004201541f793851fb910360248645052a0a7409781db000e10342498ed2881b30f471c82f11c7d0a560ed800702fa10449558eeb0092001c23493850002309c480800703b6012423493850002309c14a8101271620d443d882d00aa30f4322840b081a4d6c94385a28823076c003841102fe001c01d8fa90d3a001a208c1db000e103c76789012a25103e0c18006881b540c71b42f188d24e2c417938500024ec427c8c2e852b05e448041db80921914003826f03b60a74a218eea81330a7409780072172269c14a89b5007602643d5905f13e641a214ec2b7050a01142d48675068a091407482230ba20d6c30042959da626d44d341db8092001c0ed8415246e4aac24c82950202510c13780a31de64e2c357882d1df2417c95088a31c850a560ed804904de001ca2192ab082a001c23480a305e23bca0edc049000e076c01d95630131076e0ed81010276001c2058eb91d9e183c489879b1c724a84768426f800e4e149c580012389076e00390cd000e11a409d8eb905e23b3a09dcc51000d01260088049000e076c96092ab027609bc95f828118b609d6945841084df04ec14282b703b616cc8d0800704de472414a426f8276076c960800704de0a7209dc1db25564b0409d8d05050104ee14281db25ba4aac162804525820adc25292370d9212642d991a108be001c2348275095603b48e4813b0202411468b932112b909d615b828503b6011496092ab094a4b742d98275053b4a2c0804275858a42e40f0903d034204ea0edc285000e02942069471053a1034a3880a503b60adc0978007081e39ec6638ed504ea10460b88100881f51c415b8285008a001c3c48723178200848d082410c4a2224a32440d814a076c0ae8285000e103433a87551915103605281db081a0a1414e8006881b0a140228007081a1b8c5e0802107dd10367ef817f1da90fbe142804524d6001a137c17902e23bd20edc285000e09bca3881db053b54d414a41dba8e2001c0ed829582ee0402137c0070cda13dc35f812f1709076e15b8285008a08045e0833f254d0296003846903b5012600880490149048ea0d80888093048c13780491f5d09be0038295257e0124137817d1d7d0a560038049052a060c7d4429580923ea430a92370932001c2348885119a20bc155884d10ea142c14a426f800e510c75f412388be48dc2d9800704de4afc091829d07de05f476343ef88d2001c13792bf0b6648dc22f8123055e4efc776429d88d2001c13792bf0b6648dc22f812312c63eba091c00708d20a741f78e69000e048c0be8e3c87df18544359505277a144c152817d02d630e214ec6130c2a040420088e7053a21ac46281f70af627ec2b48e9a853b144c1f7426f84de3ebc22f800708d2103414e8100881b185491b849908be16cca5e81771ace0a94388895d1cd632bc1a18ec0853b03ac734426f800e11a414e82af04de04044668c8b277a060c74f429d88be001c234829d01d6048c00381831d2503aea82869101d50a7614e810087df05dc1524343a46e12cc03080930c2a117c2d980450e561c948fb866b22c6088ca7e88750f8a038412342a58c820aac4664123800e11a44b140ebaa0a21ac9508693277a13ca052c0eb014a0a940088f890246016c055800708d20d0c4a382af1226519c3dc87ad0fda026c99980051daa0a841bd8eb302d63c721a1c5a908c648941558885000e0afc427412382463e4464e92831cc5048e003846902450a7e20089fe82473f5c14685a908c619a430a859d244a321c31c83ef05561c6c39186a1053a2334080817d02d60a7c72484a906b903ae05282a50022001c33880070f121c8c390871b08d2048c7d880eb1cde0ac473688ef0aba04049508fb881d719a42ce88411cd102960e78f89054a073c00880a51faa094400340a5851a001c23480eb1cf63f7c052810106124a8414f86791fc503ae2d4828d0ba619a464380eb0202541447142f186864d1a152c1cf00223e24442882f0f5a01240038469053a040415282f1053d0f9e21a814885e310d40a48e74854b001c01d9458853f3b5462195051c710a76159826f82ee2332128c183122507d60bf891283b70ac446641cf8eca001a0b2c2af1cd9048e4e7800681d73f54052c6a5000d00fe003817718a1) (ReplayFast.packedGroup 6 0xaf416b826703a63ca4060803104360a841bd956d02b6405c225923b296511a622f814f246e1cac8fb445982fa244a208c49d0946214a1afc005202a07d60028f9f08220d7c177845903ea001475e8ecb10864aac1558d3f24a2450a22cc0051f3e0d7c4ef8411800a104474582ef000a024c3348615076a3f2222bc0051f9110461af85850821048e1ad81228887187445344178ab238521dad27d029e165c91b435f85de0014a2a8e0a85df023c07fc0052029023e221808e8133001480b408f811e026406ec43901b9026604c808f06be13dc07f80051e9e19b430a8459053b0ac4a4540ff8cda18540c180fe83d30dfc0d785268133026414e40bd80b60014966908d1e59026604c808f06be00149e280bd09ee375a05ec005278a19b423a861503d2212c0bd82ef0f761ef441088570a5e16dc1da8e0f09a6156c0d680bd0a7e385439380fa876b18540f488a1000a15ac07c8e150e4e159c41e42ef80b6001484592cd211a068c7078dc70fd6257c07c409981320a7621c808f01bb19b450640998132023c1af84f701b9062e4af932681bb19b430a800501ba3b2c22c93b481bb1854002858501ba03fe22c93ac8133023c1af8005013242e46f740998cda185400290b9053a36c2047c35f05de00147d28f870132356485c803f0306023a04cc00505de3e1c7d28ca5194e0d7c02d847500da0264066818b007e00f40c192c7275a531c95c87b30f561ec424c849f0b1e202482f881d0fbe4c2407f82b1076a3d2c82c8f0b24a641dc5da43b5800a06b41da856b1f45062e02d8475000a119c0c88f4b02f64acc0c58f0b06fe0694293409985de105c04c435f86be110e960845680ef117c30a921d0c7a1904335807686bf0264177800508d23e947468fcf025e3d9c6bd85b700b2060c15893ad298e4ae418587b30f561ebc24f87f1103a1e9c2d784312982110c23884c106be40944a6937b28fe3cba234c0990306115c3368099056e11a421c82b1164d11a615b866d01321854002812f050a39cc95c858d0c7631b42c4865f021e1c2a22bc00505de3e7a1dacfb111ce1c4c1a0856707690f1e01e817926da531c95c83c70f5d10ee0028f9e882f001475e85851f0d0bbe00282ef202910460028ede85df42e41778251007d103e4ef8fc885df001474582ef08220d0e30a93e108be21ac4a285b3246e10f431c848d10f21b041a184b885df001480c80051d16026417782af000a105a177c005202a026442482af086a104430a93e1008a2fac0308005081e3f2420880990c2a001408490651ec21ecc0bc87fb05dd103e2be901d081e2dca177c3e1012e166417785db057a10ec33181a1155a1db4571443ba2c6024c330917501724f74433442d82f2522c3d987b10ff61f7c0fcc3e905de47ec0fc4411800a406404c80051d1619ac15a8615000a024c208845f128a49f421e84d101d60abc80a889b246e12640c193d28823001420882af082f24fc6ba44118cd60ad40028413202a0014208901c882733bca824411886a0b8c20788af1ec1103e2b38f60881b0abca2c87b30ff61e6417685db0bae177459843ef8cb6427a1e2c2af0efd0c5e32d85470bd90be690d923685eb434c14a42f1812a067448642c7812a0304018429d83d20bd214acbdb0cc10a06003918a84eb00147454273a2160b642a88349222d09be21c89aa839f239c9338f4a81e7088c027809300d253f4123886f01be0384079417fa2c64f84027809300d205fc1158325003621bc06f80c3017e038407986a125fa171c862417f848e02942c488e482db024c39590db0e4a1a2c35b80a5220210ec4aa413b8d720fec1b880a5848e16243854099a17200fa03bc72b0e4901262508db2807f0014705402990d621dc4b04007868e434c4ab4005800e2e8c01f804900ee028c0028029014a01dc0088049007e4b8c3dd8821027500a6234816d08fe029404c8011007e00a46c4416d814a001403b8011009200fc416881d027714bc2db89450b6648dc22f82b7087a12ac25982870cea4da2052c8850132001401f8007105e20b43d6905f014a4ed445b40a5800a026401f92e31a8d026603b92c1009101de04c8885009201dc95f882f0f5a012403b845d007e001c0528d3d0b6647745f19332814b178c002407780ee0266002805b007e02642a58d5a813300fc6c1407780ee2212014c049007e158c0144077800a42e401f8007105e20b43d6905f103a41a4845852f057a068c2db809905621a049998077014a47fc4018316814b060c6a140a3a3c20ad42d991dd06060adc1438675058e485a002c005009200fc1e2957a800b5104002402988be48dc2d991db095612cc5e98d851b06167401486a080ef35340b68534800b001c01f80490d02028c00882b101364ccc0028077257e103c6c0407788be05740298c7b1a7a2eec69a80950306350c8ee85bf00ee35243fa8d468147001c04cc5bd02010126a208049000e02648a14049839e012204cc2b1000d01266b0803f813200fc0249471050a4afca9a8101000e05dc04c803f009251c495f817e809300fc02486450dc600fc00380a3251604040bb80a4814700fc09780990092001c09d817f04de4e1461e8055014509be0c18fdc82ff00fc0248007217209bc4d386dd2a6504ee15b812f050a001c2498c3d04de1dcc051d1c91709)) (q (ReplayFast.packedGroup 6 0xb4622b82d11c49115e0c1816b1e8510ee360896a8863268c5478a9707222a32217ce1520463ba48f88fd2882f105c70681811b61105e0c1817d1dc1016679580591c19104e70684171c1d103e39985710f19102e360848a878f2e3c5c5875316c50b460b78dd2824319b416893270e6a203a015cef71b7a060471240178c2a19b49f08017024200aa1c6c38d1616216c5a5839316ad0b3616692b91fca3f8476b83bd88d619e21ddce2f00be3fa2166ce2b1bf638944cf8d3282430adc3368339076a1b8411b863a80570adc31d937721d600ac1864017802e185433693e1056e18ec9bb824300560b440de81208057262443081b8802f185433693e1056e005c01580c50192090412485df05062624166873a876b19b416883b480330064a1a9166871b0f7c1c68b0a875327044ee83a90726284443089e6876b4c9c1e7830483bf077c3c8435fa94e1f44a26434187c645020c2c18528c50cbe21b896486473e5c7cc817b294e4664264430b8aee0a84503430992be24bc1c242ef8c2a19ac8b191908393072439e8550858f1d2c62942a1a25a155c485429f8e9215d214ec9bb137a0e2c4df40cf835a05dc067420988de015c01a82090aae161423f9445105a2374a3a41eb8b0a07aa13ac7ab20be1e8a0d7c1af0aae4d3a136c5fd016509ae134830884a304bc7ca423980860b1a0eec1dd0775089e2b4855f201d07e67388f851e2a052c7e041f5807a11bca9193af1779074e79088951db106a68698664813706a404d41cf833e2b8445441a98f5a20bca318ffa831711ac2378e8280c70a1402280632a850616417884d0a09058601e826682bf473c063803081ff11a41da40fda122132207cc63701eb1cac86d40bd88c6064c31c80f10c41026623184e710d5016e022812b20b20614a3c81bd0d1d000e85c8002807f12d41de4003800a382c01f92c1056a19b4002800300b6026417784632452190c2c685a10b621c6c4208e7329b6395a04cd2c10c2a174c90f809908c60ef202dc003000a00fc15b82391d15000e002803f056e4b0430a805b017a000c17784630fde48a432188690b1a203478192b91492248a05ec03f0c2a0adc96080f905de10d423187ef0562249a001c05b000a00fc960866d0c2a487c23180c11e9e3f2c14e80030f563c5c82f80f480b700fc960861502c202f402d815f05dd016e00285d3243e118c07e80ff0f56417c02d4161800a00fc96080f905de118c91486430b1a1c6c0b084e7031233bc4cc4161800a115c95c816b1e5103e601f82b7258219b430a85a9243e4884143846309ee10dc07c810f0c0d02f600280bd1e061ee43d687cf275a3d3c78b944d1f9904860c5815a81ff0ac40e940fd9ec63f2c80f82b102c103062e980ab00bd016e02d80ab000a030205ed08b00ea001405e8f6481eb422c83481a3057a13b4993895f2949033e2b08d388183017c0d440999b32017c739403fa17200fa02cc16f1b8d00fe02c803e80eb06b41914059800a0164060843b00ea3a2c04c8005081d026600292bf08b23b7a047c4630c72089c292407580ea01640028849082501d602c80c1087601d4047800504ea115c95f8d131225017630a84630fde48dc2fc81cf00b9023e03a843b00b203042318097000a1854049886b0fde139c27280451092023c7818389039e100404c92ab246e1f9c2bd85130a2a2aac5588a99155e1d5c8d140999e9e3f3478b8fd30ac2460a03ac0590182001406780751ec218542318415086a23243f780050132057c0eb8995034e06b47264075887601640608463012e0014030886b1252139c424808f1e064eb43d987ab0f621fec82d87df202e01d47b040cf80b2030400286690b52184c0e7829e811f118c43584e50c2619ac2d085b1108101d615980751e6615840fc4075865e44248d14059800a3e7c00280591ae901c619c939280b301c4002807500b24064159893e80b3016420586450ba60acc832830b18e64f8c3d587af04d61ac440e87a70b82530421885af01fa121c23892e11076211406788590b06164a03ac07101fe115c8ee80050c2a19a40a7871b0e460c0c2ce8cef09a901c60028d7500ea13d40fa800501ea105421b807113be3a2a038c8c900b213d4047866903ea185403893e102f24dbc4bf92b90f5e16343d383c723860abc06f8269138202b400d916300d103d601a8005024203d47454121800a13d404785a9006a19a430a809328b21ec4847845708be053c8f9927d0e2212642688cdf0a1101d60f084f503ea01d40028d7500e3033427a808f0ba61914038407580ea094207ad25128b101d627a808f0cd207d4002861501264f8403a8bcf1abe16742344075806a13d404785a903ea51643d787a709ea023c334861527c2024c2ce80f50242117c0a791f324fa11a4395921b095601d490084f28243016421b93ab0c0503d622b894508d217ac07a407180b200f4157945927c60c2c63987ab0f5e126c24f826b04da170440e87a7085e10c4a60847101fa01c409040c1800a3e7c07f80c104a3094413a41d3a91641947a741a99e9e4b347e640c185de4aac0028fc905de0d7c07f82af0086024c03087fd0cd218549f081a9000a00f483287b30f621fc43ef908f1ec216a414682d501824c9c05c81a328da0d042238733203903060bc8043012601843fe861527c2) (ReplayFast.packedGroup 6 0x6c6022831480f3000c0748079008a1a4c11a868f21ae0c6401181b08d27000c18c855906c512c62588dfd1fe23eec1e18fee83a737f47f881d31cfd1a3e30a824921fa1aaa11ac615235a46844338a590ccd01967048fb1055e18fa00fc201000618542d085b30b62007c15586350c5208cc31f85f900ca21ac48b898080cb16f41f189ff136614ec51090d30469007e2d98137008a007c03286d50b2f10d41b94065826e007c2d98003049e03ac84d857903be08fc2d7401f826e080434786d500ca14a41e7801f0d020b649ca865521ea079200fc045069a0cec13c8883003e4812032c0030b6616c43ff85970c2a01942fd838180460e02032c5b30b420114032868104f22f02347c0030b661854127909b0bf610d424641b1939606c44e6431f87c60c7a342c4350d091a0686986808d0b01149ed808b06ca467a011c02305623782032c06513da1a0630a8627052919f652c86648cc73e4c6f08f971f0a004c7a445fb9fee38247e381f51d1116f67c98de11f0a07d473241f384b607ca2d7cff7201238247e380131ebd0c6670489410b79093e30a8627130104de10086150c8a04dc23191dd087242e42fd86390c8216bc32b865b1412284418c86ad045e093a18cc439141223244ee86b306321b1c12745af800604dc8ee84392172118c30a85fb0c820aac31f848d026e435c37991dd0b5d18fe7fb8e091f8e545480745fb8b62168409b91dd0872118c10080030c2a17ec46486210daa46fc22d46218c22435c29d85a28bf716c42d0858d08c621ac8df8bf9179632ec4888ca2826f10f409b45c19c0615746fe45b59fe6158c80241378b8218542da89070402000c4a281370bf61ffc1e781750d2a188415588f314420a3c2fc90108c4318ec32d89d312e627022fdc1370b8218542da89070402000c30885fb04af185412b836d06ca090a12bc8fb04ae100c22b86d715f63372308c48d0bfb3fdc7048d7320223ec4a428e88874f0f3c36a863b0cb602e4456836d234104de09b83a6816b02d431d865b213e4e7c88291a0874f170430a85b5120e000c1d385fb855612342de43a7942227e41d389c08bf33814802900b07863f0a2f1cd5d1f8609c47c245e186ce095a2decff7201238242de900e8b8310f44a285b5040219142e083710a761a8c34590b71442538c2e6824f941209bc4e9824f111e282a2e0d0d70b4516f60c1846b119916e650985bd179a2d822dac0030b1a16cc2dc85b5087216dc31385c10bbb232424685d18a5219522e0c5b30872170409bc7ff026d1706001858d0b6616e42da83628b7b2de45bb874b16e916e67fb90091ae63f1c4cf900e8b6f16cca9845b58b6214ec86b85b30b5f10e42d1ca11119e27e2100c0030c2a19b496082b70c8618ec233846327c216342d085b113021ffc2d18045050a08042bc81df0b2e16bc03186610b1217344f68241069a10d400f92ce80c70adc96080628b5f20a47fb90091c123f1c2c9900e8b4719b43218463258210e4285c5750a151666702805f1f85165e86b853b0719164e01e93048b2330a4231864307fa128a037c06f048d163e6e481691b651526396840118520ff2251c1f718520fac251453f93521b1c1b6905703e5149e52e824c8827149c20941df83be14fc2a48f011ec9160e2c18e771ea6069478d458380ea39540d38e48825304a400f888320b915ae1eb873d0aa5159e27489488acb23842214559a1ae42c4121455186da095a261c8bd11d1077e0ef84c31ed115368d99545161e1d7452345498ac215647b145479422281c3ad89f88a7f15a45ee855d1ee914f65678ae30eba2ab229acdfb1fc23b5c33c8fe48a5f075451345278ac615741578e20810302044c743818702272a12bc6c7099e0a5c82b82570ccd145628a85590ac63e8a28acfb30aba3e82172c9b313920b944ea4511947e290c3a58a408a1707545b94509971e2e343a78b6288270abc209450588d64fd4a03438b962e2c341c58b12836f01141fd916b036d10be3c787e50f0d079645a81e511620b9445c42cd859a10ba27ac95f049913ce4ff88df148113b6363836d00fd13ae4af940089b727fc51f87531485135e5208a3f0eb227fa25fc9eb13f60e445154381937e1d644e641cf812a073a07ac62d0c5603d4121415786121c241c0887d1aed05560aa8157097e14ca26acb9d12be04da18fcb5516920e5c5b741ff8f1e1e140ff895f02b6426418f9136899319ac48181a11315130601e8850896b18549f0871d0e2e06d418492c28963158c2ae8e211d3a548c7ed439d89622d6c5a0839d169912ce4af892f07d504ce0998e5a89632afc54d83971521094e12985c086c728141b18ba7140112961088c4104310b1e4bb898712fa26344c789910bb60b1a251c8c511820e44474449f855a3ec224ec03d18e1126e27f8fa8826721cc0998ae8892713ac99d448d9422283c3a58a1289171e7c5e68b910e9e2d921cfc3e313fd0e4e415924d0f0d0a7614e839f0726503a1cfc9d9073e27921d1c3a3169e2d721d1c48b07460e5c5a8448b96860e445a344878542289a23ac3d727c254a41c0830888e318e431d844f00350bfe17f89b288d33ccc7e981611c29115e05a8bac849b21f416c8662809b013412683910746276209bc9f9026e284203fc4cf00fe0a5a1ebc3db07ae198a03fd05700fd))) (q (q (ReplayFast.packedGroup 6 0x1a42d789f90cc60fa4175c1011eb101a6506806902a601fc1758367845e168a175c01f038e19b43638615175232a417585e106ce196c45642eba73e4d6a034ca0d0c2a054c483801f00fe024c0fb82eb0c5e21a42d2801f141a01fc0a982eb0c5e21a443b838910d618544838945012607dc00181c706ea435c0b094f527d60e5c0348390872f1cf41ee4391833e2b8454d8abf07222aa20b0c2bd0cb22bec7028fc302c23c921bac07f003e054c11f42eb8cda185448380030486468486b909f05cf196432d8afb1c0a40441e28f9a847f506c9ad4229a02240143898b8682a7251400f807f012607dc001858d141a189c09dc029179632ec6658cd319ce00e42b18c3a80ff10f40018615128a04ec506866d00fe241c4fc8153138218bc2fd83e30b79054e50889f90cda18542d190d70bc2283c32d875913a60b9c7d8407fa172189c2d885a10cda007c001807e8277251400f80030c2a040c4838a0d0cda09bc4fc8a11119204dc31785fb08b6151c3a78541142504de50482431382435c1758a0f0bb63e6a081c01f000616842d88a0d0cda189c85c807f8c42054c4648654803f000c30a801f0cd6040c15582bb056e01fc02281370c72184c22f823f14ba08a42cb88f102763fcc702900b1f86547c80242298c2a007c33581370c72117c21a822886d7506c299824710ce088414a4229847e007c30a866b02060adc09b863914ba13d415d845f27c2113c309807f008a08a41448225045e47648e78031110e02fc0cf839c84530adc11486b922d61fe211fc01f0cd6185409b863908be10d403f801f047e19ac30a93e1008a0dca11fc103003e19ac30a81370c72117c309807f047e10d4335836b0e6a137a1b5c2b70cd618549f084f5009a08bc969835b085d08fe00f866b0c2a04dc31c845f06d610d411f436b86721cd448a87870d161bc211fc00302060adc15d82ab003e19ac30a81370c72117c9f0844f0c2601fc02284f5047e0a24112822f23b2473c44387c506af067c5708430847f01141ab823f00990d5e3c793d90aaa3fcc7028fc306a3062c736423f86b60dac11ac12b27b506a61a383cf079606a209bc5b302060adc03f823d046604dc11a8435011a28444ee916b072e0f244f34235803e040c03f85b3046604dc21a82298cd6000c114897b19b908a61fb83f1008a473c5e04137820616cc11e84350b450416082849680ff040c15b801f0cd6185409b86c7045e13b403f8375040a1e1a09bc01f0cd6185409b863908be54c2106ca5d27c20fdc22b413782060adc15d80030b1a16cc11e8439135628444ee85e307564ae409b8d251c0908164af804c8403220c3404103803e19ac31d93f1089e18549f08007049e1cc42ef81030402057e02282890452057c8ec4201803e19ac30a8875086a040c00f866b0c2a4f8431d800703eb011404488ff239d05567018dfd1c02365c0cd8dc4826f378495c8f848213030c9474103803e19ac30a88752a61007e85c801f08c604dc001861502120554030886b09ca07d431c8103213e196466785f68207007c2318615021205540fa8639013204dc03082ab0402000c31f909f108e196c059826d2a0a04c436983fd06c502ce03080b3108e024c022833d06a2040c4388225240907d6231886b09ca16842d886291081061e7c9855d1f310556084801f08c604dc02282010006185480081f50802061c91b85b322e21f9c0aa85550b82474c24541558c2a000c231820d0c7210041558235224a0814286815506ae0e6c454865482ab10040aa8f83079223ca106cf9325b608fa0c3c2010006007c80081f50802118c09b820d030e10d43798a110eae283a106c20d086a1bcc0468a0d095b43d42464187944e08d486b837111ea061a0fac01f08c618540018201021207d431c8137008a130c91b84ad0fce0d8c36a86570b1641ec3cb44c388c6185400185bd07c610d44fc448b86aa3fb40c582a487df435c21a90b121461fe2037c02700dd0d5e1aa8e031b2e052e0a58dc486ab05ac0be8ea4847f3e4c6f08ebb02fa0a920fac2ab08c616cc11e86290b7a18fc84d8b9d0ffe0c7a084c01f08c6080400186150c8216342d085b30b6207d443591bf17f232ec0848ca283eb007c23180030c2a19042d985fb03ea1854320939506ae16cc21a85dc846b23542e8823e83eb1854001801f08c619042d985fb0b6216849ca909b06c61b548df907b0ca901e66118bf9197607d4665401fa17204dc10080030c2a007c03c823500c2165c2bc81df08020d5422f92370c720fbca57848b06310d560018079055618fc09b82350b2e077c2bc8061213e0d5426145978c2a5414075862f27c1130e414865b09150d5602286d30b2d08d603c82ab003e08040018615046a117c91b89450c7227d42ba81d50632130c11f85d1103108d631f84b1081a0f8c18a8713140628ac200820b040a263c11a818302de0d546e243159fde3efc18a8e008d2737840c18f96881b3e4c6f08f8525b639b21c0cded03063efa11ac235082e062c6238e01030236ba18ac18b188d08d67df81811d9101e600f8137008a080400186150c8218ec22f807900c2427c15e86590b2e2fe465d8ca31996334c66e8cd7007a10349824079803e1854320845f026e080400180790ffe08d431d90f50361094e2ea8252846b0e3486b83810631) (ReplayFast.packedGroup 6 0xf8c5b58b6d0bb62be2070cff320163f0c702818b123502d602286150c7a46b48d0844f01d2219c14a408d80060efc588801c810319b49b0407f8c2a000c1df801d0c4a18c42d085b10aca001a010c0230715001e00183bf003a189430a80070c4a1854010407982be177a034c187081901764bd82fb067608d44cb40298c2a21ac140898080434e4c4c0401f9976332c66b8c8917f200f4341401d8c2a007c02e801d0cd61ccc9f08a5d130221f432f89070c264f940a9863b0b12173434a824d070a461447886b901e6091c0d08045087a0e7200ec05d07be007c001861500d2020443486430052241c31c86410556100408192a100f248dc00e8269051223cc87a859106920a9488b81c90aaa44941cd86932282016200ec615003e017403480450102190c01486390c82100403c9237003a008439e83fd112201eea0d8130803b007486e913b0109008630a801f00ba01a404086430052008403c92370006241c081886903ee116c274851901c201ec2aa9125058e1a4c02c8485105e1eb47fc94891bfd01ee20092a11442011413986670b12219c123872d00f6150c2524079886a008600186150052241c040864300d2007c02e84012542040c31c89450bf612b4014806900ba25140228bc1003a0084a0d8501011900a6040864300d2017400f807900c24a840149113067e100a03cc0810c8601a402e801f0c2a02d431490b900f2278c03f90e503e6079203fc01d0b6216cc2d080450c2a2f0413c825b21fa0a6c333873d00fd02d6321861514420bd2040c06900ba007c0408153016a03969508400816b117c21a805d0102054c200808100d2007c02e8045089e02d431780e90de6000c07282892002123436a873d20ba513a05ac1530c2a297431d889111e60daa040c45f089e01a402e801f049e18d436a873d0e72177c0af8081016a0804950840306de1a1205ac15f008a08b428086848103113c00f824f0e7a1b5403487390bbe057c02e86270c6a168422f80450c2a018c330858913da09042808435259d01a602e801f00061854379843d128a01a443486430102241c31c90b70802058445288c902161fcc308408180d2007c089808080d310f44a2805d0de6007c001846708c604cc09d815300d218bc0f885af016a12320f8c153038e0e9c12b40698266118c21e805d0de6000c03481f082a719b4ab0413b8266119c21e805d0de6000c322813b141a283c50486110d4e196c32b89d304a6282a09dc9450cda166403493d88267189c20e4113812607dc001858d0b6604ea085c9451422281c50787570bf5040e510853b123a0dc434594e30fad02062d98439020501a630a84ed056e0bdc13b92790c75017600f861500ba19ac3998bb30f161e1c4c0887d0cbe15b4162890727ca18e42e6844f0d160e1c20290a72826132202ec01f0c2a01a4089890700ba024c03092a103ee444c040810b10d2190443b91b1045e06746df8430821701a404082790512007c02e809303ee4a842be80612226042c30a8113120e000c22f913f02a6196c2264081803e017404981f700d24a842be80612226042c30a8113120e0114001808110d2190443b886b236213a418b819d1b7e054c91b94af01c208cc0998ce682a715f421a85af07de16e2040c01f00ba024c0fb8069254215f40309113021619b430a8113120e0114001845f0c5e44fc21a83ef01d2090c04582e706d2113202ec10b0cda1854089890700d2007c001808102a6020c102886913c610d4858805d0c2a21a448380030946312c152821706c641ec3f9420582a6117c21a41538c2a044c0a9864106ce02020a9c945000618540898907021618bc2ac820502a501fe03f86a0840b19b430a89070045054e5958b1716521d641024081800618540898907021619b400f822908be48dc43494af02a6017604081f700ba23144738100810315f4152819d1b7e020440c415382261854114815300d2042c336801f008a278c0378324854b3fdc7448e0905a211bc15243258c2a117c3208869246e011448381f708b61874274851901c208cc03d941b0d9212e419280ed17ee473a119c01b29fa47dc1ab40e18a6603843684229886a054e30a801f022601a40018907128a0fbc0a985fb046607dc114857d0a8d08ce4a889330eb2253a114c61510d2241c0fb845b0a3254b41c8415380d2044c085862f01c9042e30a8069003e4f8408580612226498430a81130c7201a422f843502a507d67028f9b1eba40142da842c82a7185431c846308be000c0fa410b8006185408989070c72117c31d801f00d24f84227846302a61cf44af8435021508167fb8e891f8e548c704410b808a07d411291d910e2221c0858c21072107d61f781f1a7b208a20a9c63b056e185431c844b10fa197c12685cd069215ac34d9158822716cc21a8069003e000c0a9812f0226189c314802903e21b4c36a8ca319ce0f145fc41538b66000c30a81130c4e18a485c85fb00f2054c2fa8237127a43841c641538226189c034804500f2007404440798b6216cc2d0801f0006185422d861d09d201e42b3411380d2007c30a93e11302001c39c85df022608cc0af844f2729044e30a800713024f8403481f5047a081203fc28904f2476462591cf20ba1314063811280d310f400f807f012607dc0018615128a054c4838a0d0cda)) (q (ReplayFast.packedGroup 6 0x1c38d8463002605d40319229030e008c31f843500060efc00e862d08c648a40118003077e007441f8615124e2ca4596850f0ea22c82031c003077e0074003871b002605d430a8625130100a64bd82fb15fe177c19d82210212097a003c01300060efc00380630052039400183bf003a001c049802900ee004c031883f0c2a10e40b080650c5a18ac07a886b10ee05b426786c70a7e061427481668053000c1df801d0026001c03180930052020404c862b01ea03ac1b688aa813318549f095050801020600183bf003a001c014801300c6024c41f861508720584032862b10d614a42a880f480cb13b49ec40298c4a18c401440638c2a19b415b82d30219001e0098003077e007400380630102011404c80f904f20194089c62d178a43d444b90db0d1d03e604c804501f218b4315814481f3011430a8a5d016a22440a980dd804e091a04cc6150c4a260439c90de8103000c0318007077e0074009883f0872283c46480771412020485b89aa8103176c7fe40778c2a16842d886250c62110a031c0130c2a19b415b8a5d27c20374022828509ee018c84986610b12090200fc6150b4216c4318894b0885001e00183bf003a004c00f800704d201943168023063212c44e2840d224a0c541a08979030637f2032c36d0c2a29741fe4007800e000c1df801d0026007c03b804500ca020431691a1048643ac09380848103011441f80b5055628842fc870b014a173403fc69521b501de41f83bf0872283c0348a0900ee09bc1b684cf0d8e415c50585d502c101de36585e30bb63fcc6b88cd920163a147028209200901a621c891e803f004c30a866d056e037414284f7003e090c52e9092803f0a1402282b70cda004c00183bf003a16340d49393212609042c48665003e018a009d0b900d2000c1df801d0026117c03b809310ee07dc17c4077802601a422f8869246e52bc9608003077e007403b81f70a362034011807f0c5a22d203fc93911a23c9a03bc013258201a40019237295e01fc1df801d010218b403b8099022622d204cc05300ee009c88182490e72436a040d2c10c2a0be434a86fd122a0932009c06900fe000c1df801d0026118c0fb9229004610d4493862d1295004e034807f00060efc00e8081013201140998093254201840af85af2226066407c8cb123b232ec6658cd317f2004c64440f981ea1c2c052858901f209120cccf9b1c0a0abc0fa4133886a000c1df801d00fe01a40408099008a061c316862b028a433c30a89f9141e04cc80041458c2a090c12286c313c6009c11181450ef5061e21a8a0c82a7185407c836a81330204034807f00060efc00e86150872054c049815f02c22834316862b028a116c2748099099e1b1c0b681850d42162c2e38659168a4e7c84f41858c5a1a2c2f2802316462ca42ea8b2482db0cfc1a7829682cf1a842c585c70cb22d149cf94f482c33fcc6b890111f3638142da8485006a1e4a0afd0d7219e1adc12187250c6e21da0a9c43913f217f4a98862d0c56026409990cf141d04ce464875d0ea6281c3f98a12810301fc001866d056e0374097828518da090c2c490d70e161662034d0b900060efc00e8069219e01fc30a8081246e04cc38d85130a3640042a686d50bee195c49c93988267020400183bf003a48dc24c871102073fe47f681851ff5020603f808108c648a400183bf003a01a408182ab0c5a18fc099855502c104ce155863f045e433c2a687ff2801040e001807f0102118c91483bf003a01a486780230c7e040c2aa815e8207118c30a863d2452000c1df801d0206061c09983e30daa195c492858b2349040e325840c8103000c1df801d00d2433c03f86150102040c155862d0c6e08c431f85f902ce4f840b695050af2054a0b3c63f096205861cf840c8207058400183bf003a185408181670af203aca82862b27c1059e0b0806900060efc00e808100ca02dc00183bf003a433c2a6415380060efc30a93e12a0a077c05b83c68207000c1df801d0102019403490cf0d8e4e4c2ba810282273ec41578e08820710e4081811302a505860408003004618fc258815f881a0f8c4df415396ea2d7c3a98a12827700e4a3a41378aea14ba040c069050a10e4336850a80d301fc00183bf003a1854034862d048602043ea8589026e1c6c8b885f7067e1b8209bc003077e0074034862d01021f54013807f00ef014c03b413387c62c6c3a88b1e820710e45908b290eba2c5a040c003077e0074034862d00fe020404c84350205044e209851482070114122822301d2090c86b828f1ff9026621c89ab026e27e2034c08100fe000c1df801d0c2a023408180690226024c9f08133004618fc05b887d264e197c2e682d70d161a5407987250132143c0cc83c70a7a059c2e040b7a7260f6c1ec80b68267024c00183bf003a435c87d86b70486506c19e86370e561c9404c826c8227185403f808d020601a40408003077e0074a9880b5055618fc08582ff1fe63f0c7428f5d1c0a00f42e1410b808a435c87d941b06ee0212081c003077e007430a9001246e52bc36081030a26146c49c927c82071c942ba81d50dfa0f1a070c2ff200a3fcc0c2900a811b119c5ef4069810201fc00183bf0c2a023403493e12a0a10e49ec8ff320163f0c7cd8e0508d62202034c08d010201fc0019531016a0aac31f80e100d2) (q (ReplayFast.packedGroup 6 0x7400385a90cd2005c14680450c2a49cca0d824704420a542f3906680531adc14692730dde44d419d83390ff20b642f38664804b380c6cb814b1bc1007600b8007056e19a4a324017803a005c0fb84371191005e0038669004a10dc2d486070516005c30a80690149009600e8615000e19a4012873310fa147c9f08017000616741df86e90dce0934034910b00521c5c3ba80a10d4100a600385a928aa19a45d9806b27ca32dc35a8078804b0074003800328aa005c0128029016a1ce4334808109ae436c27540b58cd2217c2f484da804b001c2d48669004a557c040c10f12be49cc026406b86b60132012c00728aa005c0018669004a136c014cff7201238247448fc71ae63394670894103d5009600e80070cd2185400b85a9049a0ce488383390692112c2b584cb0ddd00760039455002e000c2d486690c2a007401484630c26489431c82ab0106136c9c98349068e01ac003859d00060efc2d486150cd2118c31c87230e361b543509225010208c4112861327260d24266926f004a24e428d810481073fdc7048e891f8e35cc7d8818b04ea4192014c02901060296052822f065d0296003827b0006515400b80230cd2185414a85eb138102361a582d9097901f61918f92805301f401480070cd21c5c30a830881070074040c0070b5219a4aaf402980fa000c0039455003a19a401484db0ffe1bf486d940080fb000c0039455003a16a4334922109ae00a43c3895f009a08bcaaf405da8961a8200ec007002e19a430a801d04f617a414a401d800e16a4334805d003a184c956927306722184a00401d80ba1adc001800728aa1b4c2ce8669077e043c09b87170eea1a8400e807d010250041ad80c30106131c0da815901da49c2041cdbf03ae06740d9408190c20d241e984cd088901f621b830b1fe10076003805d0cd2005c08781370e2e1dd42d484370c06171430a830928021adc30a9327049a442c5d089430039017600385a90cd210dc30185c50006005c03283bf0c2a18e423181370dd201a4026823b045601742bb84bf05423fb202ec35b0c2a18e422786d300fa1dac126834900ba01ac437407d8f161cd4096835310e2085a02ec61506920d1c1eb806b041e0174238406989ea12cc1a4815680cb001ca2a86690006008c4e44063a4e62464145824280533fdc6728ce1201238247448fc71ae6082480740218cd21854239401d841e475410a4017800e19a49b14013800e0a1c15b85a9076a0ccc43080030ba6515430a921f08c600748d6866926ee005c65a80210025005e00180070ba6515430a921f08c600742d483bf002e2b8400940218306019200ecfbf00be3802009c0131bfa3fc47fb801d1f75004e0c5801300be055200ec2b10785004e7388f151aba3f0402b81e8800f000c1df801d000e19ac390806306861854003866b00060efc00e80210ed2004c293402180060efc00e80070cd6008401486150e3a1c840319237128a21d403e8225045e23841ff848f09720e54406940080c7001c33581868043008403480630052001c335861500060efc00e87170e3a3ff403080450e1602942c4824502fe4c04042406380d2001c335802100060efc00e87210e220204031923709320382040c003077e007400980070cd6008401480b50c6e01a430a808d0e4221a420780799b7e06744c5406380060efc00e80070cd6008430a808d00d21c843888063086a4f62034c02100060efc00e80070cd61854369876300520114034916310fa197c2c485cd048e03cc1ad4069804200a40228003077e007400387630cd6004c38e806880ef417c9fc95091c9501a616286f1048e0cec19c858911a501960b78dc480bb14cc06f835a8053001c335841c804342e430a80070cd6000c1df801d0c6616cc0098717005208dc02e809322c64f8443080790872008202ec02904b6001c3358003077e0074009805d04f2185414a405d8b6601a2014c5b3086a000c1df801d0e22001c39085b30c2a19ac228806300ca264c31987170e3a01dc01482fb05e20d1c02e407780060efc00e80070c2a19ac3b1898080cb001c33585b6802742e415b8003077e0074003871d0cd61854009876907ea019432f93270b120bdc5e34065800e004c00183bf003a1da433586151301004e003866b0c2a0adc00992c100ca1ccc32f858918da54c2032c0070cd60adc00992c100060efc00e87210e2201941428c6d0b1203ec087870b00c50196003866b258254c2009c2b7000e19aca32801280c73fcc8058fc31c0a401400fc4d3007a155c0c188508027001c335801304b6547411b92c108720adc1d44013856e001c335830c800f42e400183bf003a001c22f92370026024c435872b0a260be2009c007128a16cc02992372582004c00183bf003a019400f91dd22e2148c28d81f721d601dc06e401fa582117c2d980530026000c1df801d003e18b40a2806301d2044a032c007128a16cc91b92c100060efc00e80130c2a01948ee871b22e2148c28d817521d601dc121862d0a4d01de200836d01061292032c003000e4b0400983bf003a007c316857503aa008c4e240638b66014c0c690eb048609241b6816d099e1b1c972401fa5820be434a86fd1442173433e4007800e118c009806303ee0054013801f2452152200fc003077e00743128435003d018e00183bf003a) (ReplayFast.packedGroup 6 0xefc049866927c24a0c07f803f28aa00840118019016e0292010c0170026001c010861500060efc049866927c24a0c01f94550d6e179c01187250e5618dc5934017800e004c30a8003077e19a49f0928305aa488400b9163004a165c21786e901660d4a012c0070cd2004c30a80170b3a000c1df809327c24a0c07f80270f1e10dc55c828b0049009e00386690026185400b91632442167400183bf01264f8494180ff05aa1ba4373843706a6019c012878b2a4e1cc435080c700362592012c01300060efc00386690c2a4f849418c0b0aed005e00980070cd2005c4af92210c2a000c1df93e1250600942cb81df0af2400441492730745009600980070cd218542ce8003077e024c9f0928301fe10dc28540199fee38247e390092a3e403a00bc0070cd2000c00b8b9d2001005e009800710be179c334861500060efc9f092830a1500564738b628027000c1df80070b3a19a430a8013246e4b040a786c1004a256c00386690c2a004c0a792370d825154960845f002e000c1df859d002a06ac29381cf0956016200ac0070cd2185400c8013802e001c33485a90c2a004c231924b243e10040148c2903ee0ff400a80270e5900a60098615000e19a42d484630c72487c00b924b00ed00765138a3f0ea2290a009c0070cd21854014801714ba004c2d485270e6624741fe836d06ca0072014c013000e19a400b80290c2a02043b48526810300a400b8013000e19a430a80778a4e0f3c9c94071886e2ae2037c1e7084901ae2e9831a80d3235c612405da136156202cc6d50875015642495048053004c00b80070b52515433480030c2a488431c82ab0896149c52e93e1123a257c014877100aa0a3430085c500b20174299815902b607fc783405d808a08ac4438b9e80ab005c30a8013000e19a491085a90c72149c00183bf28aa112c52e93e112be0aac02a88f1049606e402cc05903f1015600380130cd216a400b86150a4e2474aaf4029923a22441fe88f3003b506c1b78607242210da009c017000e16a43348003077e0adc1998345050e4ddc2d590eb0242321c0278a1b066a00748498725002604b40e186fd0aa6153c205820b24bd007600383450b5219a41438c87066643ac00183bf0eee181c38684368027001c00b8333068a048484984f70025005e003859d0cd2000c1df8615002e4b0491b814f0d820074253871b0d4200961a7808c803b001c30a8669002e053c91b86c128aa000c22f84150b3a16a42e983bf0c8a0074298886903564f8440688d9039e23144608595095647dc1dc886508761bd4897872f11d9007600386150cd2005c00cc14f0e2248dc24c80030205005e00385a9002e01141468019003a01bc0fb401d8006001c00b9455003251c430a85a90c2619a41468c870b3a0efc00e86010b8a009404a926e804b0efc23186390e461c6c35091bf004601140fc802527c6126402e87430052015202ec34906721334938858080ab136c7fb8f5f044e0202014c03d00ee118c31c8723077e417405e8c2703a5007600385a90c2a19a423186390c2651c401480712559006600385a90cd2005c1468c870b3a515400183bf0c2a007400c802300aa1ccc28f887d049a442c876805d081e1e1c41583930e3a13a403586bd196e36fc31b88a9114d017628f80070b5219a4643859d00060efc30a86e700d2124c02e806b0d4101a63ba8717210e1cda02ec00728aa19a45d9807880ab000c003801728aa00742d48019004619a41468c870b3a0efc30a80690e62257c02a87110e3a02d43508059012a131c0da84b50192116c24b8637295212da02cc023004a01647fc40258046009202cc03d01363fb202ac007002e16a400c806912be1cc439a828d0cd2015430085c5003a321c2ce945500060efc13e93e5085e155482e8059098e06e48f28353096e0de4193805c80b301dc011805903f101a60018077000e16a400b828d0cd20154a2a801d0032008c643859d077e18543c3882b0f1a0e4c388871d0aaa15dc05a830900d2016406481bd2a5101de0c58ff108f239fa034c0070cd218541264059804600948328e6d0f563fc473f8f2100b2227a02ac0070cd216a400b828d00320074643859d00060efc30a86e90dce01542f380770e6a1cc43b186a10c724f9422780690cc101de42f800680d3011416c91cf069a1fa426680c301b9015600c80070dce1ba433485a9002e0a34643859d00060efc05083490e6a133403487170d4201540da80c901ba125c98b80e701da1fe202ac003000e515400e8023004a000c003866928aa005c146801d0b5200641df8c870dd2028439a80690eea01e40118711016a011430a83d7264e0af402a812b033e2b841e08ffa80ab41943d5808b042601540ae80771fd903761ad84b70a66125a05acfbb1f7e37b47e0838101fa0272050d1cf20cd01a630a80070cd200742d48019002e1ba403493e50dce000ca2a8023051a321c2ce83bf049a1e2c38783490aee1a84266806b03f202d40508024816b011409581228143230c24b849927c501ae06484748033000c00394550b5219a400b828d190e01142ce83bf0c2a01ac30085c5026e400405090f7014a10ec37e873d0e4a436c2d582470c6e009c00c88690fe6067c570853c814b001c33484da8143000c003866900d6135c80040819fee38241a88fc680d7))))) (q (q (q (ReplayFast.packedGroup 6 0x243c2fb407f810208644ed90c2803300643f1407d80c6136a038cfd31c2a40b434c8e90803305b41724013832603c406184a9024a03da003c2b7009a001c2d48287068a321c00987e328d243ac0c9804f024a03c2009c0070b520a1c643804d056e16ac001801300a6117c91b8a1b252212ac0318bd72aad004e0268007056e0a1c2d49377068a000c37185d300e20c1400c82bd065a49643708d3705a211a40098e251b4a38ac69981af1ba5004e02f801280e30a1c2d583f307da2f1c11082e1060d00ae2b1802b00d7214422084f0805700d401e8c5f0a6e35a200cc007056e16a4001804d21de018c03e4007856e006404c8071009a264c00c8099056e000c003804d003200ac04c807f056e000c04683bb00d608dc14e406b856e519404c8003060a10fc0354099a516477203fc2b700fe01c6038953080ff013403f82b70006264c003d53107da0a140038c2b060d01fe02682b7000643bc04684da80571c6c40688610312139c1a5899880370ac47144019856e013400c923710ea1bfc90d40198132013400d8019005501c614281b08057006c41f83f32a020adc00183bb00562f144ea89c9053227c2015c2430e161b0c0a34019856e000c4c990df0d220064003c3ed07e6001a00dc2b7000651940468071077600649bb80b300fe09a4058938b105e20b43d680ad005634dc168801b002500ae236802b0141006e8be801a80ff090c03f809a81671c0c406886121b60f4c12191ff04d200ac058846d271620bc41687ad015a02868be85350037034c715401980e2163486f801b01421c0c3808d3727160b4400c882d002630ec01c80ac816338c47518feb1b1e00f4a3a4071a05a40ac74880711fa502b66c58d6b075e3632050ce312092411c2c98fea8133013404c800301410296571875115cd028641f802fa1de00ba04dc3050b961c2a04cc04d000643bc15b807d011b433c64c90fa80fb07542ba83c680ef158c2ae8fda809b01f42d48333026e118c31c861900ee48dc8b891e126ae0cfc1a5802d06560e14026407780fa488415d82ab0666000c03b80671f6101de001807d0b5204dc23186390e0a115403b408b811a0014045408d9f0a3784732952b1f3901de27980771482290c3a5874d147e0ec4513408b9f0e378c7d3952b1ccd019e0338e091d12404ca958fc6807f3fd401f8fd0810326cc4ff82e913a901f609b842b026e118c00181870b6648dc01084a723c218ec31c9293056e1c140168b9d1f6230d460a8cf71a3611bc0ed407988c6115427284e30bbe18e203bc525041614b2038c3131afd009e0138fb100e23a6ca918e1e80e33fac6fd946103b5019e0028e151d22277c7e9406581962b8a02cd19f026100fe70989df1d1d001e1428006805f15d400e4029800a40b481590851d21009e8168e911c2a54ac7e940258e8a1cfc19c86890dd90086a579236803700ac16640198522004c01c92b9189238c2009ce7d1fca3f840cd8f1e800f04a490240038c2a001c00185a928aa19a42ce83bf0026024c01f93e12506005c00c801b0046008401288610e3a22ec31b8d530d79009600180070b5219a42ce83bf0026005c00d8021007e1ccc07d861522ea006404993e1250603fc91082ef004a00bc3c0892111e2506c55c81b7086d009639982d5234e32c41a940218e66024c30a8571038e461434b82608037001c00183bf002600fc00d86150cd2005c2ce809327c24a0c07f945500424f5c03c402185d610dc056401b800e000c1df801328aa185433480170032167404993e1250603fc950801b004218dc43484430d6e10dc55c8027049602fc570819f1575008600d8013002e4a8430a80070cd200642ce8003077e024c9f0928301fe515421b802111e6009c12580c5017e0fac1c840218006001c2ce80130c2a0efc049866927c24a0c07f8017254216a421b8ab924e608fa00dc013002e4a840038003077e00fca2a80230c2a19a42ce809327c24a0c07f8437164d006616b8908802f001c0098003077e19a430a93e1250600fc2ce94550b52005c52e801900421da438e87170efa1a8400d83fb005e0db41b282430c6e21ac2778491033a36fc0ec8a551ff500860038003077e004c01f85a9003219a430a801714ba4f84941922100360fec47886b906e2506c2bb805905dd006e30a80070cd2006400183bf0026083400b4019800e19a430a8013002e29742ce8003077e024c9f0928301fe00fc04c83fd06da0dc40384017800e004c00183bf0cd218549f0928301261674a2a85a9002e006438e871706121a840128061051a015417585770052043c32e80b9004218dc43584ef092a02c46df801b088e2a4a014c0070026000c1df86690c2a4f849418025003201542bb804501f61e342f38372804b000c1df801700321c7400386690c2a004c9f0859d0e2e1a842d4916301264a0c07f803f28aa009408780650c6e21ac24a802880cb008c388806505d626fc1f0807c80cb043c16a859d00ca0a2c12581c100ce02e421b90510bfd019608791a100b3197484f40258032000c1df80170e3a001c334861500264f842ce87170d420c248b18093250603fc07d9327004218dc4358495004a00a603880278126092c03383fe804b024c374826300ce006ca004021800e004c00183bf007e019200cc0170026001c2ce86150006) (ReplayFast.packedGroup 6 0x1ca42318749000613f420088e716e1009e5b4870521de023a00fc09d08c64df404c802b0036027405283e508c615843a48003003e1ca40138093025e0a9c03d808d015a349c03280a0815b0aac097803d02ee027c3d887df1e2607ec0d1914f1db2046c6b6408d813a006c0158099014a000c046801e8143072c6d8811b0af62da487f8a50811b118c3a487290ac215ec00180a080f70adc001801f0e520f9423185610e92003400184fd011a2da4a138af1034e0ac46e34027800600ac04c809d014a006c00f872907ca1d2415b8463000613f403d8027035a0ac46cc401f87ca15847098177003e3a3c0978d7d275a1ec43ef8f1303f6068c0d3811b1e62453c77340a58e92006c2bd802b01321d242b080031fa21ca41f2802c813b02642b0801b0e9215e400a8449013a02640159015014a10240bd871325e902962b080032042384c269817b0e26130204ec09900560f9400d87490af21584001809d1fa1028627e8b8e813b1ca4016409b875e193204cc01b00563d82046c4fd165d01de2bd801480cb1c1439f870708b500ae00d87490af60072014c54515dd009e57981dd16e100562008014803f033c0bb87dc803b1574513401b8e92000c0f08029003e006c00e8cf31f9a00ac7d180770312139c8f481bb10c6323ca378e0f1dc60f541f1817d155a28841e483fd066a0dc41b780a500ca009c28d8ace80ef01dc7968003204e3e8c01e82b302d6027c3d987f1125500ae00f8003003a409c7e6801b08c600a4097920b18c235e470782b11e5a00e40b582fd013e00243d5827f103a40948e08ff0803b007c014801d23d23864014801b003a000c046801f00563eaa046c46318c1007600d801f0006007404683e30132294c9c540999c523d1425d8195066e3bea046c01f003600740468de91e2212ec0ca83371d85023600f801b003a482c70c401d803e00a4001801d00570acc002802b007a5444806401d803a020c03f408b82d60ac41bf8267013e0af43d987ab0bda1fc482d81a3028501fe002900c803b3c6c7c6816b003901ae23681da805751840ed8fe28037007c80b80290036007c01591e91c3100ae0018029003e006c015806b18ba0202035c03d0ac61c4c0c1806a805747a46fa8fdb030601fc7c694890ece00aa03fd1e91bea00760978d65111a3f0200dc01f00363f34796801d00ef42e4707401da03e000c2f790268037000c014801f0036007485c8e20803b000c014801f003601dc2b18003003a42e42368dcd09b201fa00ece290976007203bd4611fc601dc7ed8f1b0e2613640b7850723da212a00dc0971e7a006c1598005013a1eb441790392986400a015d46126fe3f6a00dc02b0036020e23680818562311a00dc09720823d142b18713003632b2015c0971e7a3e347ed812f0e2600aa03fc4090c1e4d2a038d0ef063e08f431c4067826201c202cc2e3058201644a98b7114420b8c16094e11679007e01487490006007ca6990ef00ce4e9c21b84d480fb183c16088050f91007ea6a801e80f713f459940678e8a254c0e285ec80c70eb41d2875e803f006400f8029000611ac2ae806700c501c60a083fc80cf157423581650cdd018e1f190b91bf20acc241882f106a1eb43fd914326660bcc6b4826b1da9007e001901b003e000c03380630812118c01480ab0006482c0388967056e00e44c1882f105a205420d858d0c7a0734304867f1ba101c6014812f05620adc13f843f164d007e001806700e23edc00f90b91bd5007e389801e80e301c42248e1c80e311ac2ae8bae80cf3e4485c82b71bf20ac44e4406380063eba02ccb3d29a62cea017c2b3005d013616e89d4805f46dc832402d971e534c5b140298e920ad400340218176183200ed0411df61b7c7a240198006406a009c2c927f1001e85c80070032127c7d88013000600749558066803b001c00c8fb1000600a48004019802601140038003009a43bc00c801d025600bc38d8723032603c401086a10bbe088c3f181d10a36431c39684a4804300b426d401d809a00bc0098019000643bc00e90eb2a020082017c04d00260064001802e804f292c52d8ac307062a5200ec003009a43bc00984db0033006400e828d123249cc03d401da19e042a00cc0450b5218cc2fa90fb21ae0162009c007000604dc00c92bf0026127c0134013826e00640278193009a1c8c38d800700060b74877801d00c616a40389501002600b494986a104461cb447082650a1e04942524071811a136a031d2bf2a61007609b8019257e013c0268007000600742d48063002600b403f87e280c701340038137003200742d492bf000643bc26d808b00c5007602787230e36000c877801d107e004c01690b70bbe0bfc7d6401d8dd6136a00cc04d026e1c8c38d800700060b7487780190b5201c40298945246e129c291851b21a200747d8807d21d600b49ab86a10bee088c2f5824680fb020410c9537051604e2038c007000601f47d8849f00e20014041407d809a04dc00190ef00fa43aca809095004101f603e8019009a001c00182dd21de136c045808d81020a2c48c408b8006001c03fc2ab011501f600c85a9009a04dc00190ef00fa43aca8080630043007429082648033013409b871b000e000c16e90ef2a62014c2d992370042129c291851b003a3ec400c862300fe43ac510802d216e)) (q (ReplayFast.packedGroup 6 0x4da01fc2b3007605f4a4a402f8006013200cc01b255642e400c80990165006e0018011003602d401f916d254200140178d971d0e0f8c014402fa2da00bc04c8076805f00148b68e071f8a0f8c15f802e807f004400d80b507c645b49508003007e36640148e8e807f004400d80b507c645b4950803f0586033c0628fba819f228ca6c87be818b00bc6fe40b58006004400d80b52542001416e89d5057e0b0474340b58022006c9508e8b2172004400d8003018a02d46f78e0d1bfa384c6d888a3279a1ee2062d0b90022006c00181bf018a38346fe8e131b8e228c26c8616818b004400d80b5a1724a8404c803e802342e405a8011015902fe001800500d63ffa05ec0bd2a0e3a62008c0b5000a37fc05a8005000600449508e8108de076c02d40bd88de220205ad0b91f3e382c00892a11d16000c05a40bb92263fd205cc0991fa100fe001803e816b026480d4011a172004203dc37f0fa5012608c8f0c804300147fc4015a036405476f8f2901765232008c01100ee005200bc0051c0d005670580118042012400b8011000a333c00a900080b700147ff40178092005c7ca80050091005e02d8005002e20440ed900c80b711ac002801700f6120c4178805090620bc3d680052912401a024c049004233bc80e8ceb002b15cc390801526ae16cc92540499f3e0124010845f008e4aac00b901b20323fb42dd8a370b0e17245eb8428809304ac01092ab002e406c80c80991d1646bc7f690a92971008602480b5002e02f402d8df11c32004405f8e1d081236cc05c815d031200846e440bf8022064c05ccc010b7e387a02dc0b51be202d470c80b500b602f203cce1727fa36ca02dc017081224da024c0b51bca02d46f880bd016a005c024805b1c32118c2048e1f1c3a15cc39083e723a636cc6e480bb0b1e183202dce191c2e0f9ca3193cf1b65012605a80bd002e4c2c00880b90092118c2b9872114ea016c7148d9f0a9600049d8807903dd016e39084630ae6474c6cd8e1d1b920b0c071938a809302d470c80b5017a005c9858d9b1c2e3874161854b10ba00046e493b100b6012205ece0b016b02f405f8187018a3ec47c48011019e15cc188815d056202d2067cfab00c23ea4631868d1d7d031605e8005018a3ef2065c08b1e19031600b8811007a540c05e40bf817a02fc0628fb10ae63e2400b80cb08d60a4a062c0bd017e005c0628e75018f02647eb40c5818a031a065c293019311bcaac40c79d2a40ec23780c2818b11ac0088007018715cc14940bf817e3eac05f80bd1f1200f42358fa90aae1614a128ebf00b6126a05fc017017e3a5404c9038817f02f405f80c308d63b3433c8fd48187005c73a8fd51fae0b0c42e805b1e3102fe05e846b010102f67cf80bd017e030c0628a33018e3f4a062c0c52039031e0fe92ee818b15cc231872123a600f40458f28818702fc05e80c51f9a407c06185851dc5031605f80bd00c24ef479480c31dbe0acca5891288187018434640bf817a02fc00b8061203201145e084351fda42a491640bd817a3e7a04cc2c308f6183c157880505461ee404c40bf802e406a05ece8b002e406c34c8fc88173304c00340b7800a3f047df86791d9102d639084632a2e0e3c49840b39bfa421470840b19f3e02b60028f94814b001474040a1800a365a04ed16d1c1502660009082811f00146f6408d8d0e054203fc6050c3501ee2ab8ff880ef00146ff40718282081a02cc4d302f2156c9e94027a02e00960028ffa803f15dc243401d856a0adc8f0845f0b660c0c948401588be167c5d5400d803a007c00a800c803f0034012814f00061d2400f8011003a14442ba86d326ae48da012c0030aba00943a4829f00e2016428840258e922e3401280270e961bcc5c54015802a0a7a038c00d08be1d24a57909b281a10f421040258e922e3ca6990ef00490166a6984d6804f1d242848025804a20a200fc70521de053a00ac51b246d00363a4801b001a009c016801f1eca3e8c1f48015080201640c78aad216605cc77140598006409c79682c106fe016200acf6503be15e400a405996aa490459d402d804e003400d8003003e409c7b28e0f1f460fa4014c2c1055e20148ae401f804e006c3a4801f0ad201da013c029023e009a014c00d202e003400f802902ee0014701402b80722ef2014c00d003e000c0138029005a00ac81c402d87ca15a46fa8fe302ee114c1ac883700761f8476892651e2500a6006801b00063db4014807f005605dc0b18dcc8057386401e835880530f942b48df51fc62ad41ac8453006a20dc6b287e1025e160c789402780361d240ef8579144d007e00d8f6d001b006c3a4802b0132027400f800d080216b43a488e708c615840018029055600b43948477004e3c2c0f68163034e51cc47c8854805b3e9c8c18f308053118c3a4800309fa065c014872916e100a62b08fa71e623b9c3e68740801b029400f809d08c602642b0802b00361d2400180190e5200a420088e7005a009c0068de2804f1d245b887470e0a01c2006c2ab0e92239c20084e7001a000c013402d88c61d2400184fd16e100a600d802b0132007c00c87290ac21d24001840111ce01646e381a7005a00a45b840598056006c04c809d003e029400c807b1e061d2447382ab08ee1ca42b08003007a027c3d5882528e60164785407b8032) (ReplayFast.packedGroup 6 0x163475a8063186e0144273914f00e201a475b8075288901c69c5882f0af6546a031c00306523dec82481e322bd00c60018079000a00c46238481105e20d43d68827275a3a0c0018e99000601e40448e9b0aba013e39480628063017c0438505000601e49fa911d034603bc12c82ab0112174c01c8415087e01c402e93e70276053401593b1105e09a42ed858d0f5a2bec8d691a1129e4eb409e93c1006203440278eaa811319dc061407184b20aac2e9800300721024624938b00e220bc416813b0ae60b2c2ed90ef16222e2429c86492a7d021e043805e80e309641558463271620bc165951b0a2e01c2043c5d30006105421f903904b20aac2e9803918924e2c2c6882f02763ad416585db1622283a021c04d003600e4042805f000614ac02180870112397c751856922be1e5462b882f1c8a12643d6835d28463942044c5d308c6138420a846d2716311c41782ab2a360b2c21f95311192187c287408788c6000c270856f2a3620bc91c404380be14acaa9803908360964155805708de174c20a843f00ba010c50740859b360ca4041c0031c39013685c8003003601dc041805b007211b4204938b105e1eb440a93ad009a1062041c083206501fe9c5807d905e1eb403dc177275901d60688d66809b13e4940401b815a006c026406785924f9c017c2b1109d006e017801b247a047c7ea402f8006019c6f8802f1fad01c602b846d006a4e2c083882d022a417c9688210800f001c390833280cf006c0518020803b15bc029845d056e48dc2d983a1003a4d5c90a830104ee0a0c10a88990431014603a8460803702b400d804d800a35ba012d2851059006e012801b0081010e2ed913c8037010cabd801b04fe0a9a00dc01b00a1010e026804280a348f46ff404d809a060c8be404d800a1eac82f922f1d01012602885f310da169c21e4043a47a01da020c00300b5009685c802480670cc499f945a804b37c46b08025005f11b4158837c804b0014026401b8306558c8be401980c2236c0388084802b0184049846726224c648b092b500820b6c3ed91af04ba036a006c011008e003400a80610066117400c84330dee479a00cc0110066117400a800d004a15cc00d872123a600648b68de51d7e00ec0654019803200cc00680250ae6004422e80030e42474c00a92a11022006c8b6804300ce381c7018dc51b5e05a40174043800a006600c8f9e805f24ac26e807a803715cc0958193005e006a019c01500c20044023800d056a00cc2198043011217c4213808d010d00ce00a92a10022000c40880331f3e01247d48ebf1f5606048c9807c80933ea49de830f254213fc91b849900fa37a47dc8f990562012203ec5570d5100ce85c803280ab155c269807e8067006400880152542000c40892a1277a00cc02a8e190aae134c91b849908fa05bc6e44055800a3802019c2b3000a23340c1816b1e45006600a92a1000620447f690190a06406a00ac015015a3e7c00ac0152556004200ac00d0022000c00a803322da00942b9845f0e42474c00d8055000a11bc00c800508de019e1598355119900ce0018015006601567408005002900ce85c8055000a00ca02ac2b3000a11bc4498ff88067381c2ec938a802b0044006800308be009400a916d0e4215cc8e9801b1dbe3a2c70582b3007605f4794809f0f661fc422c892b1fe9006e25794fe802b3a2c00180152172382a00ad0150306026405d4011802a004405640159f3e004600a916d002200cc00d92a10022019c0028cbb1f82015423581db1f89019e0088fc88037004400a916d003600140338dec803700548b6801b0023004400a807d22da01da03ec011013a0052008c03d002201f400292a10006204400a916d0046309a03ec0150022118c03e92ef051a16a401e808b1e52139c0c48c8f037653a42f6853324b244ec296407d8022000c03080450f062f02008c03d0022000c05e407988d60322033ce71013201360018fc48067023c6f74015a17200540268033000a3efa019c04d00664a8400a800d00ce010c6f880051f820ef47644067809a005404780150066013400192a128c20f9c05b404d80664a8400a8003009a31744408e16809b00cc9508003002a0134985800d00ce010c339807d00f238aca2e8db680fb38a46488dba80cf00cc9508003002a013498584350292539a026c015001a001401980032542202c02680430ce63b6c00284a1113a21fc2b1900e809b00cc00a83e72542000c40581db000a161476e4033806637c40198e750006031c019c003002a00cc6cd84fb0902176470e4033802a000c15894568033381c2ec8480802b006400184670066064400a402f8ef2520200cc019005e37bc02692a11f9a000c03e8fd0809b00bc00dcdef003639ca017c00d00321d24012802f00861d24950857503aa12dc4b48a1480870184021812b290d00be7058019005e0abc832909722a100be00188eb057e3a3a012c0030cf5006600c8fc88037000c05c4019801a0064339901c8033006470582af07ce25a49f140199c160046001901b0d323a2a006c00d1f2a00147cf800d8032006c9508011001a4a84012401b8036029400c401b800602ac00c80051ffe0b0c0174019800600443a4801b003201348b692bf07c6406c059806100ce27fa059cd991c7623ac01f404d803200443a48e8b2542))) (q (q (ReplayFast.packedGroup 6 0xfa007c027000202c4016800d00320b04157800f00264afc017817d17621ecc3d587f12a120132007c2af006a11dc269928928b2003c92340218126064c8b8841f22210006000802d01620abc018803d28b200763d987f127360dec6a9892b006d00060588001002200c401e802d004e11dc01c801d00c2008400f880505820abca2c85cf0fee0bb43d785d7102e1b92010c04508ee00f42048025004216a4146860f055e51643d987ab0f5e1fc41e683b30f864e6c83e80370016086c10f821d0472091c017832102e2036406a8411022d00760588031005a006423b8011007a1024157945925121ecc26e87f1006e4e6c83e837b00123acc00e4039804e00c404d8012800300c4058802d001a00640008027007211dc01e8409055e516494487b309ba1fc4026c03719824e6a01cc031081200b4000802708ee003400c80b10026134c9444001806200f4058802d038e00041db895f0582099c0264001805a02c40188097055e013c01b81bf000200e424e404f806217bc009404d9f0600da00ed25b005d001e22f80530b6648dc00e82b7000e4d5c0208641027a1c6c2fb404ba92e146422d404789ce025422d813f06b9010e1598bb08083091491f8248800300044b440398002105a01bc0011e5100ce0008cee806300047e4402f80023b7a016c001203500a6000901c804b00046744021800233b200fc0012031006e0008fec803300046ba401780023a2a00ad47d10461f04971401380024052008c0011ec1001670580018082000403580188003001400b82510022005400c8005002600040018e650052006c1f486731d11005600c801f0062004a008c01f0032004c2e98015002e040402f8010803342e403b401380820064010803d2a0e004a010c013004224d49c54021802e004c17180468033004c03580188027008423690b90102004c6f24021802a3e24009c017278a04bc0098001004201fc6cd40238446201a009c0170066005c000812f1cb2005c1428037056e005421a8017008a004a010c017025e007e0008022802745dc9544001800219c485c801280030004010401380063874000c06721724e2c2ec8de527ce0004164802e800300e49c5882d20be007c2c68c490002004a00fc039003e4e2c416905f105e1fb415b8017278a0a142378c6d235a086c30782c9004a269415484d1034606941bd815b1b91007e00f80d70059007e00a8f51005a007c01e8015002e004415b82850086000c371804508de02ac02e805f177a1634122813d2832095200cd0b9003100b600b802d008f003436c40438cee4d4a010c003004100e600b93c5003100de00a9535002d00ce0068f4c8047005473a4021802a3f5a00fc005002a3ef200ccdf1002b000c02d8005002a4afc00f90b90031007e00b8015199e01ba00cd38b105e1eb43f68019040637fa00dc2dd2605006600b800d020237848868eba802b00147fc80051ffe00142368017003604bc0068101002a008c0104015802e006c097846d001a011c00a90af24060064901815d002e00342bb90af063a040400f89fb0c5201541f08f988043005c006831d020224ec6f0401b8042016c00d8017001a4a2c00b401b803600cc002831d020224ec7324023804652ea019c10108da00149a385d91f29006e080846d1072006a016c005002e4f146ff401b8202006c00b93c50141006e00b93c508da01dc9a39381105a000482f8012802f42e40208017003600140358dfe805709c401b851c802f42e400180171b0600ac00b8d28805701ac0164017802e0ab401590b90086020a015c01700721024236938b00564ec441788350ff621ec358860f006612243d040338fda0b0464f8f4105da175c0194043817e005a019c0330c161e84328864f0df215fc40040338d9a1b3c32940318ba6017a016c005002e35ba003c675000d005e056804d023e00c4026801b0072000c0218017000a2044019822708fe20bc41a87ad102a21ec413841b00f600141138003082a380c7038e090e5200b433a8e0507ca1d842ea943a8067000c40880050cee012c6ff401780861054080801704fe10e4001881108c610542408c47105e0aac3d682cb275a1c6c63083890732279a00bc003002e010c20a810104fe10e40278e1f1c32157470d80331bfd013e00186770e4215cc1fc878f0f161d1c027835b12c9013e2b9819329fe5244754404b8e420a4c2aa847f0f6e39b2021c04300ee14ac002916917e601ea021c4e108c6000c0809121076e15bc4528cb1222e149416786c505bd00962048025271500c6026801b0062119402780430572065c031804b014e02a40ae805102363a541e894a70abe301c2c688371d6a1f845df8e5280c7482c72c40519c820d7c719404f809a00c400d920b0086396415c8197026a0ae40cb88fd09c211940488415009602a4727837f08b6525c526843f0cea293a021c01b009a00c490580030572065c19480390086106424c8f711dda046c8919433241e3ce2021c46f1026206c40b905f0f5220c488e92bb023a3dc2018c04d0036010c042800300f200c40288063009e397c03e94a6809f018c0018079007231249c5858d105e20d462387ad104e0aac9d68eb500d205dc0278e6080d3157c20340638006397403f8ea080a3118c001803900ae09649fa82ab223a554c0d184190836) (ReplayFast.packedGroup 4 0x64004d2ab003e000c01680150035001e00380090f761e9c94c80108013000c917802c800f003c0048017001e002402b80070162420c3dc87ad0019001e01982b50016000c004806d019a02ac003400b8016008400e80b080430264007401d818200c200bc01320c24ed2005c003005a0b24005400f800600b2005c003005a003c004847b21561ee43d693b50026002423d800b056a000c03680cd015600c40588033000d003e0018009003e00ac016400d82fa010a005c03b215604443dc87ad102a02bc9d640098032000c016800900624aac00d8015003d002600c800d050a105406691fd086a011415b88ff2551000600b8001005a002c004800104fe0adc04982b50066003c02980210b6648dc18191e100460102007d20b000a0ac4231812f0126073421f803706fe012c5894009800200b4004800b854e006a004c0090562000413f801f002600b40978019006a060c04f87ab103a0cc400d40018002002685c8004800300b4000800f00660ad405882af012648dc21180130012004400e948a801302c40068019006a0abc1609237093216cc029880528b21e943d987ab0f5e1fc43e1907d0012002c10d807304d2091c19081832a12036401b81bf005d003e00080b1005a009c0078011246e126416082af00b2004c95f802f07c2)) (q (ReplayFast.packedGroup 2 0x3c06b80090061003600780990161002e00c800f00160054322800d0062117c9b28027056a00cc024801b0026005c2558095003a0aac2cd8029161215d40328c82803b11ec8a183610f562074a55864728ed0036abd800c802f00d400987d9006d00560178007800e0036018800b8006035c0164007800e) (q (ReplayFast.packedGroup 1 0x3c055800b006e48bc3dc87ad0d76004c95f80310626017a005c0090016001c01781bf0022006401982b5001e48bc3dc87ad26de004c23180468013) (ReplayFast.packedGroup 0 0x140018000800b42e4002800d0012006401a8007005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30970 : (runProg 6 (evenMask 217) (s30970,get4 s30970 0) p30970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h54 h56 h72 h82 h85 h94 h99 h103 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R (R (R Z7781 u44 44) u99 99) u108 108),(R u1 Z3 1)⟩,⟨Z809,(R (R Z4856 u8 8) u72 72),Z809,Z809⟩,⟨(R Z1656 u94 94),(R (R Z6076 u44 44) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2695,(R Z7003 u99 99),Z2695,Z2695⟩⟩,⟨⟨Z182,Z3839,Z182,Z182⟩,⟨Z1025,Z5099,Z1025,Z1025⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6289,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2923 57),(R (R (R Z7138 u44 44) u99 99) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4156,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1245,(R Z5379 u36 36),Z1245,Z1245⟩,⟨Z2348,(R (R Z6645 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R Z7298 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4759 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1489,(R (R Z5779 u36 36) u56 56),Z1489,Z1489⟩,⟨(R u57 Z2493 57),(R (R Z6863 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3309,Z7485,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7806 u104 104),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4882 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1759,(R Z6134 u99 99),Z1759,Z1759⟩,⟨(R u118 Z2784 118),Z7022,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R Z294 u72 72),Z3887,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5132,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2135,(R Z6458 u99 99),Z2135,Z2135⟩,⟨(R u121 Z2945 121),Z7165,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4308,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1307,(R Z5466 u36 36),Z1307,Z1307⟩,⟨Z2371,Z6719,Z2371,Z2371⟩,⟨(R u118 Z3198 118),(R (R Z7362 u99 99) u104 104),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4781 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1512 30),(R Z5871 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u118 (R u82 Z2574 82) 118),Z6897,(R u118 (R u82 Z2574 82) 118),(R u118 (R u82 Z2574 82) 118)⟩,⟨Z3343,(R Z7661 u104 104),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7835,(R u65 Z62 65)⟩,⟨(R u82 Z930 82),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1879 37),Z6194,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u118 Z2804 118),Z7048,(R u118 Z2804 118),(R u118 Z2804 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4002 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1152 21),Z5159,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,(R (R Z6544 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z7232,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,Z4546,Z621,Z621⟩,⟨(R u91 Z1383 91),(R Z5588 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,(R (R Z6757 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3259,Z7386,Z3259,Z3259⟩⟩,⟨⟨Z755,(R (R (R Z4803 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨(R u27 Z1566 27),Z5969,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,Z6920,Z2616,Z2616⟩,⟨Z3390,(R Z7736 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),Z5073,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1938 101),Z6245,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2855 u103 103),Z7081,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z495,(R (R (R Z4034 u8 8) u56 56) u72 72),Z495,Z495⟩,⟨(R Z1200 u85 85),Z5184,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2304 101),(R Z6597 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3074,(R Z7266 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z673,(R Z4712 u56 56),Z673,Z673⟩,⟨(R u27 Z1403 27),(R Z5714 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2445,(R (R Z6841 u44 44) u108 108),Z2445,Z2445⟩,⟨(R Z3289 u56 56),(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z777,(R (R (R Z4834 u8 8) u56 56) u72 72),Z777,Z777⟩,⟨(R u30 Z1620 30),Z6026,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2677,(R Z6973 u99 99),Z2677,Z2677⟩,⟨Z3475,Z7758,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R Z7786 u99 99),(R u1 Z10 1)⟩,⟨Z816,(R (R (R Z4862 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6084,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,(R Z7008 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R Z190 u72 72),Z3859,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u82 Z1029 82),Z5109,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u57 Z2070 57),(R Z6316 u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),(R Z7144 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4170,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1251 u72 72),Z5431,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2354 u38 38),Z6654,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),Z7303,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z701,(R (R Z4763 u8 8) u72 72),Z701,Z701⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5787 u36 36),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2529 121),Z6872,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3313,(R (R Z7645 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7811 u104 104),(R u65 Z30 65)⟩,⟨(R u82 Z913 82),(R (R Z4886 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1763,(R (R Z6142 u44 44) u108 108),Z1763,Z1763⟩,⟨(R u118 Z2792 118),Z7029,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z298,(R (R Z3978 u8 8) u72 72),Z298,Z298⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5138 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2150,(R (R Z6465 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2949 57),Z7182,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z596,Z4372,Z596,Z596⟩,⟨(R u82 Z1353 82),(R Z5470 u36 36),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2378,(R (R Z6724 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3219,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z729,(R (R Z4787 u8 8) u72 72),Z729,Z729⟩,⟨(R u30 Z1518 30),(R Z5918 u99 99),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u118 (R u82 Z2580 82) 118),Z6902,(R u118 (R u82 Z2580 82) 118),(R u118 (R u82 Z2580 82) 118)⟩,⟨Z3359,(R (R Z7667 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7848,(R u65 Z66 65)⟩,⟨(R u82 Z934 82),(R (R Z4903 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1890 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2821,Z7058,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1164 21),Z5165,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2219 u108 108),(R (R Z6570 u99 99) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7248 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4572 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1388 91),(R Z5604 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,Z6763,Z2427,Z2427⟩,⟨Z3264,(R Z7425 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z760,(R (R (R Z4809 u8 8) u56 56) u72 72),Z760,Z760⟩,⟨(R u91 Z1580 91),(R Z5994 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2641 u99 99),(R (R Z6925 u44 44) u108 108),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3432,(R (R (R Z7741 u44 44) u104 104) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5083,Z989,Z989⟩,⟨(R u37 Z1959 37),(R (R Z6265 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u118 Z2886 118),(R (R Z7111 u44 44) u108 108),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z499,(R (R Z4042 u8 8) u72 72),Z499,Z499⟩,⟨Z1206,Z5190,Z1206,Z1206⟩,⟨(R u101 Z2313 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3096,(R Z7271 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u30 Z677 30),Z4724,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1423 91),Z5737,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2455,Z6846,Z2455,Z2455⟩,⟨Z3294,(R Z7467 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z783,(R (R Z4840 u8 8) u72 72),Z783,Z783⟩,⟨Z1626,Z6037,Z1626,Z1626⟩,⟨Z2682,Z6977,Z2682,Z2682⟩,⟨Z3515,Z7765,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R Z7793 u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z825 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6096,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7012 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3863,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1033,(R Z5117 u36 36),Z1033,Z1033⟩,⟨(R u121 Z2102 121),(R (R Z6322 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R Z7151 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4180,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5443,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2359,Z6666,Z2359,Z2359⟩,⟨Z3158,Z7338,Z3158,Z3158⟩⟩,⟨⟨Z708,(R (R Z4767 u8 8) u72 72),Z708,Z708⟩,⟨(R u30 Z1504 30),Z5850,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2555,Z6884,Z2555,Z2555⟩,⟨Z3317,Z7650,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7819 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u82 Z921 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1789 u36 36),Z6150,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 Z2796 118),Z7036,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3986 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5146,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2162,Z6473,Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z608,Z4512,Z608,Z608⟩,⟨(R u27 Z1368 27),Z5500,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2382,Z6729,Z2382,Z2382⟩,⟨Z3239,(R Z7375 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z742,(R (R Z4794 u8 8) u72 72),Z742,Z742⟩,⟨(R u30 Z1522 30),Z5954,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u118 (R u82 Z2585 82) 118),(R Z6909 u104 104),(R u118 (R u82 Z2585 82) 118),(R u118 (R u82 Z2585 82) 118)⟩,⟨Z3376,(R (R Z7672 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),Z5041,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z6214,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2830 u56 56),Z7066,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z472,(R (R Z4018 u8 8) u72 72),Z472,Z472⟩,⟨Z1183,Z5175,Z1183,Z1183⟩,⟨Z2276,(R Z6578 u99 99),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7252,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z660,(R Z4582 u36 36),Z660,Z660⟩,⟨(R u91 Z1392 91),Z5656,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2433 u103 103),Z6774,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3270,(R (R Z7446 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z768,(R (R Z4814 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1590 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2646 u99 99),Z6930,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3446,(R Z7746 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3792,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1008,Z5087,Z1008,Z1008⟩,⟨(R u37 Z1969 37),Z6269,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2894,(R Z7128 u99 99),Z2894,Z2894⟩⟩,⟨⟨Z507,Z4124,Z507,Z507⟩,⟨(R (R Z1226 u8 8) u56 56),Z5297,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2322 101),(R Z6605 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3102 u108 108),Z7278,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z682,(R (R Z4734 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1427 91),(R Z5749 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,(R Z6852 u99 99),Z2471,Z2471⟩,⟨Z3300,(R (R Z7472 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z790,(R (R (R Z4845 u8 8) u56 56) u72 72),Z790,Z790⟩,⟨Z1642,Z6054,Z1642,Z1642⟩,⟨Z2686,(R (R Z6994 u44 44) u108 108),Z2686,Z2686⟩,⟨Z3524,(R (R Z7771 u99 99) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u65 Z22 65)⟩,⟨(R Z829 u72 72),(R (R Z4874 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6104,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u118 (R u101 Z2734 101) 118),(R (R Z7017 u44 44) u108 108),(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3874,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1044 21),Z5127,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2117,Z6329,Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z570,Z4242,Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5457,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2366,Z6700,Z2366,Z2366⟩,⟨Z3187,(R (R Z7355 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4776 u8 8) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1508 30),(R Z5857 u56 56),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2567 u18 18) u54 54),(R Z6893 u104 104),(R (R Z2567 u18 18) u54 54),(R (R Z2567 u18 18) u54 54)⟩,⟨Z3326,(R Z7655 u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R (R Z7825 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u82 Z925 82),(R (R Z4895 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6172,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u118 Z2800 118),Z7043,(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3994 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u118 Z1137 118),(R Z5152 u36 36),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2166 u108 108),(R Z6534 u99 99),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),Z7228,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4538 u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1379 91),Z5508,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z6748,Z2398,Z2398⟩,⟨Z3251,(R (R Z7381 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨Z751,(R (R Z4799 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1554 27),Z5962,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2597,Z6913,Z2597,Z2597⟩,⟨Z3384,Z7680,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),Z5067,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),Z6226,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2839,(R (R Z7075 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z484,(R (R Z4026 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1195 u85 85),Z5180,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2285 37),(R Z6585 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7257 u99 99) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,(R Z4660 u56 56),Z669,Z669⟩,⟨(R u27 Z1398 27),(R Z5667 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,(R Z6821 u104 104),Z2438,Z2438⟩,⟨Z3277,(R (R Z7453 u99 99) u104 104),Z3277,Z3277⟩⟩,⟨⟨Z773,(R (R Z4826 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1597 91),Z6009,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,(R (R Z6939 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3463,(R (R Z7753 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R u82 Z1018 82),Z5093,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1973 37),Z6280,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2903,Z7133,Z2903,Z2903⟩⟩,⟨⟨Z511,Z4144,Z511,Z511⟩,⟨Z1234,(R Z5369 u56 56),Z1234,Z1234⟩,⟨Z2336,(R (R Z6630 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u57 Z3117 57),Z7283,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z686,(R (R Z4753 u8 8) u72 72),Z686,Z686⟩,⟨Z1446,(R Z5773 u36 36),Z1446,Z1446⟩,⟨(R Z2485 u104 104),(R Z6858 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3304,Z7478,Z3304,Z3304⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1652,(R Z6068 u99 99),Z1652,Z1652⟩,⟨Z2691,Z6999,Z2691,Z2691⟩,⟨Z3547,(R (R (R Z7776 u44 44) u99 99) u108 108),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7782 u99 99),(R u1 Z5 1)⟩,⟨Z810,(R (R Z4857 u8 8) u72 72),Z810,Z810⟩,⟨Z1657,Z6078,Z1657,Z1657⟩,⟨Z2696,(R Z7004 u99 99),Z2696,Z2696⟩⟩,⟨⟨Z187,Z3840,Z187,Z187⟩,⟨(R u82 Z1026 82),Z5100,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6301,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),(R Z7140 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4160,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1248 u72 72),(R Z5404 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2350 u38 38),(R (R Z6646 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R Z7299 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4760 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5780 u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u57 Z2497 57),(R (R Z6867 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3310,Z7488,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7807 u104 104),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4883 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1760,(R Z6136 u99 99),Z1760,Z1760⟩,⟨(R u118 Z2788 118),Z7023,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z295 u72 72),Z3891,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5135,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2137,(R Z6460 u99 99),Z2137,Z2137⟩,⟨Z2946,Z7172,Z2946,Z2946⟩⟩,⟨⟨(R Z589 u44 44),Z4322,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1331 u18 18),(R Z5467 u36 36),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2374,Z6721,Z2374,Z2374⟩,⟨(R u118 Z3201 118),(R Z7364 u99 99),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z724,(R (R Z4782 u8 8) u72 72),Z724,Z724⟩,⟨(R u30 Z1513 30),Z5874,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u82 Z2577 82),Z6899,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3351,(R Z7662 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7836,(R u65 Z63 65)⟩,⟨(R u82 Z931 82),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1880 37),Z6196,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2805 118),Z7049,(R u118 Z2805 118),(R u118 Z2805 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4004 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1158,(R Z5161 u56 56),Z1158,Z1158⟩,⟨(R Z2193 u44 44),Z6546,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),Z7233,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4550,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1384 91),Z5591,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z6758,Z2414,Z2414⟩,⟨Z3260,Z7387,Z3260,Z3260⟩⟩,⟨⟨Z757,(R (R Z4804 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1570 27),Z5982,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,Z6922,Z2621,Z2621⟩,⟨Z3415,(R Z7737 u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z5076,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6254,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R Z2856 u103 103),Z7108,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z496,(R (R (R Z4036 u8 8) u56 56) u72 72),Z496,Z496⟩,⟨Z1201,(R Z5187 u56 56),Z1201,Z1201⟩,⟨(R u101 Z2307 101),(R Z6598 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3075 u44 44),(R Z7267 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u30 Z674 30),(R Z4716 u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1404 27),(R Z5734 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,Z6842,Z2449,Z2449⟩,⟨Z3291,(R Z7462 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z778,(R (R Z4836 u8 8) u72 72),Z778,Z778⟩,⟨(R u30 Z1621 30),Z6030,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2679,(R Z6974 u104 104),Z2679,Z2679⟩,⟨Z3508,Z7761,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7787 u99 99),(R u1 Z15 1)⟩,⟨Z819,(R (R (R Z4863 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6086,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2712 37),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z191,Z3860,Z191,Z191⟩,⟨(R u82 Z1030 82),Z5113,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u121 Z2093 121),(R Z6317 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4172,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1252 u72 72),Z5432,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2355 u38 38),Z6657,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7335 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z702,(R (R (R Z4764 u8 8) u56 56) u72 72),Z702,Z702⟩,⟨(R u30 Z1501 30),(R Z5847 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2537,Z6873,Z2537,Z2537⟩,⟨Z3314,Z7646,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7814 u104 104),(R u65 Z31 65)⟩,⟨(R u82 Z914 82),(R (R Z4887 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1786 u36 36),(R (R Z6143 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 Z2793 118),Z7030,(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u72 72),Z300,Z300⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨Z2152,(R (R Z6466 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2950 57),Z7186,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z602,(R Z4456 u56 56),Z602,Z602⟩,⟨(R Z1356 u94 94),(R Z5471 u36 36),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2379,Z6725,Z2379,Z2379⟩,⟨Z3233,(R Z7371 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z732,(R (R (R Z4789 u8 8) u36 36) u72 72),Z732,Z732⟩,⟨(R u30 Z1519 30),Z5930,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u82 Z2582 82),Z6905,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3372,(R (R Z7668 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3742,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z935 82),(R Z4917 u56 56),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1891 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,(R Z7059 u99 99),Z2824,Z2824⟩⟩,⟨⟨Z455,(R (R (R Z4012 u8 8) u36 36) u72 72),Z455,Z455⟩,⟨Z1180,Z5171,Z1180,Z1180⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6572 u99 99) u104 104),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7249 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4574 u36 36) u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1389 91),Z5606,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2429 u103 103),(R Z6771 u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3265,(R Z7426 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z761,(R (R Z4810 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1584 91),(R Z5996 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z6926,Z2642,Z2642⟩,⟨Z3433,(R Z7742 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3784,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z995,(R Z5084 u56 56),Z995,Z995⟩,⟨(R u37 Z1960 37),(R (R Z6266 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u118 Z2887 118),Z7112,(R u118 Z2887 118),(R u118 Z2887 118)⟩⟩,⟨⟨Z501,(R (R Z4044 u8 8) u72 72),Z501,Z501⟩,⟨Z1212,Z5191,Z1212,Z1212⟩,⟨(R u101 Z2316 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3099 u108 108),(R (R Z7274 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z679 30),Z4726,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1424 91),(R Z5739 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2458 u44 44),Z6847,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3296,(R (R Z7468 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z784,(R (R Z4842 u8 8) u72 72),Z784,Z784⟩,⟨Z1631,Z6038,Z1631,Z1631⟩,⟨Z2683,Z6980,Z2683,Z2683⟩,⟨Z3517,Z7768,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7796 u99 99),(R u65 Z19 65)⟩,⟨Z826,(R (R (R Z4867 u8 8) u36 36) u72 72),Z826,Z826⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6098,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7014 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3864,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1034,Z5120,Z1034,Z1034⟩,⟨(R u121 Z2106 121),(R (R Z6324 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z560,Z4182,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5444 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2361,Z6669,Z2361,Z2361⟩,⟨(R u30 Z3174 30),Z7339,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z710,(R (R Z4772 u8 8) u72 72),Z710,Z710⟩,⟨(R u30 Z1505 30),Z5851,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2563 u18 18) u54 54),Z6885,(R (R Z2563 u18 18) u54 54),(R (R Z2563 u18 18) u54 54)⟩,⟨Z3319,(R (R Z7652 u99 99) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R (R Z7821 u44 44) u108 108),Z35⟩,⟨(R u82 Z922 82),(R (R Z4892 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1860,Z6162,Z1860,Z1860⟩,⟨(R u118 Z2797 118),Z7037,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3988 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u30 Z1109 30),(R Z5148 u36 36),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2163,Z6478,Z2163,Z2163⟩,⟨(R u57 Z2955 57),Z7196,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z612,(R Z4514 u36 36),Z612,Z612⟩,⟨(R u27 Z1369 27),(R Z5505 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2388,Z6730,Z2388,Z2388⟩,⟨Z3245,(R Z7376 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z747,(R (R (R Z4795 u8 8) u56 56) u72 72),Z747,Z747⟩,⟨(R u30 Z1525 30),Z5956,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u118 (R u82 Z2586 82) 118),(R (R Z6910 u44 44) u108 108),(R u118 (R u82 Z2586 82) 118),(R u118 (R u82 Z2586 82) 118)⟩,⟨Z3378,Z7673,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3750,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z954 27),Z5058,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z6217,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2831 u56 56),Z7067,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z475,(R (R Z4020 u8 8) u72 72),Z475,Z475⟩,⟨Z1184,Z5176,Z1184,Z1184⟩,⟨(R u37 Z2278 37),(R Z6580 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7253,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4614,Z665,Z665⟩,⟨(R u91 Z1393 91),Z5657,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2434 u103 103),(R Z6785 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3271,Z7448,Z3271,Z3271⟩⟩,⟨⟨Z770,(R (R (R Z4816 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨(R u91 Z1591 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,Z6931,Z2647,Z2647⟩,⟨Z3447,(R Z7747 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3799,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1011 u18 18),Z5088,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1970 37),Z6270,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u118 Z2896 118),(R Z7129 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z508,Z4126,Z508,Z508⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5309 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2325,(R Z6612 u104 104),Z2325,Z2325⟩,⟨(R Z3103 u108 108),Z7279,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4739 u8 8) u72 72),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1428 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2477,(R Z6855 u99 99),Z2477,Z2477⟩,⟨Z3301,(R (R Z7473 u44 44) u108 108),Z3301,Z3301⟩⟩,⟨⟨Z793,(R (R Z4846 u8 8) u72 72),Z793,Z793⟩,⟨Z1649,Z6062,Z1649,Z1649⟩,⟨Z2687,Z6995,Z2687,Z2687⟩,⟨Z3525,(R (R Z7772 u99 99) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u65 Z23 65)⟩,⟨Z830,(R (R Z4876 u8 8) u72 72),Z830,Z830⟩,⟨(R (R Z1735 u36 36) u38 38),Z6106,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7018 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3875,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1046 21),(R Z5128 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2122,Z6341,Z2122,Z2122⟩,⟨(R u121 Z2942 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z576,Z4246,Z576,Z576⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5461,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,Z6712,Z2367,Z2367⟩,⟨(R u118 Z3192 118),Z7357,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4777 u8 8) u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1509 30),(R Z5863 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u118 Z2568 118),(R (R Z6894 u44 44) u108 108),(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3339,(R Z7656 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R (R Z7826 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u82 Z926 82),(R (R Z4896 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6185,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u118 Z2801 118),(R Z7045 u104 104),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3996 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u118 (R u82 Z1140 82) 118),(R (R Z5153 u36 36) u56 56),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R Z2167 u108 108),(R Z6536 u99 99),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7229 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4540 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),(R Z5538 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z6749,Z2401,Z2401⟩,⟨Z3252,(R (R Z7382 u44 44) u108 108),Z3252,Z3252⟩⟩,⟨⟨Z752,(R (R Z4800 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1558 27),Z5964,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,Z6915,Z2600,Z2600⟩,⟨Z3385,(R (R Z7733 u99 99) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),(R Z5069 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6228,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2841,Z7076,Z2841,Z2841⟩⟩,⟨⟨Z486,(R (R Z4028 u8 8) u72 72),Z486,Z486⟩,⟨(R Z1196 u85 85),Z5181,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2290 37),(R Z6586 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4664,Z670,Z670⟩,⟨(R u27 Z1400 27),(R Z5670 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2439,(R (R Z6822 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3280,(R (R (R Z7454 u44 44) u99 99) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z774,(R (R Z4827 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1598 91),Z6010,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z6940,Z2662,Z2662⟩,⟨Z3469,Z7754,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z176,Z3824,Z176,Z176⟩,⟨(R u82 Z1019 82),Z5095,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1974 37),Z6285,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2910 u104 104),Z7135,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4150 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1236,(R Z5376 u36 36),Z1236,Z1236⟩,⟨Z2341,(R (R Z6633 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z7285,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4754 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1447,(R Z5774 u36 36),Z1447,Z1447⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6859 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3305,Z7481,Z3305,Z3305⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4852 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1653 u94 94),(R (R Z6073 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2692,Z7000,Z2692,Z2692⟩,⟨Z3550,(R (R (R Z7777 u44 44) u99 99) u108 108),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R Z7783 u99 99),(R u1 Z6 1)⟩,⟨Z813,(R (R Z4858 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1658 u94 94),Z6080,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2698,(R Z7005 u99 99),Z2698,Z2698⟩⟩,⟨⟨(R Z188 u72 72),Z3854,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1027 82),Z5101,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6304,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R Z7141 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4162,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1249,(R Z5408 u56 56),Z1249,Z1249⟩,⟨(R Z2351 u38 38),(R (R Z6648 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R (R Z7300 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z698,(R (R Z4761 u8 8) u72 72),Z698,Z698⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5783 u36 36) u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2511,(R (R Z6868 u44 44) u108 108),Z2511,Z2511⟩,⟨Z3311,(R Z7643 u99 99),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7808 u104 104),(R u65 Z28 65)⟩,⟨(R u82 Z910 82),(R (R Z4884 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1761,(R Z6137 u104 104),Z1761,Z1761⟩,⟨(R u118 Z2790 118),Z7026,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3974 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5136,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2140 u44 44),(R Z6461 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7179 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z592,Z4326,Z592,Z592⟩,⟨(R u82 Z1347 82),(R Z5468 u36 36),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2376,(R Z6722 u99 99),Z2376,Z2376⟩,⟨(R Z3207 u94 94),(R Z7366 u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z726,(R (R Z4783 u8 8) u72 72),Z726,Z726⟩,⟨(R u30 Z1514 30),Z5882,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u118 Z2578 118),Z6900,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3352,(R Z7663 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3721,Z7838,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z932 82),(R (R Z4901 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1885 37),(R Z6198 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,Z7051,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4006 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1160 21),Z5162,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2209,Z6550,Z2209,Z2209⟩,⟨(R u121 Z2980 121),Z7234,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4552,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1385 91),Z5596,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2418,Z6760,Z2418,Z2418⟩,⟨Z3262,Z7390,Z3262,Z3262⟩⟩,⟨⟨Z758,(R (R Z4806 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1571 27),Z5990,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2627,(R Z6923 u99 99),Z2627,Z2627⟩,⟨Z3417,(R Z7739 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),(R Z5078 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1940 101),(R Z6258 u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2857 u103 103),(R Z7109 u99 99),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z497,(R (R Z4038 u8 8) u72 72),Z497,Z497⟩,⟨Z1202,(R Z5188 u56 56),Z1202,Z1202⟩,⟨(R u101 Z2310 101),(R Z6599 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3076 u44 44),(R Z7268 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z675,(R Z4718 u56 56),Z675,Z675⟩,⟨(R u91 Z1421 91),Z5735,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2450,Z6843,Z2450,Z2450⟩,⟨Z3292,(R Z7463 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z780,(R (R Z4838 u8 8) u72 72),Z780,Z780⟩,⟨(R u30 Z1622 30),Z6032,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2680,(R (R Z6975 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3509,Z7762,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7789 u99 99),(R u1 Z16 1)⟩,⟨Z822,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z822,Z822⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6088,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2714 37),(R Z7010 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u82 Z1031 82),Z5115,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u121 Z2096 121),(R Z6318 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R Z7148 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4174 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u72 72),(R Z5433 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2356,Z6660,Z2356,Z2356⟩,⟨(R u121 Z3150 121),(R (R Z7336 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z704,(R (R Z4765 u8 8) u72 72),Z704,Z704⟩,⟨(R u30 Z1502 30),(R Z5848 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2541,Z6877,Z2541,Z2541⟩,⟨Z3315,Z7647,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7817 u104 104),(R u65 Z32 65)⟩,⟨(R u82 Z918 82),(R (R Z4888 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1787 u36 36),Z6145,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 Z2794 118),Z7032,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3982 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z5144 u56 56),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨Z2160,Z6469,Z2160,Z2160⟩,⟨(R u57 Z2951 57),(R Z7193 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z603,Z4468,Z603,Z603⟩,⟨(R u27 Z1362 27),(R Z5472 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2380,Z6726,Z2380,Z2380⟩,⟨Z3234,(R Z7372 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z733,(R (R Z4792 u8 8) u72 72),Z733,Z733⟩,⟨(R u30 Z1520 30),Z5938,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u82 Z2583 82),Z6907,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3373,(R (R Z7669 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z4992 u36 36),Z936,Z936⟩,⟨(R u101 Z1892 101),Z6209,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2827 u56 56),(R Z7060 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4014 u8 8) u72 72),Z459,Z459⟩,⟨Z1181,Z5172,Z1181,Z1181⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R (R Z6574 u44 44) u99 99) u108 108),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7250 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,(R (R Z4576 u36 36) u56 56),Z647,Z647⟩,⟨(R u91 Z1390 91),(R Z5615 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2430 u103 103),(R (R Z6772 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3267,(R (R Z7427 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z764,(R (R Z4811 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1585 91),(R Z5997 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2644 u99 99),Z6927,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3441,(R Z7743 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨Z1006,Z5085,Z1006,Z1006⟩,⟨(R u37 Z1961 37),(R (R Z6267 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u118 Z2889 118),Z7113,(R u118 Z2889 118),(R u118 Z2889 118)⟩⟩,⟨⟨Z504,(R (R Z4046 u8 8) u72 72),Z504,Z504⟩,⟨(R (R Z1224 u8 8) u56 56),Z5192,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3100,(R (R Z7276 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z680,Z4728,Z680,Z680⟩,⟨(R u91 Z1425 91),(R Z5747 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2464,(R (R Z6848 u99 99) u104 104),Z2464,Z2464⟩,⟨Z3297,(R (R Z7469 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z787,(R (R Z4843 u8 8) u72 72),Z787,Z787⟩,⟨Z1640,Z6040,Z1640,Z1640⟩,⟨Z2684,(R Z6992 u99 99),Z2684,Z2684⟩,⟨Z3519,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R Z827 u72 72),(R (R Z4869 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨(R u118 (R u101 Z2729 101) 118),(R Z7015 u104 104),(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3866,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1035,(R Z5123 u56 56),Z1035,Z1035⟩,⟨(R u121 Z2109 121),Z6325,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z4184,Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5452,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2362,Z6682,Z2362,Z2362⟩,⟨(R Z3179 u54 54),(R Z7353 u99 99),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z712,(R (R (R Z4774 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨(R u30 Z1506 30),Z5852,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2564 u18 18) u54 54),Z6891,(R (R Z2564 u18 18) u54 54),(R (R Z2564 u18 18) u54 54)⟩,⟨Z3321,(R (R (R Z7653 u44 44) u99 99) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R (R Z7822 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u82 Z923 82),(R (R Z4893 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6168,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u118 Z2798 118),Z7038,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3990 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u82 Z1133 82),(R Z5150 u36 36),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2164 u108 108),Z6485,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2956 57),Z7198,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4516 u36 36),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1377 27),Z5506,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z6731,Z2389,Z2389⟩,⟨Z3246,(R (R Z7377 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z749,(R (R Z4796 u8 8) u72 72),Z749,Z749⟩,⟨(R u30 Z1526 30),Z5958,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u82 Z2587 82),Z6911,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3380,Z7674,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R u91 Z964 91),Z5065,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),Z6220,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2834,Z7072,Z2834,Z2834⟩⟩,⟨⟨Z480,(R (R Z4022 u8 8) u72 72),Z480,Z480⟩,⟨Z1193,Z5177,Z1193,Z1193⟩,⟨(R u37 Z2281 37),(R Z6582 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7255,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4616,Z666,Z666⟩,⟨(R u27 Z1395 27),(R Z5659 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,(R (R Z6786 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3274,Z7449,Z3274,Z3274⟩⟩,⟨⟨Z771,(R (R (R Z4822 u8 8) u56 56) u72 72),Z771,Z771⟩,⟨(R u91 Z1592 91),Z6005,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,Z6936,Z2649,Z2649⟩,⟨Z3449,(R (R Z7748 u44 44) u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3820,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1014,Z5090,Z1014,Z1014⟩,⟨(R u37 Z1971 37),Z6272,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u118 Z2898 118),(R (R Z7130 u44 44) u108 108),(R u118 Z2898 118),(R u118 Z2898 118)⟩⟩,⟨⟨Z509,Z4128,Z509,Z509⟩,⟨Z1229,(R Z5317 u36 36),Z1229,Z1229⟩,⟨Z2329,(R Z6621 u104 104),Z2329,Z2329⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩,⟨⟨Z684,(R (R Z4751 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1429 91),(R Z5771 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6856 u44 44) u104 104) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3302,Z7474,Z3302,Z3302⟩⟩,⟨⟨Z796,(R (R Z4847 u8 8) u72 72),Z796,Z796⟩,⟨Z1650,Z6064,Z1650,Z1650⟩,⟨Z2688,Z6996,Z2688,Z2688⟩,⟨Z3545,(R (R Z7774 u99 99) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u65 Z24 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4878 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1737 u38 38),Z6109,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z7020 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3880,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1051 21),Z5129,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2126,Z6456,Z2126,Z2126⟩,⟨(R u121 Z2943 121),Z7158,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z577,Z4250,Z577,Z577⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5462,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2368,Z6714,Z2368,Z2368⟩,⟨(R u118 Z3195 118),Z7360,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4779 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1510 30),(R Z5869 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u82 Z2571 82),Z6895,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3340,(R Z7658 u99 99),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R (R Z7828 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u82 Z927 82),(R (R Z4897 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6186,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u118 Z2802 118),(R (R Z7046 u44 44) u108 108),(R u118 Z2802 118),(R u118 Z2802 118)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3998 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1148,(R Z5154 u36 36),Z1148,Z1148⟩,⟨Z2168,(R Z6538 u104 104),Z2168,Z2168⟩,⟨(R u121 Z2976 121),(R Z7230 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4542,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1381 91),(R Z5583 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,Z6752,Z2404,Z2404⟩,⟨Z3257,Z7383,Z3257,Z3257⟩⟩,⟨⟨Z753,(R (R Z4801 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1559 27),Z5965,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,Z6916,Z2606,Z2606⟩,⟨Z3386,(R (R (R Z7734 u44 44) u99 99) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z973 91),Z5071,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1936 101),Z6229,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,Z7077,Z2850,Z2850⟩⟩,⟨⟨Z488,(R (R Z4030 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1197 u85 85),Z5182,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2291 37),(R Z6588 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3063,(R Z7263 u99 99),Z3063,Z3063⟩⟩,⟨⟨Z671,Z4672,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5691,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,(R Z6839 u99 99),Z2443,Z2443⟩,⟨Z3283,(R Z7457 u99 99),Z3283,Z3283⟩⟩,⟨⟨Z775,(R (R (R Z4828 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨Z1603,Z6021,Z1603,Z1603⟩,⟨(R (R Z2668 u36 36) u56 56),Z6942,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3470,Z7755,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨Z1021,Z5096,Z1021,Z1021⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6286,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2916 57),Z7136,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4152 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,(R Z5377 u36 36),Z1238,Z1238⟩,⟨Z2342,(R (R Z6636 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z7286,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4756 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R Z5775 u36 36) u56 56),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6861 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3306,Z7482,Z3306,Z3306⟩⟩,⟨⟨Z804,(R (R Z4854 u8 8) u72 72),Z804,Z804⟩,⟨(R Z1654 u94 94),(R (R Z6074 u44 44) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2693,(R (R Z7001 u99 99) u104 104),Z2693,Z2693⟩,⟨Z3564,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R Z7785 u99 99),(R u1 Z9 1)⟩,⟨Z815,(R (R (R Z4861 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1659,Z6082,Z1659,Z1659⟩,⟨Z2699,(R Z7007 u99 99),Z2699,Z2699⟩⟩,⟨⟨(R Z189 u72 72),Z3858,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u82 Z1028 82),Z5103,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u57 Z2067 57),(R Z6313 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),(R Z7143 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4164,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1250 u72 72),(R Z5412 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2353 u38 38),(R (R Z6649 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),Z7301,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z699,(R (R Z4762 u8 8) u72 72),Z699,Z699⟩,⟨(R Z1496 u94 94),(R (R Z5784 u36 36) u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2516 121),Z6869,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,(R Z7644 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7810 u104 104),(R u65 Z29 65)⟩,⟨(R u82 Z911 82),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1762,(R (R Z6141 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u118 Z2791 118),Z7027,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3976 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5137,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2148,(R Z6463 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2948 57),(R (R Z7181 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z593,(R Z4330 u36 36),Z593,Z593⟩,⟨(R u82 Z1348 82),(R (R Z5469 u36 36) u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2377,(R Z6723 u104 104),Z2377,Z2377⟩,⟨Z3211,(R Z7369 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z728,(R (R Z4784 u8 8) u72 72),Z728,Z728⟩,⟨(R u30 Z1515 30),Z5887,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u118 Z2579 118),Z6901,(R u118 Z2579 118),(R u118 Z2579 118)⟩,⟨Z3353,(R Z7665 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z7842,(R u65 Z65 65)⟩,⟨(R u82 Z933 82),(R (R Z4902 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6201 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2819,Z7056,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4008 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1163 21),Z5163,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6564,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),Z7236,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4568 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1387 91),Z5601,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2424,Z6762,Z2424,Z2424⟩,⟨Z3263,Z7394,Z3263,Z3263⟩⟩,⟨⟨Z759,(R (R Z4807 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1572 27),(R Z5993 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2633,(R Z6924 u104 104),Z2633,Z2633⟩,⟨Z3420,(R Z7740 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z5082,Z985,Z985⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z6261 u104 104),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R Z2858 u103 103),(R Z7110 u104 104),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z498,(R (R Z4040 u8 8) u72 72),Z498,Z498⟩,⟨Z1203,(R Z5189 u56 56),Z1203,Z1203⟩,⟨(R u101 Z2311 101),(R Z6600 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3089,(R Z7270 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z676,Z4722,Z676,Z676⟩,⟨(R u91 Z1422 91),Z5736,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2451,Z6844,Z2451,Z2451⟩,⟨Z3293,(R Z7464 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z781,(R (R (R Z4839 u8 8) u36 36) u72 72),Z781,Z781⟩,⟨Z1623,Z6034,Z1623,Z1623⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,⟨Z3512,Z7764,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R Z7790 u99 99),(R u1 Z17 1)⟩,⟨(R Z824 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6094,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7011 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z193 u72 72),Z3862,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1032,Z5116,Z1032,Z1032⟩,⟨(R u121 Z2100 121),(R (R Z6321 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R Z7150 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4178,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨Z2358,Z6665,Z2358,Z2358⟩,⟨Z3155,Z7337,Z3155,Z3155⟩⟩,⟨⟨Z706,(R (R Z4766 u8 8) u72 72),Z706,Z706⟩,⟨(R u30 Z1503 30),(R Z5849 u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2544,Z6883,Z2544,Z2544⟩,⟨Z3316,Z7648,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R (R Z7818 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u82 Z920 82),(R (R Z4889 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1788 u36 36),Z6146,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 Z2795 118),Z7033,(R u118 Z2795 118),(R u118 Z2795 118)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3984 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1098 21),Z5145,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2161,Z6472,Z2161,Z2161⟩,⟨(R u57 Z2952 57),(R Z7194 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z605,(R Z4498 u56 56),Z605,Z605⟩,⟨(R u27 Z1367 27),Z5493,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2381,Z6727,Z2381,Z2381⟩,⟨Z3237,(R Z7373 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z739,(R (R Z4793 u8 8) u72 72),Z739,Z739⟩,⟨(R u30 Z1521 30),Z5946,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u118 Z2584 118),(R Z6908 u99 99),(R u118 Z2584 118),(R u118 Z2584 118)⟩,⟨Z3375,(R (R Z7671 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3746,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u27 Z941 27),(R Z4998 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1893 101),Z6210,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2829 u56 56),(R (R Z7061 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z463,(R (R Z4016 u8 8) u72 72),Z463,Z463⟩,⟨Z1182,(R Z5174 u56 56),Z1182,Z1182⟩,⟨(R Z2222 u99 99),(R (R (R Z6576 u44 44) u99 99) u108 108),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7251,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z648,(R Z4578 u36 36),Z648,Z648⟩,⟨(R u91 Z1391 91),Z5636,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2432 u103 103),Z6773,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3268,(R Z7445 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z765,(R (R Z4812 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1586 91),(R Z5998 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2645 u99 99),Z6928,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3443,(R Z7744 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,⟨Z1007,Z5086,Z1007,Z1007⟩,⟨(R u37 Z1962 37),(R (R Z6268 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2890,Z7116,Z2890,Z2890⟩⟩,⟨⟨Z506,(R (R Z4048 u8 8) u72 72),Z506,Z506⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5264 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),(R (R Z7277 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 Z681 30),Z4730,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1426 91),(R Z5748 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2465,(R (R (R Z6849 u44 44) u99 99) u108 108),Z2465,Z2465⟩,⟨Z3299,(R (R Z7470 u44 44) u108 108),Z3299,Z3299⟩⟩,⟨⟨Z789,(R (R Z4844 u8 8) u72 72),Z789,Z789⟩,⟨Z1641,Z6044,Z1641,Z1641⟩,⟨Z2685,(R Z6993 u104 104),Z2685,Z2685⟩,⟨Z3521,(R (R Z7770 u99 99) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z21 65)⟩,⟨(R Z828 u72 72),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6102,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u118 (R u101 Z2732 101) 118),(R (R Z7016 u44 44) u108 108),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1040,Z5125,Z1040,Z1040⟩,⟨Z2112,Z6328,Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z566,Z4188,Z566,Z566⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5454 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2365,Z6696,Z2365,Z2365⟩,⟨(R u118 Z3186 118),(R Z7354 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z715,(R (R Z4775 u8 8) u72 72),Z715,Z715⟩,⟨(R u30 Z1507 30),(R Z5853 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2565 u18 18),(R Z6892 u99 99),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3322,(R Z7654 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R (R Z7823 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u82 Z924 82),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6170,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u118 Z2799 118),Z7041,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u118 (R u82 Z1134 82) 118),(R Z5151 u36 36),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R Z2165 u108 108),Z6489,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2973 121),Z7200,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4528,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1378 91),Z5507,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,(R (R Z6741 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3247,(R (R Z7378 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z750,(R (R Z4797 u8 8) u72 72),Z750,Z750⟩,⟨Z1553,Z5961,Z1553,Z1553⟩,⟨Z2594,Z6912,Z2594,Z2594⟩,⟨Z3382,Z7676,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z5066,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z6225,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2837,(R Z7074 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z481,(R (R Z4024 u8 8) u72 72),Z481,Z481⟩,⟨Z1194,Z5178,Z1194,Z1194⟩,⟨(R u37 Z2284 37),(R Z6584 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7256,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,(R Z4658 u56 56),Z668,Z668⟩,⟨(R u27 Z1397 27),Z5661,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2437,Z6792,Z2437,Z2437⟩,⟨Z3276,Z7452,Z3276,Z3276⟩⟩,⟨⟨Z772,(R (R Z4823 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1596 91),Z6006,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2651,(R Z6938 u104 104),Z2651,Z2651⟩,⟨Z3462,(R (R Z7752 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3821,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1016 82),(R Z5092 u36 36),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1972 37),Z6274,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u118 Z2900 118),Z7132,(R u118 Z2900 118),(R u118 Z2900 118)⟩⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,⟨Z1232,(R Z5353 u36 36),Z1232,Z1232⟩,⟨Z2330,(R Z6628 u104 104),Z2330,Z2330⟩,⟨(R u57 Z3106 57),Z7282,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4752 u8 8) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1430 91),(R Z5772 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6857 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3303,Z7475,Z3303,Z3303⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4848 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1651,(R Z6066 u99 99),Z1651,Z1651⟩,⟨Z2690,Z6997,Z2690,Z2690⟩,⟨Z3546,(R (R Z7775 u99 99) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7803 u104 104),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1752,Z6130,Z1752,Z1752⟩,⟨(R u118 Z2781 118),(R (R Z7021 u44 44) u108 108),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3881,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1057 21),Z5131,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2134,(R Z6457 u99 99),Z2134,Z2134⟩,⟨(R u121 Z2944 121),Z7161,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z582,Z4280,Z582,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5463,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2369,Z6715,Z2369,Z2369⟩,⟨Z3196,Z7361,Z3196,Z3196⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1511 30),(R Z5870 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u118 Z2573 118),Z6896,(R u118 Z2573 118),(R u118 Z2573 118)⟩,⟨Z3341,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R (R Z7832 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u82 Z929 82),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6188,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u118 Z2803 118),Z7047,(R u118 Z2803 118),(R u118 Z2803 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4000 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1151 21),(R Z5155 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2169 u108 108),(R (R Z6542 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7231 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5587,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,(R Z6756 u104 104),Z2406,Z2406⟩,⟨Z3258,Z7384,Z3258,Z3258⟩⟩,⟨⟨Z754,(R (R Z4802 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1565 27),Z5966,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2613,Z6917,Z2613,Z2613⟩,⟨Z3388,(R Z7735 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z113,Z3762,Z113,Z113⟩,⟨(R u91 Z977 91),Z5072,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6233,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R Z2853 u103 103),Z7080,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4032 u8 8) u72 72),Z491,Z491⟩,⟨(R Z1198 u85 85),(R Z5183 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2299,(R Z6593 u99 99),Z2299,Z2299⟩,⟨(R Z3073 u44 44),(R (R (R Z7265 u44 44) u104 104) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z672,(R Z4710 u56 56),Z672,Z672⟩,⟨(R u27 Z1402 27),(R Z5710 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2444,(R Z6840 u104 104),Z2444,Z2444⟩,⟨(R Z3288 u56 56),(R Z7460 u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z776,(R (R Z4831 u8 8) u72 72),Z776,Z776⟩,⟨Z1606,Z6022,Z1606,Z1606⟩,⟨(R (R Z2672 u36 36) u56 56),Z6972,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3472,Z7757,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z181,Z3835,Z181,Z181⟩,⟨Z1022,(R Z5098 u56 56),Z1022,Z1022⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6288,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2918 57),(R (R Z7137 u99 99) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4154,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1242,(R (R Z5378 u36 36) u56 56),Z1242,Z1242⟩,⟨Z2345,(R (R Z6640 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 Z3136 121),Z7297,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z689,(R (R (R Z4758 u8 8) u36 36) u72 72),Z689,Z689⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5776 u36 36),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u57 Z2490 57),(R Z6862 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3308,Z7484,Z3308,Z3308⟩⟩,⟨⟨Z806,(R (R (R Z4855 u8 8) u56 56) u72 72),Z806,Z806⟩,⟨(R Z1655 u94 94),(R (R Z6075 u44 44) u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2694,(R (R (R Z7002 u44 44) u99 99) u108 108),Z2694,Z2694⟩,⟨Z3572,(R (R (R Z7780 u44 44) u99 99) u108 108),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30970 ok30970)
