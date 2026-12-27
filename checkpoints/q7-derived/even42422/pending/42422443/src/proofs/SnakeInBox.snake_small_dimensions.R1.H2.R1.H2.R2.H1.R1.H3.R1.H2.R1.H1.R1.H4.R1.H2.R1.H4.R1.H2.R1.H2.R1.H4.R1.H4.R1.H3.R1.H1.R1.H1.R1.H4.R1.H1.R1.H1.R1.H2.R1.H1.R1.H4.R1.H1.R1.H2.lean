import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s17511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9396215820) (lf 57349) (lf 57349)) (node (lf 11611185293) (lf 8781713116566119088160) (lf 11611185293) (lf 11611185293)) (lf 141302345490653) (lf 3227973)) (node (node (lf 9961593105864873598986) (lf 8707493781512778776584) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12953526453) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 6789122479188201341064) (lf 76971183226892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1679555) (lf 8389615723) (lf 1116999922857476160)) (node (node (lf 15100813469) (lf 81369229738004) (lf 15100813469) (lf 15100813469)) (lf 1008923978503880856) (lf 3195139) (lf 7084360459103108497438))) (node (node (node (lf 873787397950718084) (lf 1153002877057654804) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1433769) (lf 655430) (lf 1433769) (lf 1433769)) (lf 1876069) (lf 3342673)) (node (node (lf 5570256915) (lf 8707583853505326350344) (lf 5570256915) (lf 5570256915)) (lf 4362559541) (lf 141303419363565) (lf 13423370396)) (node (node (lf 88521223348365) (lf 8707863078881247084556) (lf 88521223348365) (lf 88521223348365)) (lf 7449747535) (lf 139105067180253) (lf 1135023667417153620)) (node (node (lf 55528894341157) (lf 130851816718356) (lf 55528894341157) (lf 55528894341157)) (lf 16846151899) (lf 3326221) (lf 7084387488397454164012))) (node (node (node (lf 11074117765) (lf 1071944680231256096) (lf 11074117765) (lf 11074117765)) (node (lf 1482931) (lf 14764703824) (lf 1482931) (lf 1482931)) (lf 61029808136231) (lf 3211615)) (node (node (lf 117108525703317) (lf 8707854069482969071624) (lf 117108525703317) (lf 117108525703317)) (lf 8523341855) (lf 1728691) (lf 878304193461829676)) (node (node (lf 52231030448159) (lf 720654011073822734) (lf 52231030448159) (lf 52231030448159)) (lf 22549364817) (lf 141304358887647) (lf 1135033563021803622)) (node (node (lf 3154452519) (lf 1071941381092147226) (lf 3154452519) (lf 3154452519)) (lf 8265136760400524181660) (lf 3522841) (lf 9298023806540972556346))) (node (node (node (lf 13490135177) (lf 974928) (lf 13490135177) (lf 13490135177)) (node (lf 1564851) (lf 130856648556636) (lf 1564851) (lf 1564851)) (lf 1958123) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 81373255860236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1728707) (lf 991351) (lf 1026927929504596020)) (node (node (lf 8191075032088930599054) (lf 8707863079980758712334) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1098999269653364884) (lf 14167680482238421270592) (lf 1144008873822109740)) (node (node (lf 102266259734690) (lf 990879885126402080) (lf 102266259734690) (lf 102266259734690)) (lf 9371954918371161194654) (lf 3424553) (lf 1144046261780856928)))) (node (node (node (node (lf 286727) (lf 1153019920293822476) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 1071946878650204196) (lf 1433647) (lf 1433647)) (lf 141302345490593) (lf 3162439)) (node (node (lf 10805698701) (lf 8707502788712033533960) (lf 10805698701) (lf 10805698701)) (lf 12953526425) (lf 69826438324327) (lf 878307490654584856)) (node (node (lf 10404369013426501148682) (lf 1071933684510670860) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1794255) (lf 16980599003) (lf 117661167542358)) (node (node (lf 1335331) (lf 1071938082557181972) (lf 1335331) (lf 1335331)) (lf 1117015867118911640) (lf 3514795) (lf 1080969474288910366))) (node (node (node (lf 2483101701) (lf 10335182874) (lf 2483101701) (lf 2483101701)) (node (lf 1974447) (lf 14764703814) (lf 1974447) (lf 1974447)) (lf 7315693605) (lf 3490133)) (node (node (lf 14161191059) (lf 8707601867903835865096) (lf 14161191059) (lf 14161191059)) (lf 8389091381) (lf 811091) (lf 136352529350776)) (node (node (lf 720662262378037388) (lf 130851279847436) (lf 720662262378037388) (lf 720662262378037388)) (lf 5302181903) (lf 139104664527069) (lf 1135024766928781398)) (node (node (lf 125906229436579) (lf 738675006653104154) (lf 125906229436579) (lf 125906229436579)) (lf 68725718605909) (lf 3260687) (lf 9371810775139363586092))) (node (node (node (lf 4764803079) (lf 16577232932) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 14898937936) (lf 1482805) (lf 1482805)) (lf 1108016365720846502) (lf 3375461)) (node (node (lf 7822230220957885309074) (lf 8707863076682223829000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325103) (lf 8121131109) (lf 1026927928967725100)) (node (node (lf 52228882882575) (lf 8191093037137563779086) (lf 52228882882575) (lf 52228882882575)) (lf 14430150867) (lf 9445881518900173848766) (lf 1135043458626453624)) (node (node (lf 15503581351) (lf 129752707727386) (lf 15503581351) (lf 15503581351)) (lf 9298167940976408625308) (lf 3326235) (lf 131954818678848))) (node (node (node (lf 221195) (lf 999920075568562268) (lf 221195) (lf 221195)) (node (lf 2023615) (lf 140752387571806) (lf 2023615) (lf 2023615)) (lf 68726792478821) (lf 3473779)) (node (node (lf 18143619751945) (lf 84671790792716) (lf 18143619751945) (lf 18143619751945)) (lf 21744091140) (lf 2040055) (lf 109964250529850)) (node (node (lf 8191210140077751713934) (lf 130851414065166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14967038163) (lf 141304358969537) (lf 1135006072613863476)) (node (node (lf 128655344124066) (lf 1071944679627030560) (lf 128655344124066) (lf 128655344124066)) (lf 1843297) (lf 3408183) (lf 135798813491208)))) (node (node (node (node (lf 1204357) (lf 9529876494) (lf 1204357) (lf 1204357)) (node (lf 1433767) (lf 120957285662756) (lf 1433767) (lf 1433767)) (lf 1153045214564941984) (lf 3195211)) (node (node (lf 1319055) (lf 8707529810309797806088) (lf 1319055) (lf 1319055)) (lf 9150449853405299277976) (lf 140203907735783) (lf 131954482806808)) (node (node (lf 981886983952629915) (lf 1071933684510752780) (lf 981886983952629915) (lf 981886983952629915)) (lf 1925339) (lf 2072701) (lf 16107765955)) (node (node (lf 1368227) (lf 1062930883168305172) (lf 1368227) (lf 1368227)) (lf 8255152219) (lf 3211529) (lf 1080987067146305576))) (node (node (node (lf 106501) (lf 87966299349024) (lf 106501) (lf 106501)) (node (lf 1581225) (lf 1071978764487606342) (lf 1581225) (lf 1581225)) (lf 134706081079461) (lf 3473751)) (node (node (lf 46732801155093) (lf 1152996279988043784) (lf 46732801155093) (lf 46732801155093)) (lf 8389140525) (lf 2007251) (lf 878300894658461736)) (node (node (lf 990879889489035404) (lf 8191020979543525720078) (lf 990879889489035404) (lf 990879889489035404)) (lf 16040845519) (lf 1139548161054703836) (lf 1117015865977405536)) (node (node (lf 125906229436549) (lf 84667764621338) (lf 125906229436549) (lf 125906229436549)) (lf 1567320846489067610) (lf 3522835) (lf 7084360467899201519662))) (node (node (node (lf 10134560903) (lf 7986610246) (lf 10134560903) (lf 10134560903)) (node (lf 1098979476296319124) (lf 15838576720) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7449960547) (lf 3359079)) (node (node (lf 1677910035) (lf 140746616209416) (lf 1677910035) (lf 1677910035)) (lf 17114325151) (lf 16712114405) (lf 878307492130979886)) (node (node (lf 122606352326811) (lf 1152999578522927118) (lf 122606352326811) (lf 122606352326811)) (lf 7852499029) (lf 70927023841377) (lf 7084261376612771282968)) (node (node (lf 31338833158153) (lf 9445795899922336022554) (lf 31338833158153) (lf 31338833158153)) (lf 69825498701855) (lf 3277089) (lf 1144046259633373248))) (node (node (node (lf 147337511018506) (lf 15838576691) (lf 147337511018506) (lf 147337511018506)) (lf 4362543157) (lf 1639378441399517228) (lf 3375481)) (node (node (lf 10330428896601853558792) (lf 87970325725196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1468229558850871302) (lf 13872528070710259515448) (lf 1144021520219095098)) (node (node (lf 53330676293657) (lf 84672327663636) (lf 53330676293657) (lf 53330676293657)) (lf 15101255881) (lf 141303419248833) (lf 131956428996704)) (node (node (lf 59926403915789) (lf 9445723845626832846880) (lf 59926403915789) (lf 59926403915789)) (lf 70925010329681) (lf 3522871) (lf 16577003528)))) (node (node (node (node (lf 1597575) (lf 806229005626982420) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 130852890460196) (lf 16040452239) (lf 16040452239)) (lf 7181492323) (lf 3211601)) (node (node (lf 1319049) (lf 8707556831907562078216) (lf 1319049) (lf 1319049)) (lf 12819325083) (lf 8855513644349823500462) (lf 107213659275304)) (node (node (lf 121506840682651) (lf 8707854071681992327180) (lf 121506840682651) (lf 121506840682651)) (lf 15906480269) (lf 8658067549) (lf 1008922877850550356)) (node (node (lf 55528088969251) (lf 122055723565076) (lf 55528088969251) (lf 55528088969251)) (lf 14832853203) (lf 3195149) (lf 900818893063749676))) (node (node (node (lf 9463472261) (lf 12013797408) (lf 9463472261) (lf 9463472261)) (node (lf 434227) (lf 17180917830) (lf 434227) (lf 434227)) (lf 1099008066820260004) (lf 3195229)) (node (node (lf 10182981059645083369476) (lf 1062924286098538504) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4362592303) (lf 2023635) (lf 1116999921246863400)) (node (node (lf 18144022421519) (lf 9445399576558056931342) (lf 18144022421519) (lf 18144022421519)) (lf 184724396580942) (lf 70927023726655) (lf 1117018065000661092)) (node (node (lf 8412526037914533249156) (lf 1153006175592693786) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 123709890928797) (lf 3326229) (lf 7084387492795500675124))) (node (node (node (lf 1188963496369373188) (lf 130853897093190) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564857) (lf 1153052355081388112) (lf 1564857) (lf 1564857)) (lf 16846266603) (lf 3539303)) (node (node (lf 10671562903) (lf 8707502790911056789516) (lf 10671562903) (lf 10671562903)) (lf 11806492703664705568800) (lf 16980549813) (lf 878304193998700596)) (node (node (lf 105014032031887) (lf 120955809267726) (lf 105014032031887) (lf 105014032031887)) (lf 14295916693) (lf 70926889590881) (lf 1144001177240715294)) (node (node (lf 11342749833) (lf 8781388857392947822624) (lf 11342749833) (lf 11342749833)) (lf 140202833862871) (lf 3195173) (lf 1080987070233313366))) (node (node (node (lf 1171471) (lf 15972884590) (lf 1171471) (lf 1171471)) (lf 8120705081) (lf 139104127590573) (lf 3473785)) (node (node (lf 101715631349909) (lf 738667310071709708) (lf 101715631349909) (lf 101715631349909)) (lf 876635) (lf 17249018041) (lf 1008913531800387648)) (node (node (lf 1297089473536073752) (lf 738671708118220820) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 14295834777) (lf 9482770506746634698944) (lf 6641602572536254922782)) (node (node (lf 1941677) (lf 9445732852826087604256) (lf 1941677) (lf 1941677)) (lf 53332555735073) (lf 3522881) (lf 999876089398845452))))) (node (node (node (node (node (lf 155653) (lf 16577036300) (lf 155653) (lf 155653)) (node (lf 15906218149) (lf 90165322760228) (lf 15906218149) (lf 15906218149)) (lf 123710025212065) (lf 3260741)) (node (node (lf 81605370723245044522893318) (lf 8781280757807751200776) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12416622761) (lf 9298226494919463764140) (lf 3383707)) (node (node (lf 1269787) (lf 999876089399001100) (lf 1269787) (lf 1269787)) (lf 1794253) (lf 8523833451) (lf 1135014321366990912)) (node (node (lf 123708011454621) (lf 999880487445512212) (lf 123708011454621) (lf 123708011454621)) (lf 1117015867253227672) (lf 3227907) (lf 1080962877219045406))) (node (node (node (lf 1089541) (lf 1153002877058211860) (lf 1089541) (lf 1089541)) (node (lf 16174669993) (lf 129749620490310) (lf 16174669993) (lf 16174669993)) (lf 7315693667) (lf 3375445)) (node (node (lf 82814444134824463330082835) (lf 8781370829800298774536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362559533) (lf 16175194349) (lf 123158389817440)) (node (node (lf 121506840682645) (lf 8781650055176219508748) (lf 121506840682645) (lf 121506840682645)) (lf 5436465167) (lf 141304224719085) (lf 1144030866671910996)) (node (node (lf 88255274414891845003001860) (lf 8781713109969049321492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14967070875) (lf 3162383) (lf 9297996777246626889772))) (node (node (node (lf 11074183301) (lf 11006271524) (lf 11074183301) (lf 11074183301)) (node (lf 1532083) (lf 1062970465587003472) (lf 1532083) (lf 1532083)) (lf 13208400242012121219110) (lf 3277151)) (node (node (lf 117110136348821) (lf 8781641045777941495816) (lf 117110136348821) (lf 117110136348821)) (lf 12953575611) (lf 9224480056518695862450) (lf 878307491996762156)) (node (node (lf 17044242358287) (lf 87970459942926) (lf 17044242358287) (lf 17044242358287)) (lf 5839167571) (lf 9445881521099734106334) (lf 136355549569144)) (node (node (lf 6912548903) (lf 122056126218266) (lf 6912548903) (lf 6912548903)) (lf 9298167940976811344028) (lf 3162395) (lf 131954818629690))) (node (node (node (lf 13490266249) (lf 129749620490291) (lf 13490266249) (lf 13490266249)) (node (lf 1466535) (lf 140752253354076) (lf 1466535) (lf 1466535)) (lf 1925347) (lf 3309935)) (node (node (lf 1253401) (lf 8707529812508821061644) (lf 1253401) (lf 1253401)) (lf 1859779) (lf 1040503) (lf 131954483036212)) (node (node (lf 8191210140627843104918) (lf 8781650056275731136526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1761367) (lf 141304359002361) (lf 864790094971142196)) (node (node (lf 128654538801314) (lf 999887084515360800) (lf 128654538801314) (lf 128654538801314)) (lf 9371954918371161129118) (lf 3457321) (lf 806225706286743560)))) (node (node (node (node (lf 286739) (lf 693632411363393550) (lf 286739) (lf 286739)) (node (lf 61026049777679) (lf 999889283538616356) (lf 61026049777679) (lf 61026049777679)) (lf 17248821469) (lf 3211591)) (node (node (lf 1171597) (lf 8781289765007005958152) (lf 1171597) (lf 1171597)) (lf 16711688377) (lf 61030076833839) (lf 109964250251288)) (node (node (lf 10404369013426299748362) (lf 1152998479011299340) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 1925327) (lf 16980598971) (lf 123158725681248)) (node (node (lf 10699552943005363372067) (lf 1153002877057810452) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 1794139) (lf 3547567) (lf 9371954882630858309662))) (node (node (node (lf 73733) (lf 1153006175592538138) (lf 73733) (lf 73733)) (node (lf 1581229) (lf 1153042459476590662) (lf 1581229) (lf 1581229)) (lf 7852564517) (lf 3539285)) (node (node (lf 14161240211) (lf 9445471630853560107016) (lf 14161240211) (lf 14161240211)) (lf 8389091373) (lf 111830139851395718072385586) (lf 878307491057238046)) (node (node (lf 990879889489084564) (lf 140746884644876) (lf 990879889489084564) (lf 990879889489084564)) (lf 7449862223) (lf 1153060609606975724) (lf 1144031966183538774)) (node (node (lf 99517413531813) (lf 8191093043734633545754) (lf 99517413531813) (lf 99517413531813)) (lf 68725987057749) (lf 3326223) (lf 9371954890327439704108))) (node (node (node (lf 1543626759) (lf 1062939679261089828) (lf 1543626759) (lf 1543626759)) (node (lf 3557072917) (lf 1062971565098647632) (lf 3557072917) (lf 3557072917)) (lf 1925227) (lf 3391845)) (node (node (lf 7822230218758660702340) (lf 9445732839631948070920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819325087) (lf 8121131093) (lf 131954482970668)) (node (node (lf 52231030431759) (lf 90169483231246) (lf 52231030431759) (lf 52231030431759)) (lf 8043744303020015894674) (lf 9408965512754617893054) (lf 1144050657881211000)) (node (node (lf 8486285992611741450374) (lf 130852219371546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1826911) (lf 3440927) (lf 1080987068756918336))) (node (node (node (lf 1155085) (lf 14764703795) (lf 1155085) (lf 1155085)) (node (lf 2023575) (lf 130857722298476) (lf 2023575) (lf 2023575)) (lf 59930565189677) (lf 3506547)) (node (node (lf 31337759285257) (lf 8707556834106585333772) (lf 31337759285257) (lf 31337759285257)) (lf 178127595274244) (lf 2089207) (lf 954870335869190202)) (node (node (lf 1318945) (lf 140747018862606) (lf 1318945) (lf 1318945)) (lf 14967038103) (lf 141304224751857) (lf 109964048957504)) (node (node (lf 1417261) (lf 1153009474127659040) (lf 1417261) (lf 1417261)) (lf 53332690051153) (lf 3424567) (lf 990890333439754248)))) (node (node (node (node (lf 1335429) (lf 12013649934) (lf 1335429) (lf 1335429)) (node (lf 1564847) (lf 122056797306916) (lf 1564847) (lf 1564847)) (lf 6913040483) (lf 3260747)) (node (node (lf 10805682313) (lf 9445399573259522048008) (lf 10805682313) (lf 10805682313)) (lf 1531963) (lf 132507192058031) (lf 1116999920173121560)) (node (node (lf 981886983818403986) (lf 1152998479011381260) (lf 981886983818403986) (lf 981886983818403986)) (lf 1053962173398220994) (lf 8389615709) (lf 136352865214584)) (node (node (lf 1859747) (lf 1071938082557263892) (lf 1859747) (lf 1859747)) (lf 6241869851) (lf 3227913) (lf 9371954888128416448552))) (node (node (node (lf 2483200005) (lf 87968916832288) (lf 2483200005) (lf 2483200005)) (node (lf 1974441) (lf 1153043558988234822) (lf 1974441) (lf 1974441)) (lf 134156258156770) (lf 3490135)) (node (node (lf 10182836929063844724740) (lf 990866690986868744) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8389042221) (lf 2007219) (lf 878307491728326696)) (node (node (lf 1302559) (lf 81373390077966) (lf 1302559) (lf 1302559)) (lf 14966972559) (lf 1153060609204256988) (lf 1135030264486920288)) (node (node (lf 6641602578041397330052) (lf 10335338522) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1567320846287716436) (lf 3195157) (lf 9297969756748374245422))) (node (node (node (lf 11208302727) (lf 120958292295750) (lf 11208302727) (lf 11208302727)) (node (lf 1098977826827436180) (lf 15972810832) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8255299691) (lf 3408231)) (node (node (lf 2080579607) (lf 9445795890026731372552) (lf 2080579607) (lf 2080579607)) (lf 1581121) (lf 16712114357) (lf 109964250431534)) (node (node (lf 122606352326807) (lf 999877188910710798) (lf 122606352326807) (lf 122606352326807)) (lf 6241820693) (lf 70927023841345) (lf 9371954879332323426328)) (node (node (lf 1333096278779019300) (lf 738678305187987488) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 52232909938719) (lf 3326241) (lf 9372081002112122585152))) (node (node (node (lf 11611119757) (lf 15839158380) (lf 11611119757) (lf 11611119757)) (lf 3825639449) (lf 13429788191944845590572) (lf 3408249)) (node (node (lf 88520954929301) (lf 8781370831999322030092) (lf 88520954929301) (lf 88520954929301)) (lf 1646728) (lf 1693419988264583224) (lf 109964250579008)) (node (node (lf 1297071879269629976) (lf 9445426601454356086804) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 16711868617) (lf 9482770506747171700960) (lf 1144037461124431968)) (node (node (lf 7315234829) (lf 122056528871456) (lf 7315234829) (lf 7315234829)) (lf 53332689952801) (lf 3309885) (lf 1062947927477813256)))) (node (node (node (node (lf 1335443) (lf 990890334245060628) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 140748495257636) (lf 16040452239) (lf 16040452239)) (lf 15772459235) (lf 3244369)) (node (node (lf 1204243) (lf 9445426594857286320136) (lf 1204243) (lf 1204243)) (lf 138001528610971) (lf 9372026984762365821102) (lf 107214464581684)) (node (node (lf 86322065875085) (lf 8781641047976964751372) (lf 86322065875085) (lf 86322065875085)) (lf 129757137707148) (lf 8389501021) (lf 1026937276360065108)) (node (node (lf 29140078370853) (lf 8707863083279293595668) (lf 29140078370853) (lf 29140078370853)) (lf 16846135515) (lf 3244301) (lf 8412526040109193527340))) (node (node (node (lf 10000343173) (lf 10738393120) (lf 10000343173) (lf 10000343173)) (node (lf 483379) (lf 1071986461069115462) (lf 483379) (lf 483379)) (lf 134156258156708) (lf 3277149)) (node (node (lf 99516071190675) (lf 1071931485487497224) (lf 99516071190675) (lf 99516071190675)) (lf 4362592287) (lf 2056419) (lf 1135014319756378152)) (node (node (lf 52229017165847) (lf 693632413309550606) (lf 52229017165847) (lf 52229017165847)) (lf 184724396580942) (lf 115457138711704186634616894) (lf 1135032463510175844)) (node (node (lf 8412526040113556504708) (lf 999883785980477466) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139103322218653) (lf 3375385) (lf 9297996781644673400884))) (node (node (node (lf 1188972292462395396) (lf 140754065293382) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515687) (lf 122060555403356) (lf 1515687) (lf 1515687)) (lf 1941739) (lf 3195245)) (node (node (lf 10671546515) (lf 8781289767206029213708) (lf 10671546515) (lf 10671546515)) (lf 12953575585) (lf 16443547861) (lf 878307492533633076)) (node (node (lf 122606218076303) (lf 8781641049076476379150) (lf 122606218076303) (lf 122606218076303)) (lf 121510330785941) (lf 70926889590849) (lf 810740302372831272)) (node (node (lf 101716168319113) (lf 87966299504672) (lf 101716168319113) (lf 101716168319113)) (lf 140202833862815) (lf 3309861) (lf 9150621006130030886998))) (node (node (node (lf 25840603750407) (lf 17181892736) (lf 25840603750407) (lf 25840603750407)) (lf 3825541145) (lf 9298240007368016167116) (lf 3506553)) (node (node (lf 10805780629) (lf 8117306059743079727116) (lf 10805780629) (lf 10805780629)) (lf 745483) (lf 1153058410315284664) (lf 1026927930309902400)) (node (node (lf 10805829789) (lf 8191093040436098662420) (lf 10805829789) (lf 10805829789)) (lf 16711950537) (lf 9482770504547611443392) (lf 7084324430306089467934)) (node (node (lf 11611185293) (lf 129753110380576) (lf 11611185293) (lf 11611185293)) (lf 70925010313249) (lf 3547567) (lf 999897532962947084))))) (node (node (node (node (node (lf 90119) (lf 1112518859728715788) (lf 90119) (lf 90119)) (node (lf 15906218125) (lf 990882084149575716) (lf 15906218125) (lf 15906218125)) (lf 17248821471) (lf 3293509)) (node (node (lf 927837191354310790) (lf 5682236760618164142088) (lf 927837191354310790) (lf 927837191354310790)) (lf 12416622745) (lf 9298240007367613317292) (lf 3539327)) (node (node (lf 10404224882845061103626) (lf 9395814412) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1925325) (lf 17114833147) (lf 1144021520621748288)) (node (node (lf 15101075617) (lf 9932685332) (lf 15101075617) (lf 15101075617)) (lf 1117010369560772760) (lf 3252619) (lf 9297969747952281223198))) (node (node (node (lf 872488965) (lf 98416626024474) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 130849266335814) (lf 1581231) (lf 1581231)) (lf 6778806309) (lf 3391829)) (node (node (lf 10134659219) (lf 738665111048454152) (lf 10134659219) (lf 10134659219)) (lf 8389140539) (lf 17248952559) (lf 125357413072996)) (node (node (lf 121506840682637) (lf 9445732841830971326476) (lf 121506840682637) (lf 121506840682637)) (lf 6375989319) (lf 141304224719069) (lf 131955758227542)) (node (node (lf 88255274414894044026257412) (lf 9445795896623801139220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16846119067) (lf 3211535) (lf 9371783753541599313964))) (node (node (node (lf 1105927) (lf 12013830180) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 1071977664975962192) (lf 1466531) (lf 1466531)) (lf 135255904018658) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 9445723832432693313544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953575583) (lf 2007157) (lf 109962705862667)) (node (node (lf 34636696870927) (lf 8781370833098833657870) (lf 34636696870927) (lf 34636696870927)) (lf 5704933395) (lf 9445881521099734106302) (lf 138554572824700)) (node (node (lf 6912598055) (lf 8707863086577828479002) (lf 6912598055) (lf 6912598055)) (lf 9298167940976811278492) (lf 3195163) (lf 9371954898024021098554))) (node (node (node (lf 106507) (lf 129750358917200) (lf 106507) (lf 106507)) (node (lf 1466519) (lf 129757271130206) (lf 1466519) (lf 1466519)) (lf 2056427) (lf 3482023)) (node (node (lf 13745439023113) (lf 9445399575458545303564) (lf 13745439023113) (lf 13745439023113)) (lf 21744091220) (lf 974951) (lf 1135014320561684532)) (node (node (lf 8191210140627843104910) (lf 9445732842930482954254) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12618104422856248672278) (lf 141304359002353) (lf 1026919681556774964)) (node (node (lf 128655344124076) (lf 10738073632) (lf 128655344124076) (lf 128655344124076)) (lf 9371954918370892693662) (lf 3440943) (lf 806229004821676040)))) (node (node (node (node (lf 9518673074317735018500) (lf 806229005224329230) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 61027123585039) (lf 11006509092) (lf 61027123585039) (lf 61027123585039)) (lf 15101304993) (lf 3227975)) (node (node (lf 10805698697) (lf 9445372551661757775880) (lf 10805698697) (lf 10805698697)) (lf 12416524441) (lf 69826438291503) (lf 1008913529116033048)) (node (node (lf 102815008792731) (lf 9395896332) (lf 102815008792731) (lf 102815008792731)) (lf 1794243) (lf 17114816747) (lf 125357748936804)) (node (node (lf 11208532131) (lf 999880487445594132) (lf 11208532131) (lf 11208532131)) (lf 6376104027) (lf 3383707) (lf 9298185920734395400222))) (node (node (node (lf 1409392645) (lf 1153006175593095194) (lf 1409392645) (lf 1409392645)) (node (lf 16174817453) (lf 14898937926) (lf 16174817453) (lf 16174817453)) (lf 13134604257418382426148) (lf 3359063)) (node (node (lf 1220629) (lf 999873890375745544) (lf 1220629) (lf 1220629)) (lf 4362510381) (lf 2056437) (lf 109964250300446)) (node (node (lf 990879889489084556) (lf 5682263785514463297550) (lf 990879889489084556) (lf 990879889489084556)) (lf 6375989263) (lf 1153060609606975708) (lf 131956428505099)) (node (node (lf 125906229469349) (lf 90170288537626) (lf 125906229469349) (lf 125906229469349)) (lf 12839492374438441861204) (lf 3358995) (lf 9298185928430976794668))) (node (node (node (lf 4764852231) (lf 1062939679999754276) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 1071978764487606352) (lf 101716973625493) (lf 101716973625493)) (lf 7449976939) (lf 3457381)) (node (node (lf 7822230220957683957892) (lf 129751499767816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114325179) (lf 7852564565) (lf 1116999921515298860)) (node (node (lf 86441664369572614550798358) (lf 9445471634152094990350) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1744981) (lf 2105473) (lf 1144052856904466556)) (node (node (lf 1384489) (lf 140747824168986) (lf 1384489) (lf 1384489)) (lf 69825498701911) (lf 3178785) (lf 9371954901322555981888))) (node (node (node (lf 147335430619140) (lf 14765416540) (lf 147335430619140) (lf 147335430619140)) (node (lf 9076653869361316282518) (lf 140753327095916) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1639378441399517284) (lf 3539315)) (node (node (lf 31338296188937) (lf 720652910891106316) (lf 31338296188937) (lf 31338296188937)) (lf 1468229559387799623) (lf 2023655) (lf 1116999922454822970)) (node (node (lf 53328528793625) (lf 9445795893325266255886) (lf 53328528793625) (lf 53328528793625)) (lf 1108007568553951382) (lf 141304224686305) (lf 1144019868938387520)) (node (node (lf 3020201997) (lf 8191345248612301635616) (lf 3020201997) (lf 3020201997)) (lf 70925010329693) (lf 3473719) (lf 9127223304)))) (node (node (node (node (lf 1597573) (lf 9530433550) (lf 1597573) (lf 1597573)) (node (lf 1433743) (lf 8707863092075386617892) (lf 1433743) (lf 1433743)) (lf 7181475939) (lf 3342667)) (node (node (lf 1155209) (lf 693629114774667272) (lf 1155209) (lf 1155209)) (lf 4228341787) (lf 140203907735727) (lf 1135014318682636312)) (node (node (lf 981886983952621714) (lf 8191345237617185357836) (lf 981886983952621714) (lf 981886983952621714)) (lf 15906611405) (lf 70926889492573) (lf 138551888470140)) (node (node (lf 1351717) (lf 8191345242015231868948) (lf 1351717) (lf 1351717)) (lf 6376087579) (lf 3326217) (lf 6862999537914772619308))) (node (node (node (lf 172037) (lf 135800424103968) (lf 172037) (lf 172037)) (node (lf 1974465) (lf 15838576710) (lf 1974465) (lf 1974465)) (lf 129757741858980) (lf 3539287)) (node (node (lf 10182981044251920580612) (lf 999873890375827464) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1423205656265392172) (lf 2056439) (lf 109964250382376)) (node (node (lf 18144022454287) (lf 8707529813608332689422) (lf 18144022454287) (lf 18144022454287)) (lf 16040714383) (lf 2089087) (lf 1144037463741677664)) (node (node (lf 8412526040113757855906) (lf 1062934181703106586) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1567320846489067604) (lf 3227925) (lf 1080987067548958766))) (node (node (node (lf 747680011046158471) (lf 573491) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 93696104730989123072213014) (lf 17180917840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16040960235) (lf 3457383)) (node (node (lf 5838675991) (lf 639588118269378572) (lf 5838675991) (lf 5838675991)) (lf 4362543137) (lf 16980549861) (lf 1116999921649516590)) (node (node (lf 122606352326799) (lf 9530114062) (lf 122606352326799) (lf 122606352326799)) (lf 12544308438262509879316) (lf 70927023808577) (lf 1144046256949018648)) (node (node (lf 10920724715757726105608) (lf 8191093047033168429088) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105784551419033653416149022) (lf 3457315) (lf 138554572865660))) (node (node (node (lf 13758603405) (lf 15838666860) (lf 13758603405) (lf 13758603405)) (lf 8120639541) (lf 139104396091621) (lf 3424633)) (node (node (lf 84122774184073) (lf 9445453618654073847820) (lf 84122774184073) (lf 84122774184073)) (lf 745551) (lf 1693423836756623416) (lf 954870336271843392)) (node (node (lf 1297089471455674392) (lf 87970862596116) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 15101239497) (lf 9482770506747171700928) (lf 1135032460892930148)) (node (node (lf 1417381) (lf 8707863089876363362336) (lf 1417381) (lf 1417381)) (lf 70925010329633) (lf 3350935) (lf 1153057303420731400)))) (node (node (node (node (lf 1597587) (lf 9932529684) (lf 1597587) (lf 1597587)) (node (lf 12953444525) (lf 120952453726278) (lf 12953444525) (lf 12953444525)) (lf 15369789603) (lf 3260753)) (node (node (lf 1812111379) (lf 720650712538939400) (lf 1812111379) (lf 1812111379)) (lf 16845856923) (lf 9372026984762097385646) (lf 107214867234874)) (node (node (lf 121506572230805) (lf 9445723834631716569100) (lf 121506572230805) (lf 121506572230805)) (lf 5436465223) (lf 141304224768237) (lf 131955624009812)) (node (node (lf 55528357437477) (lf 8781650059574266019860) (lf 55528357437477) (lf 55528357437477)) (lf 14832853147) (lf 3260685) (lf 9297969755648862617644))) (node (node (node (lf 11074084997) (lf 1062937480237834272) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 1153051255569743942) (lf 417827) (lf 417827)) (lf 1892455) (lf 3342685)) (node (node (lf 99516339626131) (lf 1152996279988125704) (lf 99516339626131) (lf 99516339626131)) (lf 8523358271) (lf 2056403) (lf 1144021519011135528)) (node (node (lf 34636831121423) (lf 84671925010446) (lf 34636831121423) (lf 34636831121423)) (lf 22549241934) (lf 141304358985967) (lf 1144039662764933220)) (node (node (lf 8412526040113757855876) (lf 10335420442) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139103053717661) (lf 3408153) (lf 9298023803242437673012))) (node (node (node (lf 1188972293469052934) (lf 655411) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1515671) (lf 9445732885811436437596) (lf 1515671) (lf 1515671)) (lf 16040943843) (lf 3244397)) (node (node (lf 10671546503) (lf 9445372553860781031436) (lf 10671546503) (lf 10671546503)) (lf 17248559265) (lf 16443547829) (lf 109964250480692)) (node (node (lf 122608365592731) (lf 9445723835731228196878) (lf 122608365592731) (lf 122608365592731)) (lf 16443482325) (lf 70926889394241) (lf 810742501396086828)) (node (node (lf 828755251310133384) (lf 10737991712) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371954918371161194702) (lf 3375401) (lf 1117024664016584800))) (node (node (node (lf 9961593097067773902854) (lf 630578719991365640) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 8120639529) (lf 9298240007368016167084) (lf 3187075)) (node (node (lf 10268876937) (lf 90169349013516) (lf 10268876937) (lf 10268876937)) (lf 1486246157188972554) (lf 2056315) (lf 1035935129564659776)) (node (node (lf 106113677910173) (lf 90169885884436) (lf 106113677910173) (lf 106113677910173)) (lf 15101141145) (lf 9482761497348356702400) (lf 1080958479172468766)) (node (node (lf 15906218149) (lf 130852622024736) (lf 15906218149) (lf 15906218149)) (lf 70925010214945) (lf 3178821) (lf 9395658764))))) (node (node (node (node (node (lf 155655) (lf 1071955127001006092) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 11006427172) (lf 130303739076749) (lf 130303739076749)) (lf 15101321377) (lf 3342661)) (node (node (lf 9597722761) (lf 78074452492296) (lf 9597722761) (lf 9597722761)) (lf 16711622837) (lf 1957999) (lf 3309953)) (node (node (lf 10404368998033136959498) (lf 1062926485121712140) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1695939) (lf 16980599019) (lf 116561655914580)) (node (node (lf 8265006124671624773784) (lf 1062930883168223252) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1117015867253129368) (lf 3326211) (lf 8265006123018195828766))) (node (node (node (lf 1409359877) (lf 990890334647713818) (lf 1409359877) (lf 1409359877)) (node (lf 16174817455) (lf 140746078945350) (lf 16174817455) (lf 16174817455)) (lf 64328745918501) (lf 3473749)) (node (node (lf 10403094675) (lf 90169080578056) (lf 10403094675) (lf 10403094675)) (lf 3959857197) (lf 17248952557) (lf 16107724956)) (node (node (lf 121506572181645) (lf 129751768203276) (lf 121506572181645) (lf 121506572181645)) (lf 7449731143) (lf 141304224653533) (lf 1117010368419266646)) (node (node (lf 99517145063587) (lf 87971265249306) (lf 99517145063587) (lf 99517145063587)) (lf 1810525) (lf 3244303) (lf 9298023798844391161900))) (node (node (node (lf 1006706695) (lf 11006828580) (lf 1006706695) (lf 1006706695)) (node (lf 1466515) (lf 1153042459476590672) (lf 1466515) (lf 1466515)) (lf 135255434215590) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 122054918258696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114341567) (lf 8389599349) (lf 109964250415148)) (node (node (lf 52228882915343) (lf 9445453619753585475598) (lf 52228882915343) (lf 52228882915343)) (lf 6107619411) (lf 9445881521099733975230) (lf 139654084452478)) (node (node (lf 15503515811) (lf 8781650062872800903194) (lf 15503515811) (lf 15503515811)) (lf 9298154428528259072156) (lf 3277083) (lf 9298185936127558189114))) (node (node (node (lf 122891) (lf 140754065293392) (lf 122891) (lf 122891)) (node (lf 1564823) (lf 130856782774366) (lf 1564823) (lf 1564823)) (lf 1941613) (lf 3391859)) (node (node (lf 18143619768329) (lf 693631313797922828) (lf 18143619768329) (lf 18143619768329)) (lf 21743960068) (lf 974935) (lf 878307492936286266)) (node (node (lf 8191210140627843072142) (lf 129751902421006) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12618104422856248573974) (lf 141304358969585) (lf 131953476206644)) (node (node (lf 128655344107682) (lf 1062937480238071840) (lf 128655344107682) (lf 128655344107682)) (lf 9371950412022486253726) (lf 3359031) (lf 98415418064904)))) (node (node (node (node (lf 1106053) (lf 1112511163281424398) (lf 1106053) (lf 1106053)) (node (lf 1360121175480778766) (lf 1153011673150914596) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 17248821409) (lf 3162443)) (node (node (lf 1171593) (lf 81372987424776) (lf 1171593) (lf 1171593)) (lf 16711622825) (lf 13503584176538450182222) (lf 1026927927625547800)) (node (node (lf 981871590655615122) (lf 1062926485121794060) (lf 981871590655615122) (lf 981871590655615122)) (lf 1925315) (lf 17114816699) (lf 126457260564582)) (node (node (lf 1351843) (lf 9932767252) (lf 1351843) (lf 1351843)) (lf 6241869907) (lf 3178761) (lf 1144046257351671838))) (node (node (node (lf 2483134469) (lf 738678307805233184) (lf 2483134469) (lf 2483134469)) (node (lf 1974445) (lf 1062971565098647622) (lf 1974445) (lf 1974445)) (lf 130307497681061) (lf 3408215)) (node (node (lf 46730922074131) (lf 9127378952) (lf 46730922074131) (lf 46730922074131)) (lf 8389140533) (lf 2007267) (lf 878296496611885096)) (node (node (lf 990878240020267148) (lf 6051198666989325418510) (lf 990878240020267148) (lf 990878240020267148)) (lf 7449731087) (lf 1153060609606910172) (lf 131956429316192)) (node (node (lf 125906229502117) (lf 8707601877799440515098) (lf 125906229502117) (lf 125906229502117)) (lf 1567305453124927572) (lf 3391763) (lf 9372080991117006307372))) (node (node (node (lf 9597689991) (lf 12013142086) (lf 9597689991) (lf 9597689991)) (node (lf 1098979476296319140) (lf 1153043558988234832) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7315742819) (lf 3539301)) (node (node (lf 7822230220957885309060) (lf 130851011411976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 17114325167) (lf 16980582645) (lf 1135014320024813612)) (node (node (lf 88521357615247) (lf 9530032142) (lf 88521357615247) (lf 88521357615247)) (lf 6241820755) (lf 70927023841401) (lf 810733705034629144)) (node (node (lf 22542605918217) (lf 8781713113267584204826) (lf 22542605918217) (lf 22542605918217)) (lf 53332690001951) (lf 3211553) (lf 9298185939426093072448))) (node (node (node (lf 1206988890263601156) (lf 14764925020) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515577) (lf 140753461313646) (lf 1515577) (lf 1515577)) (lf 1639370194860933164) (lf 3252619)) (node (node (lf 10330428900450345598996) (lf 720652911562194956) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1468220762757849094) (lf 2023639) (lf 1135014320964337722)) (node (node (lf 53330676293663) (lf 693635711173345300) (lf 53330676293663) (lf 53330676293663)) (lf 16711868629) (lf 141303956250849) (lf 1026943870812586080)) (node (node (lf 7315234853) (lf 8781641058972081029152) (lf 7315234853) (lf 7315234853)) (lf 53332690051105) (lf 3506487) (lf 12013600776)))) (node (node (node (node (lf 1335431) (lf 16577052686) (lf 1335431) (lf 1335431)) (node (lf 1958063) (lf 129753378816036) (lf 1958063) (lf 1958063)) (lf 6778806307) (lf 3178833)) (node (node (lf 1319053) (lf 84671522357256) (lf 1319053) (lf 1319053)) (lf 8254873627) (lf 9372026984762366017710) (lf 1144021517937393688)) (node (node (lf 88521223397525) (lf 120955675049996) (lf 88521223397525) (lf 88521223397525)) (lf 14832738445) (lf 8658067565) (lf 139651400097918)) (node (node (lf 29139809902627) (lf 120956211920916) (lf 29139809902627) (lf 29139809902627)) (lf 14967087323) (lf 3178765) (lf 7084360466799689891884))) (node (node (node (lf 303109) (lf 10737836064) (lf 303109) (lf 303109)) (node (lf 1080969475363537064) (lf 15972810822) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 134155788370084) (lf 3178845)) (node (node (lf 83418980840614172431630340) (lf 9127460872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4362592315) (lf 2023651) (lf 1026927928699289640)) (node (node (lf 52229017165851) (lf 8781316789903305113614) (lf 52229017165851) (lf 52229017165851)) (lf 130856783569038) (lf 70927023726687) (lf 1035953271707844708)) (node (node (lf 8412490009117514285188) (lf 1071941381092065306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139103053766813) (lf 3277077) (lf 9371954891426951331886))) (node (node (node (lf 1122313) (lf 129754385449030) (lf 1122313) (lf 1122313)) (node (lf 1515699) (lf 1071986461069115472) (lf 1515699) (lf 1515699)) (lf 15906726115) (lf 3506535)) (node (node (lf 5838725143) (lf 78074720927756) (lf 5838725143) (lf 5838725143)) (lf 8657575969) (lf 16980549845) (lf 1135014320159031342)) (node (node (lf 122606218076311) (lf 1071934784022380558) (lf 122606218076311) (lf 122606218076311)) (lf 14832804051) (lf 70927023611969) (lf 774706007795662878)) (node (node (lf 1333096278779019272) (lf 90170691190816) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 105785658228184424664121374) (lf 3178789) (lf 139654084493438))) (node (node (node (lf 918828892453707908) (lf 15972810803) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362543145) (lf 132507057823917) (lf 3449251)) (node (node (lf 10268893333) (lf 738667309400621068) (lf 10268893333) (lf 10268893333)) (lf 647179) (lf 17249018101) (lf 963877535526600768)) (node (node (lf 1297089473536073758) (lf 8781370836397368541204) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 16711852233) (lf 9482770506747171569856) (lf 139654084132990)) (node (node (lf 1417357) (lf 8781650066171335786528) (lf 1417357) (lf 1417357)) (lf 70925010313297) (lf 3440961) (lf 98415686500364)))) (node (node (node (node (lf 1597603) (lf 9933086740) (lf 1597603) (lf 1597603)) (node (lf 1433773) (lf 122052099571782) (lf 1433773) (lf 1433773)) (lf 15504007331) (lf 3293521)) (node (node (lf 1812127763) (lf 87970057289736) (lf 1812127763) (lf 1812127763)) (lf 1126004372998078618) (lf 9372022478413690945710) (lf 107215269888064)) (node (node (lf 121506572230797) (lf 122055186694156) (lf 121506572230797) (lf 121506572230797)) (lf 6376005711) (lf 141304224768221) (lf 1117009268907638868)) (node (node (lf 55528894308389) (lf 129752305074196) (lf 55528894308389) (lf 55528894308389)) (lf 14967070931) (lf 3293453) (lf 9371756731943835041836))) (node (node (node (lf 10000375941) (lf 1062937480976498720) (lf 10000375941) (lf 10000375941)) (node (lf 417811) (lf 999920069864292432) (lf 417811) (lf 417811)) (lf 61029808365639) (lf 3162463)) (node (node (lf 99516339658901) (lf 120955406614536) (lf 99516339658901) (lf 99516339658901)) (lf 4228243487) (lf 2056371) (lf 878300894926897196)) (node (node (lf 52229017165839) (lf 9445426598155821203470) (lf 52229017165839) (lf 52229017165839)) (lf 184724396580942) (lf 141304358985951) (lf 1117019164512288870)) (node (node (lf 2751782947) (lf 1062934181703188506) (lf 2751782947) (lf 2751782947)) (lf 9298167940976811344076) (lf 3490073) (lf 9371954894725486215220))) (node (node (node (lf 1188972293469052932) (lf 1466448) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 2023609) (lf 129757136912476) (lf 2023609) (lf 2023609)) (lf 16846282987) (lf 3309933)) (node (node (lf 14429708439) (lf 666609716033650700) (lf 14429708439) (lf 14429708439)) (lf 1153027620231119008) (lf 16443416757) (lf 1008913530995081268)) (node (node (lf 7010483411371519295630) (lf 122055320911886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14832803989) (lf 70926620958785) (lf 1135001674567352364)) (node (node (lf 12550791331) (lf 1153009474127577120) (lf 12550791331) (lf 12550791331)) (lf 8265145767599913156766) (lf 3408169) (lf 1135039062526099552))) (node (node (node (lf 9961593105863866925062) (lf 76974940848136) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 8120639513) (lf 8855504637150434525356) (lf 3219847)) (node (node (lf 12416393365) (lf 8781388846397831544844) (lf 12416393365) (lf 12416393365)) (lf 1695949) (lf 8523849851) (lf 131954483134528)) (node (node (lf 12953329821) (lf 8707601874500905631764) (lf 12953329821) (lf 12953329821)) (lf 16711753881) (lf 3162371) (lf 9371720695450234617886)) (node (node (lf 15906218125) (lf 140748226822176) (lf 15906218125) (lf 15906218125)) (lf 15101321437) (lf 3195205) (lf 12013633548))))))
set_option maxRecDepth 524288 in
private def p17511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ce08b8a98944b0e4c084402d805a01ba343c47105f30be41d84683822e19ba340c35305d519fe1c9810b813a042a33ec02500d903e6023807c81e703cc07c826c8cef011c03f466f814e031a336c1470c8e19ae003807c8cd3009459b466780ca2b12332c0311521193618e833c8c970cc456e464780d22b2a1f2c4e507c9110e272844286cb139c1b2462589ce29ca27ac4e109e913c627084f089e71384279453b89c614ea082c0690209042e034810a821301a4084410780d2041a040c0670101020e033808280fb019c03e406d80ca01b2038c06500e117ee512831d0c4917d61988af28b5f17ec2d745c18bf617022d8c6770b61161e2fa85868b9317d42e445b98bea16e22d5c5f50b5517ae33f85ea801b19fc00645d98cfe1762319c6470c6518a63238628831719940c546458cca193231fc6810ccd160634085808c271a0432540a38d06028a308c6450d0d17ce32285f28b0719bc2c1460d8cde18322f4c67d0bd115fe33e857e8c1f19f431f44ab8cda12aa2f7c66b095517b633484aa85fb184c17e45eb8c220bf22f4c60f05f909562f782548bab17b412a45b18bd609522d6c5e904a9062e2ea818a814716b405145af8b62028a2c0c5af014500362c0800c8b0f161c00645838b0600322bfc57f00191f6e194806714f5152e2758a9c8a8713ac2a1454989d6152a2a2c4eb0a890d2e170834a89db13ac2a4425184820942223c4ed088d072627681c8888b13b4222436d89de0db22dbc1fd0b6d198627087da8c8719843214b4383ea072a5a0c5ff0b212cfe0fa81b687330e6c1cc46638c8a198a59ec1f503692cee01881f108522a4259cc50b03cd014e028805304d92cde570805904f629fa550caa103a511be32e846e87030d341b180e3081a0e02598c03116620cf22cac5f50b292cd61b180e307012cce08c852e966318642cc806c965f118410b81e2837b146c1d841b5837a004c0da43998732130a512ca25064a0c9c52645f184aa17ec2f845c58cfe1712556c01b019518e65568638965b16442ccc67f0b312cae17083128893090c224463b8c7619843014b2986a6267a14fc24305960a7a593c3fb07612c96121829e9647145c28d895c964309240654b1f8ba205ca58ec18f03cd2c6e23081e495f70ffc57d4b1987fe0f12333c6670955033601f811b014e033258bc017036d2c5657e86188b67056c575405f8cfe16ca02ec05f000201722dac66f0b69170e2e1867d0bf9118e232846309852c4e2e1867d0b992bde2a08af695a70e5c5694b1188160f122e9c1790c42127e2fa85d28437086c24f445f88be11742614a258c4a28941958a1e8c4b0c8418f8a308b7b16f43124b0f82460f0256ec40915b92bfe0208afe961b0c4c585c2e309852c261f683b09593093406542f785ee0bd45644b07862207a2582c3a3022916862fa85a0960700ac1734b01869a031c071805895ff07ec03b45d18cc2174257ec67f0c71126e230849a95f70d7c1e04af988c20c4a57bc40507c52bd61cb83e295e70e5c2a0840107c52bc61fb83408a57135c2954aef814e14ba576c46103d12bae0538ae98746043a573c02500dd2b9618182ff15c713bc27583dc8cbf01bc2cf86450cbe145c2384ae1804a016a2e3c6610b8d2b7e0aa83e295bb15041f14adb831e06da56cc6210c7a0cec17a83ae958b00c45624ad780222b5618c8076950b0c545424a7180ca00b403643e5838629c21f0c3f906810c261f2830907c1179e27582cd0bcd151e2758546817f090405f828504a105a612e825902d12b4e20183c48c2b185417e4ad18bfe1862567c03100de2b3619d865b8b4217d431045938cde164a27dc67f0cb50a3e274828f09f52b2e1ca8147020d2b2604e8106958f2b0c03745ff8cfe17fa562c06d05ce2b0e2d085f50c0d2b062728a7084cf099c0804abf89d213ea55cc357098514b625e852c8c5b13842658a7309e62ae43164a7f83a6095453f85dc952b053412a8a950b952af627585050a852aee3408624956b2ad40784ab98d0619c2559c27d09c22aca2f1c6650bc519d633b8674956f13542964ab58b1219ea129c24104a52ace0eb84f31563178c332867882cb0d7c066416182c2099c0b24aaf8b322ab633f85ce8bf31364296458b8b1617e2555c6310cab199432a4aa989d2134c14384fa8b7b1a042de45e78a1e151a2c6c58d0bce09522f0c5f70cee1782328c6830ca12a9e07785bf84aa29fc2dd44bf897e09b22c4c5890b7d2a9612184eb0a1e130a127c241049d2a8e0ce81d29543194434185dc953f1a0c3164a9d8a0a15122dbc45b0397063c0f1418d831a072a299c6610b6d14be1ce810e895f14cc256852e8877135c2984435886a12bc21d4a9b82a22a66053810e952f136c219465d8cba1806337860086cf139c1b345e584aa179454ac6770bd52a4e10b8498952301bc547c59b0b0b161430082e8951b1674545c6610c752a2621482e8950f10a401b82e8950b116c1894a8388aa0c4a302c1ff08fd176e01b82e9034a181432285da80df0194037407f80ce01fa540c365095618bc34086668c1319f43044a7f8d06179a53ec0e902e929ee026807e94f3165c2d1c67d0b4529de33e85c294eb171433f85a494e70d0c1b24449859a143c14f42bb857605bc16c41c9839211223edc4e509ce1f6a538c4130885) (ReplayFast.packedGroup 6 0x29dc2d1832d0cd9309e2cc861906792c262508b08984b10845474c23849606921c1c4ef09d20e0a547c031151d308647e8429124d307e026832901053076191833c98372b4419e4c15806a0b9a563c031158e0b9a609c04700b5303648287db11ad2dd65ba8a7594ea191a605c44d064217a20a8c1511419301e09983de8cd719ac08345e18726041a0a8cc0713ae30346058a1102a21784509415182a225f46058a1106a60e341f58c0d1825301e60a83f9180d30666068b3180ca2cc260ac15112fa303460a8a11182f2c8430c85ff16a53056606815112fa0c5c47e8acd14e1304e1d78a73951616ce30e833e82a330345398a130b660cf430c859915fa124c47e8319062e046c50b8a11135a054428d8c1187260ec2539ca73180f302c5084a73980e05441c686190b322bf424983b111fa0c6428d8a168edf0e3418f85ea8b67302c5088c070c322bf42cc8151092623f418c8a17086a16cc4d68069072617ac1d8851508d2286c202876e8b67302c50885e113ae301c30c85ff16a625f430b85a30b66252c6088a728bc3301c30b85a302a217840998155129601f4608c04d140d303e5068c0d863a281a605c31711fa01945068a0718130c7459843c9809a0bc21e1c3c306060f22603c151067530162858be4980714dc1eb4c01809a0bba5ffc1ff17fb116c0f34bfb8c760eca5fcc2e70c760eba5fbc02517eb011c33b807d15c201645f9c2bf01a607043344a7380fa2e0c0998aeb142517862f08a11062e0c5450688fd142e0cec01886190b32192e0f9806e8bc30c0c2f089ad14e625f45a986010c36192a2f0c5e10c32192e19d8a0c8bc30e4c03483030b322bf42f5849311fa0c6450b844d1432192c50d85150761054618183eb07f20fdc50989d714360cf430c86170b3217142ff85a316a625f40a88a730c9626b450c80690726124c2f488fd089a17820a8c13302aa05444a589ad17e301f41c98bef800e041a5f6c04905dd178618c8a168a132b441734493806201b20ebc27703ad121655481b288fb11f418284848393124c0e441d783ae178416c45078a0e14241894beb862e04941e04be988c22d0a0c1c18305bd152e2b282cf092a152a164c4d90a162c9412c82c90b6e093a5f3c0b101dd2f96086829e97c7186c19e4be186460cf42d5807e961311542404a89871a2c22305c59b0b321804544860b05d1115e1cb833106250e6e306864c839707d40c78311073a0e6c0e58af303cd0d2e1a58456977b102c5de4bdf889614442404aa18c12164c5d3460b80921644305805900b60bc413d8aa09763164c5804ba780920e345d84a99974e2a622efc1d30bbe10b25eec049159200ac2c8860b0c320164177833b01ce0fcc03686670b3618bc30084cd05d12f6e188847e97b30464309c39d0781177e30985de97af00fc093807696f7009c5bd4bd586ae0d745b84bd387462f4608d8a98979f19f432d8b20979b16b419d40dd8662037256ecadd0b1d2a6e08b8a9a88af121423f850708ad160e2c1859a97970fe45e4c135178f0c8c5e1833a8b5716ac3104bc58bd2185a5e1c6170b4603e25e0c13500f92c861fc833a8b5b16543104581801a16042d641a38bb200340d1809b16412efe0248ac9804a2b225dec527077d1836306861a9777196c0364bb986660f7a5dbc65b00dd2ed61c985ea975f13745d740bd804202f40dd4ba587422e925b7c18f16dd2ece026832900f92c060158b0105cd2ec61c8838f00560bbc02c80d505ce0ba417782f106a2104c5404afb872e049c57d4baf835e093a5a3c35316a618ec5a34bad8c06181c2998595016b02d4003805897570d341734ba9813a2e32166c50f059a15125a0c047006a2dec5a08b52974f0b2c0894b53806a2d4a5d2c46506252e8e013804716f616442c785c50b460bda5d0c13501f12e7e0fb8076973b0ffc1df4b0d8a422dc45864b9b872e2a125ccc32b0bd12e5e54583ae972b0d345a3c3ef168d2e4e0538112972316445c7c5990cf906a60d48020971b04dc1ca810696af102c1df4ac996ae2dea07fc0ff15912aee1aa85ef8c5217ba550c1c315420f92317c34306ca0d5455d862e971717c431a83650c4a0e3c1d74b13962605d25c4c393026a2b2c08340f781fe03dc1364b8782ea2e162e885a88cdf04743374b83865a2e0a17bc13505ee01f25c1c13f00f92e06053803b06be03f40634b7f86d20d2a59fc18f167d2df60238058951f2a3c0364b7b81d201625bcc31903fe01da5bbc21103c52dd619681470101069e05380c5034e00825b9c0c509be031a5b8c45908af115c2614b6f818a031c26f824e96db13741294b6b836606dc218825096d304cc2974b67894e149c2404b658732130c22c831296c710841744b618bd619021d2c3a5053a044a067c1cd00b503260fc847e8023033c00880c896bf116c0fc81e296bb14842614b5b8ca6184c2164b59862a11ec595c5290a420e6459584c296af2cb40364b5586a6199a5a9c35305cd1916288847a8a930b3428785488bdb10b432285ec96a30bfc185847e969f19542ea4b4d88aa128c23f42fd8b8e0bf25a5c0490b0e181c1734b49842a16da5a3c38d075d2d162d0806c966f06741744af385922c9206ec54107b9036e06d80dd00412b762d1807c9597171c2d4807c958b07dc5974a9d841201fa53dcb4105d1)) (q (ReplayFast.packedGroup 6 0x3b42f181d2998f10341af83c298cf048c1e14187998e263a008c0fb081a048c1e1818718ce0042623c0fb06be311a654cca900b103fe02180fe864b0c943a74cc7944227945df88b6998b09040654cc388522832660c39d022932fe0ad829e99330c8464c4cbd863a182a1a0c3fd068132ee18e8b3099730cac3a74bab8bfa2eaa65bc34d160532c627784eb0611311e09180c6971b01240158b8d00b518a661c862907c92e365f682f118ee0354658445188a2311a599c14f16650e1e27483869577319400845db805603a41258cb70bb50a5e174865d08e502865c68acd052e028455d4cb7801602ca65ac609174e17a2659c44d064e17a261fc44d064e17aa540c633187d0d461a8834f15012eb601580e916a60d4c5d64c5b858e13b2292c3591965147e28f852518b50dbe1df836f0ae532ce054839e95b7108456d4cb18c4a2aac1f24af381d201740e681b504922bca657c36901b932b629283be981701a460545ef868617bc61c4cab8a3611c6226847083f710840fd4adb839a07ee02081fb15b532a6057857e9727046c5c94b5b88262d6c2214c218caa19e2329c63f0ca60f9232bc6190bfe308417446298c52195a605c3931815329e21489d6849b10a412640f589120f5a070ca87063a306a052c0f5014a0382237c03505d10936226846e83b700f40ed824c994b0d7c5804c5d862e3172651c06907262c84650cc0b0c2d327e08f839d078d093612681b287ab04dc1ca83d485fb01a41ca82fd17513246053811b018d1d3e0348c9083630e8c3a741a987f6033e16b8176808b06c40d4400f808a033c0074c9d82621d3c0964a8d951a01ba188c3030622120264dca1106a625f2016c02d16a532660188bb7976e0cf2064c45b019127e61f583f713f12d9618a8b64992f0c5423d8311077d322e17f8c8a992b0c9c5f64c93990e2e62648c3950bd132360e6805c95e703a45bd800701652b461c9838d13752b361ca8137021129f622d821503c916e62dc83b08227091c121811294bb0fcc1fe8a5c802f07e400b481d83ce2bcc0f148118b321d923f6c2e70ed32b441a047658c32313200bc01719191d6e566806c8e9f029c08a458389ba093a146c4ad097610da0eec2810589005e00b84a3006201b42cc861910ee0a2442e4017812220dc22d821503c6064c00b81e5169208e40ee8237051a10dc25684d509ba120417f808517ca1d9a146c23908fe11f417f850b18ce02145f287650eba1d6c0ce884283bb024422d821503c606440c98013002e006c0f28b490b0608e4035823103ba0a0c146874f086e135426d848101960c54098875d0ec60ac43b4474f847200c423f847d05fe142c0428be5026601b43b1874f018a16740b885d10fda29f440e45838b06023c4084c8f85d22b446264c8d8b0620425a5c02b1695069e02181a696ff0c7459041838502060a051c23f014516be11f85ae831708f40c54681806a1a0229dc2bd0a750f2619483c8873f0e7c5bf4afb862e2bea237c46f05d12f5e18b8bd6963b116c58e40bf89b202fa645c30b0901322619e8c8795a20ba25c0c11d170132161ce81190789320e22d848099030fb4601485589ba10ca2c1c85500ce013411f823d0062160c2494c7f88060f0263ec3f7067d31ee1918067047e08f4023802b067a161c3104c7981d202ca577c11d15dd31de0248c2e973b0c7431d4ac3872e2e72016cac3005931d618a83c097330c7c5cc4c73808e2e0a638c38d07612c2e1708b0a96030c5c5eb8127007e029c1ce80cd018e0f1c26c828503f6093a281c3d7082a0d0c2818aba95b3046c0538b008b730bd419d40b587f200ac1a980e915b216542dc80b4893b0c8c24e454787b6151a54dc3a3153529ce1d7831f14e531be22d81e297870c8c5e18b208c270c5c3094c6d83d6078a635cb5301dd2e661f9833a953b0c8c590449d953a078a24bc38d17310f7e24e830b092d0dae1b583de97d3085c5f44c69879e30fa633c28118cb1364127453b8aa613fe27f853a98c714846274b91804a011c5c8805a858b0b1416f4287850e0942630c28709a6093a62fc4d1051d317608f80768f4f0cb43d34c5b8986117c171845698b303a42e94c51809231443264c578532078258acb1507612f16187802086732f1419c404b809604e403e4b1789a602fa56ecadd00b11dae11a876a801f003c58b4c55807a2cfa629c323008e0cf4628c5ad00b52bde1988af6989f10c421784c2989b0fac18f833e97bb0c745ee4bdb86062f6a625c13d01f13126190833e98030ca46004b1d83fa2c72623c44d08a617b2622c3ef071a06f2600c6090b460134600807d06c6301a621c04717ee0674570463b80920bc21d6c2e70c760eb25a2c3b1168a18f2620c397177b0c545de4be784e62f9a61fc0d70c49184e08f8612984f0c746134c3d808e0c8c5e6cbcd00b130ee00d801301952ab60218aad03752ac655884f298730d0c1aa4163858a058c12e82de85130c8419e42678512099c16f4c37826a041261ac329180130ce191833a8f4f051c07c47a383da01ba3d0c4cb09e11e764a5842912cd1e5e0238add00b50596120824702c91e563ca87a70f3a0a843d147958f2a1e8415487968f2b0a94157879494f700ac53d8c2e9863014c0104c2f80560162616c32300fd30ae21981fd086d30a630b833c8cdb) (ReplayFast.packedGroup 6 0xc8c00b803119b2307430c85bd10c3166453845bd911e207c2de44b792aa03cc49981d9062a12dc53841d981e621744b3885d14a2217443088cd19b621740f68a8f03b2285a430c99f056a336a32ec31d06751616125865c837f00c40378ac70b361614266806f0b36164c2cb8065037d0ad601882b4902f00c454945bd8062310c30c4451899a105e1a78450837f2b9c0238c1304f632a40cc81be856b2a3c333806d0b36164c2cb84cd00ca011c5c88b7d1952067407581be81e700c40798417102e16f4548801700620ad404c806f158e165c2cd859d0c022a2c1748aad19b629044f288610c12168c32f80c903f2283417f830308fa109428881a7149228841948c351802012c1f4835107220ec2556c2b509752a061fe8a388cdf2ce440e42b58076005c01880650946129c66c8a5314aa2184197809913ca01bc563859f0b2e166c1a685f30b461824300865f03f2012c1748a0d084a03f415a8a41144201343ed83c9186a2e0c2458351072217a215ac45b062a19bc24185110a420b5c40e82b5049230ea2dec81701e616f466d88b68b7b03cc20b8817015a005c66d803100de166c2c98ac70b2e168c3048ae7144200c4609827b008e0ca461a863b17661f6c27380d503860afc2de825517062a022dec27b008e19dc03e81c10b7912de54785990842186425b80c8951307e4240481781e600c44aa806f0b32186440b894315120f844ac4a8981e600c403785990c32105c25b859b0c020ba421084ba902f105c4aa80f3006201bc2cc8619096e166c30082e908421674545881710262ab44ac8c4d12be149454d8a8912d607e423e851d0a46130c0c98acf88b62072556cac7069a0c542068aa718ce257c293831f12d60fc45674aa7872e048c63f4a8d80622a3449d4a8987ee14642dc45c18b8203ba49dc519151119a609b893a882f03cc42e841719b6294220bc85d12cd06fe0df84170bbd16f606982bf154d0d561aa85bd01dd03ce5ed8b3b01e62f6c3348031151e01b421085970b46010c2db8b3f041207343ed8b91115d03ce443895517b62fa44b486690b6e063c02181eb064203cc4a18bcf151e25642108223862a06dc11180c881e719a45ed85b7042608440c78b1d102e204c02181eb01e6199c547834d08422ab434181b70592088c23e4bdb83da252c66f8a0c8cd307b442e803110e221d44b38a1717d200f4535866911990ed628c83b49677309432f4b2d865a2b72592c42101910d2e5ed834a95e704d42f047698ed20ba2549ca8f00da2e442cc819d17ed233e28e84c289770c5406444b789460a244b442378412073411b4465865e0e540a38c0283b3108432f403d83ea076401e84650cbe063c0d981db09ba10cc25b82e30976106c40e81e3014e084c618485d801e023c0f9800f00622174037859b0c020ba4210865f198521760f98cdc8fe30f2461a8bb30fb607145608aab18d119962ff8b2c8cb73184065460b848e3312232c241048a06ca230c46115250b2e54e81bb8cb6124a0dacae1039a2cfa05ecbe913f902ee06a862e810b085c576400f8fe222dc3f882dd0062279459d8a0d03e6199403784210b36164c2da860b12aa07d40c78215001e2d0c0f08085061e119416580bb15e6263a02ec1b500b902ee0c781f5008602f459f81bb004202ec592460b806201bc59d885d10c2333c3058a208fe31fc464c81f3006231c45f488ce99331fc459d88a68fe3332c0f98cbd006201bc2cc86190b36164c332842119320b745f481f5031e2d0c4fe81e108ca2e646698a670fe232fc0424ccb83e632f464c820919962fa410a87f0997b00c40378c99197a2cec5034ce18a82126a669c06f0b3218642cb85a306462b9c62ac0f902da30ca24dc217093502165a1830b03ea0854007808496c717fc5b14879971e186232ec2d705690b7604882dc88db0ba432e846c8cbf076462a42dd83e621e416e803117d2334c66c8a550cbe294a669c96b0cbe25a23f8ccd312ad19a6334806c8fdf1fc43f7826c99af2fa44b4446d889a11b2663c123198d2b760238adc90f3335c43c8cdf80622eec60e4cd58b3201b2650cca10511310e2ff86170c360ba42d1859318852fde2c885a517ed2aee07d812306be2aec663460b8062182a32fc44d0cbd2cb61748421167d182e194860a95cf2b9c5968b7c999f19a45734b27869a1a0a548c421152111ae27484eb0af50b7604c846b05ba21e659d8a0c85bb21e423582dd094a0654018885d116e2184529864b0cd30cbc02385970b36168c2c9807d00fe19a402c42dd90f211ac0f982dd006222dc57380470b2e166c2d1859300b607345f48a53065e2c9c03f487992aa11ae16e8cd510f233740f888a708d612946674cdd99aa336e0188cd980de16645fac619183921e60f98bf488d700c41918c1d18f6186430f86170c3617fc33185a30b260ba45fb846b091e21e25faccd517d20654018806f0b36164c2cb85a3064631c443b88cf10f22fd266accd519af2cec4a54cd597d207cc669c03118e225a2668c34d0a13142419e4ccf83d600c4666cccb041208dc0e68c529997011c5f0466981a60afc1058668964f08245934cbd806232f2593c1f5046d2ae61ae8ab889c71454593448f89c613942474cc98642306a638c321176d069e1f78c70817702ec0d341b5839a09240da46278c4e))) (q (q (ReplayFast.packedGroup 6 0x22c04a894b1796229a079c5c50b4603ca06ec401072e03742a083690a3e0dba244c15b07c511a61988ce0882b105423485010bd911ce3268a06883f05dc15281a6838f071c20f844688ab04d45d942f985f211ca220c08f005910fe27284130ca50e6e18a852716110c9e18e8bce84cb0e6c5ce426388aa0c5422b4261864e21ca122c3f9006a305c1a982f517f1059618e8c16816b09141218bfe810b098c41c8813005a1ffc04a82610b4605940428323016a1fac023843f01f102d61308323016a099402680470fcd09962d182450486091c03e807f026608245838114816b02143ff87e5016a1102130c1650c2e2a7443641e18066308a0b2c7ff010a044c0b28819012a1f945488824810b02143ff81350646078404e82610bc2171c30e8b2084c304d413085a31766214a130c58f03b202543f541e1812a078440d8bcb0fc5078609a8323007e07843f583f9072612242e6863702ea0ebc071834d0c1507865e5886c810b0984132810302be07840424165807e05920f0c135048a090c12081f703c20894114877d0f120ab43c1408584c20994081815f026a0214403849917661fda24cc5a30932185c6244085848a090c04244998b46185c1fe83f310121fec2fa8289100d12262d18a7701e510fe5c18133087d11061fc802b101a206454e8c3d007e186407185ff196e182a21fc243048e209c582886882cb049c0b24327848a090c0fc8bfc84c720e404582630ffe023c1d3885d064e215c43287f2864f091410a42638ffe023c131826104ae09943f78245048621b40dd8bcf06420c9c42c421984320cd422a84a309310c9e10c8aec8227047c1ce811283e703d442e8904836b13742614187948e0fbc52740f58116003c047889f001e061c0da80f503e607b44fd8b4913ad06d600789e4830f003c47840f5804a18aa007c08b001d028e605861681430b5c2b0400f801e023c0508327166221fa050c00f011e21f453e887880b30ccc550400f811600ac00781b5001e0c9c60d8187001e028402c80a3064e023c581834d122e2c8430b861b0c12164c64a8c7706c6038c10a8c3b18c20bcc1c240a3864e023c47e8c1b074e00ac02480ad064e2c0c17484cd067a185c30d86090c1e164c5ce8c9518ee016c1a18c3901ce06640ce86230c5e0fcc0518cb9072a04dc07a40a3815a028c2bf82f303f21b1202cc02b00b206d60dd8cd517b90166015832700b223ec32b8b2080b302b41d389270b7a0162050c04300560a246288619039a199202cc02b0512314430c86170c3617fc304859316060ba45ce86271929003e0158049064e023c0da80a1001e199c2498a8f0b2e166c26686090b2618ec5708059088210fc07684890bbd06d60c38043009224342498a8f0b3610842c981b491f723ec2de89188143028447c4aa1872e0ffc5718397062a0d7c2928ac30a522c32549c02b00de16645ee47658ede1d92548c0490c9a16b45bd4879811e12244524187811621e40c3890c94fb21745a488b8830f21e404781868a5b14b42cd4879811e21e443f8327009223c44708b7b0b262f8a313cc77099a11043138c389487186430b861b0bd217fc55049e78746056c5dc4879811e21e44f3447d894e11f251fc4a710c521e619388790679279e32686190b3229c44474865971e2f72431c40b0a4e0c5464b8bd508f518ae1938bb688fb149c23e45af852628fa255c3331735122604580a194fa2a4c0508a91121a02b425589e5002e019402480ad006e0c9c520867d0b2e166c54786670c12183c2c98601085610941a7863b192a016402d84e5091112ae0328049006e0c9c4f3886310ca290c33e8a8f0cce165c2cd842b084a0d3c304860f0b26180431d8c9500b2016c244ccb5174e1224073819908a60d442bf84ab07de16bc09b83d681432a4c53e8a91074e02b431589e5074e02b44868049006e0c9c03280170cce124c54785970b3610ac2128a770c12164c31d8c9500b2016c27280a08c57012401b89e710c6219448787a300ca165c2cd8667151e29dc30485930856109464a805900b602861a18c3901ce0664315862f0afe02842d74a939522023c549818711dd2a4e4868bbf131d2a4604788b694fb022c42e890c94bb022c42e88fc8bb72a1c3018533085207bc2ed4a3f83f229f23d1c02f0f45218625380c886170ff419f42ff86160bfc5b346c98d7e067c364481f806602ce12580b2902f0c2c5a145f3951631122deccc9150d093601b824c842b08545af452d8c020baa258c4b10a59167e20687e08b0b149c53441bb83762dfa25fc01316bd12de1fc8a5c896b0fec51f43b3896a12fa1adc35b0152031a15ac315161d088e22d8b43031e088a0ecc04716f506fe1098c5681e704d45f8402d81e606fc25b81d9056a00b466d8a40856b336c4c741d9896e06fc0ec80f305690b2e1c983b2856b0ad41658b5514810b2e4c782b590ba0b2c5aa82b5117e2d540f68b3b14210b2e00b8997059625d404c881f0646205c44744b7837e03cc4998b5512b106fe0df84b703b203cc2c28c250975161604c8315094e16f443089e514aa29c4547859f084217cc548845b03f2197c2418a0d0a221612548c1ed0cbe2832430cc1d10c218622dec031131e336460e86190bfe0ba421081ed0cbe25f20dfc0f303b212dc42e85bd116e263c15a81be8b7b) (ReplayFast.packedGroup 6 0xd6e3058399062a0d6c5ae83c690db14742918b0a84a31364128452b8646182431d80470b4601fc033802b196a2c0c174848b1719141e283852a90d32bf42f58bdf076111ce1c6847285ff07e417f8a8490cb0c8c60d485f814e046c01f86648f4f19bc2404501823614022b4c45b06320c4a2a2c5690a8919fe53a87a68b8719fc2e186808783011c1e085a7185918fe0ff8c6e82230b7c16282c302210d0e26583430c7d21660c0885780e604c2429c0cb008610da143c4d3050d212606a80f0908f143455e8480908b0c8463e4615889a0cbc30a4261812a098442e87fe9087146c5a2483986ee0dd42be41558666100c0aa8af4904f217c042809704c2021416e87fe904b00d4175481d8056011c191833d17c20f446298617038209ec2d1864b00fa177427fc2bf01a6163227ac04714f50f8e2ac84f4831b014c0c643d186460f8a01cc03915a90b061e882c109fd1a863508020903708440c88bc503d1206601688dc90272034220881191e2243448f865712092036047844111ad20262658ab0900f23cc07a88ec8ae713a427585728ff711d421947f78262330409447f3803e07a23f8c22b03c51fbe03385a30bd201f41c58c068fd704fc59647e794f22e0a3f2c01315891f8e191813500fa168c30b8a9c8bcb0c8c2fe86010b46182430d8bb3186a0f3c19d4283842e2c6a0d5c1ab050514362868542841f179410747bb866a2a0a3dcc45b03c90be657e84fb05f11e2665389fa8f0704fc09a89c28efb067c000474f864603cc54e4677976616ac32e466786be2a9a332c5ff1761195e02685f486df01241b7465386ba2b0a325c1c115450a0e1418c648c5f06ac630462b8ace0232313c2b305561ee2311c2a305620ab43dd461d83ee2f5a2facb830b562e622f6c42900010a6609b8298801f05ac007401186be00422f0c3f913f114b6201852c814b029c54c405180a202922d9caaf092516b62d184548a830e8c0ad8af68a5b0e5c5f5451f8b4618243f84503814e046c1d18133021d11ce19680670bd10a665d483f301d22c4a0aec15d053206c2079c61901e6185a20ec1ff090510561938a9281cb0afc13d81c101ca2a52200c5cb02990f8e19e85ad16f90f0601585930c022cdc609436f863a2f32167c20708fd086e0c4866e82a30a4c58e4093963e16a2046c495059e1512037c0310a5a01ba000c001141900162938b1080030004509808d13ae306447e8005114e021c4a5813f1732185c2d18bb3140d023600288a7043602344d6839d02a2103408c83c1069a0d7c4be80930b36180460a4093881a05441ce811907820d7c4be809314e223f210dc21b11fa00c40008a1314222044036421b800a229c10d808d135a029c07e803b14220004509811b018e0d341f5838d14e5086e0008a1314220fac1c68c9b14e502361b789d7000a229c10d88fd0002284c24985970cda02344a5436f843623f40008a13064b124c2cc86191731086e0028095114d00160008a13181e11cc30b85a30c12183c0028a1707c6275c1f9836f135a01a41ca813717420f5c4a58535140e18ec1928cb3087a112c50c833504350dbe1f189d7000a285c239861b0b2618642ff859906de23f401582e7069a10045088b0112fa2dec023854088032bf40008c4514250f8e0028a1708e618642cc836f012e23f21b7c0250c95001623986190b32001433e88fc800b11cc30d85930c2e168c30c85ff15fa00045098c0f1086211c01582e905ce0d34266836f074e0d3c64d803f07c6275c0d384150e9e1dbc4d6800515b10f8e01f80011426022407d868312961e9c4d6436f805611cc30c85ff05ce0d3430b85a30002284c508836f13ae103430989ad0f4e02244a5436f88e61864508802b0bfe0b9c1a682e90c42127c0008a13181e210c42383f306de26b41ce8b01177a25f450d80e907ab0b5c0bc436f899a185c30786190b8a0e541ea8ba90e9e04dc2814077804e32a2000c0231296000452e8a168047283403b8a11181e0dbc453804707c6025c4eb8bcb17862c844d681330c360e8c5e8859300450f8e4538047181e210c42388fd004a01b45c885970b36168c2c9867700fa2fcc5be436f80f2025401688fc80ef01dc47e812180f200b203bcafb12fa02544538027012e275c0748a0d181e2df461e8add0b260ff4099861b14360a242fa8a1880472dec4be4001941a00042cc861908e500061b78001006223f2000c41d06de008c0a880770002275c04981210a3d00061b783e31422000c0008c0f080226b45c485418116252a200c36f0046054420e807707c6284408d897d0802283220ec1eb00e2107228fc8a7004e25f21f1c36f07c600c420ec1ff11f90f8e1b78031006a23f45eb897c86df0dbc508806d11fa025c50689d70a3e01cc08f8127135a25f41f18541143631040a88849108a0d741ab8b7109060a3421b841d1039150660783fd05ae15042e885b28a8305dc0bc813501d2252c04388a687c70e5c60785110776149c50d83fd05ae0c2c30f86210c22127c2b081770a6a04cc09a83e30666252a28fc9d7141a303c0a8851f0a4e286c10283fd05ae2f5c03b897d00720c2c62c88a68a3f0e5c0a88b188a0300fc5bc4499851a11ea1b7c36f00da23f21b7c36f012e275a1b7c1ff141a0dbc4be8401981e305a1b7ca0d02a200fc03b811b135a)) (q (ReplayFast.packedGroup 6 0x1244222426d89d61414585425780c60bca123c6d50da105560aa86ba83a70b8c00f8015090a06c62688436831b095c2598abe82a305443a041558d66156c35c41518e7e156c37e41238de61c4c2ad871481e71d1c3a185550dfd02ae3a287430ab61bfa038c0f31256209c0aa81231472054403880ab061e0c04171830714aa27fc468887b14da0c9c2408b2b14c505560918a39015629b401684a301ea29ba091c85d0245054651c808f14aa03cc0aa818d00e20c3c00f88dd009a054448e81b116fd0546079815502a2239452a88dd031a01342fa892500e20c3c180801f17020d7c3378ac282a303cc0aa8a5511ba063402685f5124a02ac18e830d060e054448e83ff0377300461441b18c2e168c24e418d81e602ac47a815580ca302452a415191ea0594489407180e203cc016892a825313640dc4071815627fc52a812303d6023c11780710b36180401882e910ba108403885990c321674545830f060204a41fc81bb0b72191451e4129815602140a884150fea04a20a8c30f05c60c1c42d8a3d16b228aa094c30f05c60c1c4698b591189048e49580f381e62952087c5a50cca169a082c6db01ff0aa437340f381e6022c1028095020a03fc4a8888d0056012408786070c02165430d8b7b16fe24e45eb895c81ff0254082832301fe22c4015810f0bfa181c30085a30b2a186c07c8b7d02da0cea087c0f3012a08140828467061e0c0417182e905ce10842668b4d08fe08cc11a844505e61b1c37986b50e1e0b540ce81c30826177a082c0ab13fd03ce180810f15fe025404581050246298c1228129153a186430b861b15fa17fc2c980f3023626944c588931042208c0a840f3953a186c2c986190bfe2bf430b832301e627444dc889b105620b40a8cc450a5504a61fc896d12a224e45918b7f0236186449f8afd1821048e180810f012a080457f808b020a047c093896b11a20c8c00f80150056048c21081b7039a1e5c09a89cc824700ac27a82e901d217f44b985ad1315043e087809503ee022c187801f03c60824114822502462534455802b1999048e0f788d3078225b2087c1f7061e007c0f182290d95042e08582a3054a1b3a085c6c305561c0a082c0ab020a022c4a341058156277c07fc04d061e007c0fb81e304122f82055c0ab012e24aa07ec4ff0bba074a055ca55147202ac1948b3081f7108464440ab80d6024440c40a98e061b9415086ee80a3035413f8ab509e1013e02288e1084202a448b805111d2013c14e8b1c80a305442e1404f90061ffc6278421008a238405489170d02180c54585fd0b46013c2db8051041202ac48f8353121a03ec495840906d2279c60640fb87ee0ed2055c6810c062a2c1a9838d075e0fac48640a9809e01144708421015202ac2d285ff08dd02ae08c8803085e10c43ff8399163a16dc14e82090156043c599813311ae307c48240a9900610bc21887ff0732013c02288e1084223a404e815100a212f429080a90bfa29dc0828133031a03ea054c8e1062a20941a680a881f729dc304810b072a247c20181550612235c1b18c35120902a620683be80a310bc218818f18562b3a027c04f008a238447884210a2200d44868051122e149c054892a80a30d4c07d82f511f5013e02288e111e210bc2188421121a013c028891706a61a041fc80fb0c060bd45cb4051921a23c4470803510061ffc649891f07fe0ccc1cc8315077e01441e2404f921a011447080350842013a07dcc171219014609489e70912056c1a48aa516ca00743fb404590061ffc210804510fe00ac02888f1121a0ba46498601123e186c12383e1122d02a61fe876880a3011443f802b08420144054892b094224344948321191102a6022887f005610841748431085e200c02180a9122e03ec210804501fe0d3434188e9072614643018a8b01f903fe43f802b05d6180c54580fe80a310c42178803008602a4028891681ff245c28c83ad123e2a6c16588e881fb0ec41fb890c815303ec1af812306b50146028892b008a21fc0158421121a0fdc3b44051808a21fc02188030ffe1084028891f01fe313c0548c4701fa245a07fc051123e011443f851d198e03fc48b418d954a2c7207fc42101fb24340158c8e80a3103c022887f0056200c3ff842f086210842928c4f0742147429f8c2b1916243456f804f85d2219446b404581321ffc4018045048e245c2928c4f121a2414210808f11ae0ca447880fd0086200c3ff8a9d07f2186430b80f30cee17fc2d1860911d204cc17287db186a0f2405381b1069a08241b1843d019603fc14d8051035a06341364045811e235c48f8811009e245c0228cc6809f243407e804308420fac48286770bca051c1728b2711d101163ff8803048e03f42188043085e0d7c1ad81230a422c2c62780a910a60114027881111ad091e1af83150a4a318c56140ab848e02ac62743ad871a0fb41d648fb97f61a02476cab9073d1f9e3f38a708a63142c29848a789a210ca36ac6d70ab61b5243ec27f156a1f52244c3a3066612223eac4cb09e51a965b083d686cf139c12a863306cd1a6634c869b033e1a923e4cc2108851f0e01b850889df1f243ea82a50f85111e0e3844705c600821abc527062a129c1018a3f09020c442188b7106ae2ef21c3c4ef070d21e62888c828fbb1f743ef855b0f9521ce12e825902cd) (q (ReplayFast.packedGroup 6 0x13ac0da850f051a06bc36040bf89aa09b2046c08d0e160464379871101be1c4c2af827900e202fc2b28715018217dc33a83e28183007c00a8019003a0a9415d86e90d5a143c5f286a0817f1bcc38580df0e26157c038801f002a006400e8577018205bc0b886a10d5a1a2c05f8c050dba0a8437440c18e2e0af438587130abe09e441382d90bee19d43d087070182072206fc6f304561c5c2ab82bd00e215ac38a80df05620abc34286c70dba162c31781510d6a09dc16c422b904e159c11581d28183007c00a8019003a030435041c985c6007c00a82e1003200741c484d7070e130c28586e905421b7406186a081bf14ec0e483cb079a1ab406f870882a3007c00a8019003a05c43508b170d1504661128150811b0234388410584422d0a046c2330d6a09d4389827d011a15342b8856d0de61c5426384f10cf2178c08c81050e19046638986b504fa09fa046c23304ea1c4c046871504e608bc35a870d003e00540db81190d8d09fe114822f0da6192c3634275904e0b8c17084e90ade023438a84cf0986142c37482350de608bc15186c6820b0ac415786c70dba11dc0824273904e15b426a807104da1c5c2aa82350de509c617187fa848f090426c84c2847314c40f34223857a0adc37840c38186088a116c3690dfd08ae267826c8183030426b8222844f135c136422385c20ef41b0421d953e1892082c1af043902a608280a8843b0b8c1ad41b585c60b8412081b483bb1b0c15786be820b077408241f389d213ac2ba40518e861c9434886e30e3a02c402840df85c2037c1b641d383a6023438141dd855e0a9436c41b185c606c20eac2b10c4d07262a882c0835b09fc3ea417d82fa07720d0c03f19210236288808c83370bd45d34185804e31e20aac3210615054e0b581f2824707f41114119833a0002046c123045a1d1c0468119058e0b7c04682810dc60acc11586ca82a30c3c00f87f08247089c04640ff83361adc35881a10d5d02360e9808d01fe1be41458123061a0c043798377077e087207fc08d03a60a3a046c1d302461b6c1168705011a179c07f40ab828e269a046c1d300e21c042ac86f902461b6c13a8239045a1c141e583d907b61bdc35580ff01ae074c38084e100e202ac116870505c60b842878aa5059a02342438491048e054415f81c50baa095432a86331582189437d84db0de9048e0e98aa90e0201c42ac86f90d3e074c3808071045a1c140a986f502460dc437b8155095a137416886fb0d56035c1be868904fe1f54316867107961944138854282ab048c17082e3154a1b9c11d84eb04822c2c27e83710dee02ac38084e105360bcc0a8837d00ae1a2413f81550df6104c3ea83430ce5055613f828d032a06b40aa81c9101207520a9c2e101860ee41da411983a60c34180827302a6061437c828b02320f14554821c823309cc55481d304e6054c0c286f905161b6c08c821c85170dfc379421d8db6005400e8689043a1bd406583ab0162265a10ec3770de504660e98153045a1c1408c844901fd06160c082cb02a7061415c822d044e1d1c16d82730516005400c801d043a1514276815310360eca0a9c30d060e054c1b5421d861e0c2410e87f3057308b41138747003e0b341158b2e825f0c341808015003a032c1df812e84e7074c15c807104e6156437c81810597074c34f42b980e209cc2ac818502fe1a8a139c1d30e0205fc354422d83a601c429a822d064e09cc2a782350e0109ce11681d30e0601c429a8235064d08b6038822d08121d142a8872e845b14d4038830d06020054183801d045a0ae41bf837b06ee1a541b9873315521c841df872907ba1b9406583cd01aa02c41398625132a18d41fd85c085731c54116c0710aa214d41868301002a0c1c00e822d06fe0dec1bb868d06e62aa438c83bf07ba1b7c06580b11332265c29b85151652128c4d0422d85722aa436e82b3045a1b1a15cc53503a601c4175828f86f61bca0e9c07105a6074c29a855305d60a3c17242718156121c24a8491048e05440e28ac083a7074c03882d304e2048a0e4c0ab038607040a881c9048d09c61d081d30e9201c416582d301561d3414d82f306ea054402b872104e2095c0aa42718996070c55941d3874209c40e9874484e30e840388271051e0eba138c3a104e21ccc147c37b0e2909c61d0874d05361d042728aa90dca08e4138871506ee1c841e0828f06e60dfc25687290d2a18ac06a81710dae2f9c15c81c50b7d0f06372873b003e005435d81b90ef90e861e083e10829074e1d081d2882b01c42ae8aa9055e1b7a1f0c41505620f8220ac3c108130dec38843e187820dec11786c6874311dc1d043c180e2156c16980ab05ca0a94376850f011a0f0411786cc87830c3c00f8c6c85a30b442a343b589be0d82175c2eb0e0a1c0c2a886f8831b063413643af8e8a157439742e585ca156c2aa874c875b0b8c42a43a185c6229a1ccc22903c50da6397855f0e850d6e26e843886930b8c219433385421a72193c7430e8e153c3a24129803e005426a81288613007c59742c38236047416f82c505863272113c22d061e007c11381e285370b8c14d41c985c607220cdc6c90336067437042eb85d61d342ab873285d715742a9873485970b2c3a4855f0e650b963a585530e91074e62f81d285ab1b6c15986c28597156c2ae87308537) (ReplayFast.packedGroup 6 0x11a2051c0a3051105ee04a80bc82e3116c18e864d19121864210800d0436120a0b7c5ab0c99054601b8c88829b211428c83f71629035e5658a24817b02f444f40c188b61e9a05ec9dd063a02f401480c101ae23c40f88bb6825f11241414129989a27ca07fc61701fe18242728b9c818327ec06b80bd018223c40948942818303044fe8219038e0852094cbf50b321e8a08cc331072e0ffc60040d7817a277408c831d01ae0cf208cc08b128501de01486190c2e186c2ff859305d20b9c02d819900ed035e033802900920c7430c86170c3617fc2d186090152164c3ed8bb3173a2fb402d81c5057e035c27281d104aa17c431986590232122c2f4834707a60d9208cc3e505d104561e78bec81e7019c014831d0c32185c2d186090fb62ecc5ce8bed18a2082c245820d01ae07442f5849701e5042e033831d0c32185c30d85ff0b4618242c987db173a066c24585e8820b03044fe40ff80ce00a4024831d0c32185c30d85a30c12164c3ed8bb3173a2fb402d81c5057e035c0e885b10be2172c32c8443083217ac3b78393029903f62dd8c6a81e716c41c98400818709940e28c5107a209ec07e40bd81860004478802d018202f206ec39701ba0cc457140c393ba000401580c281e30c7464485090c9a09946288413099a186c0e185930bbe09ec63b40df83fe0e6a061c31d0186314206ac31d0512113452140c780560c743268c511912142413286170c3613341a984130c12164c2168bed18ee193c06a827b0b81031618e864d1912142413286170c36133420981c30c12164c2168b5b192a31dc32480d50439030e0e681fb1911030607a89dc817f0cc424d40a9847a08fc2bf408d802a0bfa038cbbb02a901461ce8c74808b041459f401f863a06ea00ac0bf0029006618e865d0c1a0bc200ac0190232074c04680450029007651a89fb12ce299432b8a50802b046400c807103a615e42be84f7002a0b8c1708aa5050e02a200ac2e30232006403881d30af20b842be84f7154a02341b9837f061a0c0441c8b57061e014423d81f3003e005400e80ad018e182c58584fd0a7e14f40608195036e01cc06180df124e031448b40df80622a3c0368597099a019400c811903a60c341808071011a20e45ab830f00a211ec06f887514d6299452f8871082e125a06fc4cd003204640e9830d060201c4046883916ae108c06f886f10d617bc39240df803201c4062c51b0e89030e00c811903a601c404688390e421bd415286ea8183006408c81d300e2007400a865b0af902fe12b808c808b103c02240b180560f42054c119003202a2028c0190232074c2a682e3016206c421b808d098a136c26e80bf0afa0df41b882f300ae014205fc0b105c610dc26e84350032046423b81b48163006408c81d3039202fc04680190232074c058830d06022d5c00a801d0afa103c1be8257018206bc06588570d4d030618783010902037a05fc019023202fc0e481d2817f02341bd837f003204640e984f909ee0d24058830d06022d5c18782e3002a0b8400e857909022a945d7820701961a9c097813102f60452058c2e3152e136c00c811903a6007c00a82e1011a0de412b82f306ea0ddc02b85770afa0a6c5528477036602c405f80c105621b9a05fc0190232042a058c0190232074c2a687030e661a5435d87410dde05c40e182b703ad011617980950089006600c80b1023201c40b780bf061e007c0f3830f003e077205fc2430a1602fa038c30f003e04a2030c899118222843a788888033018400c807104be07a40a8407180c200640d584d9002a093c5d78b3e80c7201c488800f12010116179840510250066046806100321a9c00e837d002a0dd406384d9003e09c412b81b704a5006600c856d00c213641dd830f003e08e4120808d061e0c04436847f04be10842c18251151e0bcc04a80448033018426c80c307760604046837d01620c3400f801500320c1c00e80710bf21044257850b06f60dc41f3817d01e6018c23a82f304ae015c0db80c504a63194056825b04de111c33080ff044603c434986ed0e4e1cfc424823b01aa087a078c55501e21cf207fc7010d121bdc06a887c818b1af435c85550d65018604682f3011a01841dd818106fa005400e837501960254098406182320184285869b06661a7a030c82700c1018e391871f0aaa1bd2030c06105e60232030c0bf0232023400a801d00c2018c062829101fe1354171801f002a10cc21b847916d503fe00a801f037203fa094c22f073103fe34c8000817f13a42678b0a81630c3c00f80b10a9608bc0f140b1803a13ac2828151011a0bcc030801504ae0634413822701962c2c09480bf0a22000407f81eb02fe023c11585ed150e06b438d868f0dc217f421e80b10c1226141e4893282ff02fc275850502a22c2c094818d000203fc00e8015044e032c291852900e21a640398859026205fc116422b81fe07ac0478a5112ce336c34c8073124d06b600080370bda0a5c38d87390d6e1a3c39b844d083206b40e187c8831b133c2b1818c843f070c2df41e9861e007c28581dd843e07a20dac1b503ba1b9415686ce83bb0ac40ee41c9845e08cc25380de836b0b5438140df875a007c00a80de81e3132413c855509e61cac078869682df08b42bd807081e319ec06a858901e1054617182e1048d037e0d984348183))))) (q (q (q (ReplayFast.packedGroup 6 0x225c41480d480c30fe4026815f1396059433b85f5134204cc5758a66809729840ee80f080870c744b48959102a328c0b28b7f1266186430b861b15fa17fc304859301f60fe40248b03185e0d3407181a11016066c0de401d8032039c00e8195017a0214021804f11ae195c062865f10fd010e0ca88051232236402681650bea1d3c4718921018a23ac0218881014e07d40c7815d03b6014c010401d8096018400e80bd07f206540c080c516fe195c30c8165033d018602580bd12b2195c52d404b817a012c0858181012a01820c0c095017a221c0b2819c82bf25a40b2874f1342046c4e5406187f2222433b8165026601845e988908217012c078c095117d039e04580dd81ea24a2050c02b1925021e0a9892880970f2c0ca80c480730cd40d84019817a012c01c801901e202144938001062a021c1f483fd07e624ac48f84a101b9021e24383a703ae039c46b808f10fd006601c8019010e16f4000408781c223fa00cc0870072012c05e8927009a17d448f8315009a0c740428397000224a4085842110060ffc51f892b07fa0d0400c87c30c3e185c1a686110b460efc3ed8511091a0282043c03911ae012c01c8001010e023c01c804b074e02f407a888312460fcc073408791ae06cc4934039809600e4078808681bf022c4994087817a021c24380df0302057c0eb4181809a17d450a839706620ffc00f40df809a17d424381810002075c1fe80df14d102ee04580fa810f02f40008087017607ec18b8181012a223c44388c7036a2e641ce8619112e17145d440bb874e121c05d80e6810f02f41af803f024e2bec0f381e9010e2de44b341e9807e2de446641e7890e0e9c07383e907fa0fcc1e1858514c9031601580c518a10776226831d0512187c331848f0b7a00ac63d80c2827b07bc125875c807300e4078c0e1000100e6025813d007202f40788095074e077402685f511920ffc18e87c30c9a0d3430b86130b46115444c40f1809a17d450a8afb12fe03c404a88a881e300d4078415f863a1f0c326810b0a3e185a09ec04b0072057c05e8001009a0c7404285f5012a1f0c463834d0279075e02685f5006e19dc32e80190272186430b85ff0b46182417382e90fb630d421281d3838a1894555844282bf00e405e8001009a0e9c0eb41518a4e15cc4314039807207ea085c31d02a103ee04a8886807300040ff845b062e0c7401b80390a4e03ec2414039806e02f4085815f00720ff41f98965010e232a01cc03703fe116c18b865d0c3217fc1748421090608640ff808700720cdc1db81b882bf0c740428cd1027b0ffc18b809b036607fc22d8ac30c261484337801b03260e7c261826b04d2057c658410b83fe2f5c09e808b0216022c01b836f01d224ca09ec3a70796074a085c3fd07e6259205dc31d07e602ec19e40e78052012418e836f0032197407486190c2e186c05d85ff0c12164c6498b0317da016c2158628813714a4329404b817a079c073809b0096249a073c31d01cd012e025813d063a02f4073c00103de146c1fc8b210c322bf427d86868097042c09e80bd03e20c7459086170b46012c3ed8609009a17d403383f903d200dc00c87ed186a109405484e5038a18941a8863107221954073833883e301341fc81650cee17d43a7813303e5042e085808f12cd04f600080e114bd042e05e8001021607c409e8215119907c600081f10433022c44342158bda07a20f8c0bd00922dfc01486190c2e186c27d86090b262e7402d81fb03e22bf41fc81ef0a3606f417c82fb07220e3c21380a9087d07ee04589668217000405e8a5f117e022c4ac810b0c9906ae19b81aa827b2dfc30b85a30fb618245ce81c509ca0c745f6861b0b26186457e8bc3027204f402685f500ce0fe40148c13015207445c541f392fe26bc5e98a1483e307bc65541c989ca139c176410b809a17d40148067063a185c30d85a30c1202a42c987db0096312c5ce8bed182613940e281d10be2196431a836509520d1c659844281db03a43f540c3809a0a2430b8be10b46030c5d940e788a6110a04dc1e701360254000808f11ae01343fe8801017a0fe418e8b7f03d200dc33b85f50c32185c212813915fa17fc30482e705de0d441c881c8813702f40f3809b000221fc014804916fe186c2c9805b039e185c3048b9d087a168c1fc836f01ce03b43fe8801063a07a408589291582086432c88d7189617c2085c7fd100203d408588d683d32dfc01b8c868137026c000419f8632081418e89691266140449e80690726053443484a712d5026e05e83f9010a05945bf803705e6186430b861b0bfe164c17482e7069a022c04d8887033b223c3a78501112d026e21086090632081418e804906de016c5f680e3033a067c0cc83630d8a1e642bf838509a6026c2748aa9094e0d2a0f3c1e7012a245a0f3c917017a022c4ac8001117e077602681d78bea074e32680bb8056012418e86190c2e186c2ff86090b262c0c1748bed18ee2dec21580ba839b0c6422d8604819b0684066828518c9072628983b0838701a45da41ad866206b20ddc3310361005600a850681b7005406d41b9802a15a20dac0150f7506ce00a84aa8363005457c41af802a115a0d6c015174906ae00a831280430054010418d8bc227c20bdc6190c9902f60bd84410179060600a826282f705ec478417f894a) (ReplayFast.packedGroup 6 0x3ec195853707ea028c1c6893b0c6e18f430785a107ae04fc0a38063011e24ec31e85a1018619f45a488a4828f124c46a40fb87ea028c5228911071a14640a3405b827e31cc5c2805a81e314dc09140af811201244f24057908e1eaa024c0af011602240d58057015e02f402480a30a6e023c2a6818c815f015c18a80890a9a028c0ce8095040a2f5c42380f10a6e03ec16b80af0fa204dc09f82670eaa1ddc08f892d01d2221207dc94307e20c7c19f85370c2e183c2328777023e269a078c20517ae025418a831f07e203ec19f8621093e0b5c078888b02f624da07dc94512ee03ec451419d80ae06ac04480a3033a23c40fc83150a6e0fc418f833f0c3e184416b88790ac1067618f83f111e6236c19f813f0c42127c02d40af8f1e02bc3e8404980f20c540518049164a02820bdc0e902f1052e16b85d281f7019c0238bc71866013403b811f15fe276202bc1ab01121534051841100ae0fc42a680bd033a14dc16b812280af0fc42a6817b07e21cb42a6805710ee23cc4f78841128a0254451802b019e1d9407d89d9089610840a5419d87e20c7c19d861915fa022c49d891a80af06c402b80951236236c09f819d035106c618f83f10676186430b8afd0b4631cc49d895a80af0c7c1f888831186222c16b8319040a0e34033813f00ae05da0d5c031063e0fc43ad419f8b6603c20bdc5370fc2316c55e817b0fb9067631c893a83370044516418d85e61f5c2a48c5b157a13ba044c0910111061e0088a3083030c640ff845b039a12043dc850b156d048e3f08c5b0f95039e00888f68113025c016890d005a028c044854d01ce0c542a68123123e0fc449485370b3d048e2868543157a1262044c0990111030e0f68a8c8113153407380890246000401b818110fe030c4434089811200040f6890c8303000401688d7123e245c40087fd019d039e07383150146116c0e581aa81cf039c58e850b0b6e17e455b82211679045652a80111471039e0c080e7002204520c0c319040e320a0bdc4ed0a8609642568abe82e31014657404383fa010a0b7c315018105462058150822f045c1614169898205a2002c3150009026e18a809a82d312e4476416580ce18520afc02b18a5052e18c82ce829302f44ed40ff81fe05240a584b513c505760268669128103fe07f818713d5052e1fa83ed13c105261fe85e107e227b20a3c0311689048e1fb83f114b50226044890c822b00b4486410b82161e540ea87bd054e1f02085c2d30c461e52051cbe9014503fe25b818c819f037c06740fb8ed232241f583f706462592079c03f02362b52078c13f00b5039e016890481c316fc63540df828e0fac5e340cf8052011c03383eb189a2f1c30c861b00ee05240a585ff0b262c0c1748c13069e07440e781990b01031e2e785cd0b8a168c33540c386461d6a01dc03b004102be43982c481570ff41f98a328147128c10b81f905062d7c0e3819308c20f7c1988c8b16a2179c29184368113290452a8a8d14910216104808480b70fd4067405790d2173a027c31504a6137c29483c6809b04fc055404b828e035a010c0a7004100f60448108804f116455c401f812202f200ec4210245004665d80108033013c32f4011804e00f402685f5003a0064008891f17c20e5c1ff801f0412205a01ec03d004e05ac008892901ea235a01ecbe900310076013816b0039009e00c8be9002224a401e80bd0022009c02588d70022249c0ee80f28097004418e808f10fe193430c86170c360bcc2ff86090b262c0c5f6838118ed009e008809111ae249c48b80fb0022019c2268765123e1ff44008019032a030c051802701ce23a201ec03d017a015c02580fa80af119c05e8019032a004407d80c7122d012e02b82f3081a00ac18e82890a12185c30d834d0c12164c5f68b3518ed0126441808f11b5006606f8019021600040248011122e1ff40b5831d0122235c02580ff0679012e008809111ae245c3fe880102d6012a024c0df0032012420183970002004404888d701c203c449340498216037c00c801102d6000448f80490122235a024c0670052012418e85e505d202bc2d18609015204543ed8bb30c762fb432e814b029213940e283d30c32186c2f585930916016c56081d1169d02be01485e505d22c0c26680670092163c30b8c7700b631340e8819902f6003406880af068a0d5208ac5a30c1204545d9410b81be006407dc01101e7026443f40f1862a0134033803700220c740fc87c3069a0ad45ec88e111d202740b840e79536238206fc001184e1e8a030c3f90eb500f64948011807a0184020820118ba0042030c06b00c1031618b80bb8fca2e7a030c0970031012e07982888023025c05e80bb00ae0184008804a8177018404a889680c3035405d80c51522018205dc0bb018b031406ac097017903160b7845481130a4c141408585261ee2030c01101bd010e0c780c0802300f4652803d062e049c021803d024e0c5c57f803d01120042021caff0085004618b8010808701ac00c40118cce00440b48aba807b01ac04b801d80322fa400c80bd01ce0074021846711ae245c494816503ba238401e887e8087010c05e404b912e2a444b840438086013402587e300c202541fc8c490c2e168c5d98133089a0c7430f8663091e019c30c8c3f071601343f1808517a205940ee888e810b)) (q (ReplayFast.packedGroup 6 0x11c2fa802b018603a40ec8ba3187a16441f485ff05ce0d3430989c5008a26aa061c0470bea266c022897a816f0354016405187fa052c0aa4049818600340168049012e0e5c1ff80bd040a2f5c015808d016e047c62e805100260d3431f8b03044a08a42ff814c816f02dc058c0e9016102de008896f13160ff45e44049805a07dc006802d00920e5c18b8bd70376004404b8317017a28ec4c48045174628240a089b6809301240fb8097005602dc19185910b4a18645be80f9186605b405e40b797ae004404b802b0bfe0b9c1a683ff017a261c3098ba31369005618b812515a614b426b8403072e0cc40d78ae3016e0052067c3150261012622683210512187c331848f0c2e168c2de804702be02c463d8be101f2034c13d820d041629fa006c04901160032032c4290141016e02a8020801b016c032800d0146121c06780df19ae1e7206fc02b191e257a067cbe90056028c3ce82e90c02186c57880fe80b70194006804900b6033c051802b10ca2ca417340cf8146025c5f48047022e033c2fa8a64819f00ac4fa8789191d016e02d800c80cb00344ac80a314be016e0ac80f0808b0c8c2148a8709ea17f430085a30c363152006c0c300ca01240238097008a003402d89f701be31344d386190c3617fc2c98b53020e25da02dc047048a1d3c54e85f5138e186430d885f13390036023805b001a09142fa89990a02048a006c0470646019c01581290c32185c30d85ff0b4602a42c980f9185a2df46098209041a082c069827b001a16dc070405b80b6011c067874f153a17d44e286190c3617fc2c98107048a266a083c03f15b1033e02d8323107a20fc4fa80cf01120572022c04900ca025c0b18045020e04344fe82451341043628089fd0e9e272a083ca01048a1d3c5e189a30a06273a022c04900ca025c0b1802b021a01040228171017a2a7430c85ff020e0ba20b8c9fb048a267a022c041005633241748421008a045a086c04900ca025c0b1810d0001038641780e0821b00440868985168202f2086c011022e1404086800d864620ec41b800c822f045c4fd8bd302662f0a0b1c05b13fa09145e58bc31342140c4e5415d8646019c015884b142a2134647850908a21d920acc865150d016e1918067005611341448ca10a12016c63d86190c3e0ea427d866308e2123c40e41078842011622d80448093012405180570022217451a40fd8852041a068c01100562fa447b84290ed10126016805700ca01241908bcf003d00b60168056801b011c033802b067a32240af80b10c32185c0e881cf033217fc2d1800d01f230b406880fc829b011c2c885a5182608dc61640fd89fe03f20a3c011121216f447b4141823e2bfa09dc317035e06b41ff845d1572184a09bc81f000104c629384a7025b116c54441238f062f0a08bc9fb0e9e2722088c19303c504363a789b2820f2fa447b40ff82fe25aa07dc205097e2b52078cbe9000102e60fc87b880f7015c486407180e22942034c09d00d202e4083819700f6161a05bc17108bd002e00580b680fb013403e40c38022253a057cb9503410226015805b15b6314a038c011146901960088a2880af0044482404f83362922024c011146d005e00b80890a9a012418a8057040a2f5c03289e3131a0b5c038839d023e2bfc56b852f009e282c0458873049604443b1407193c6025445a80e9014629344dd807102e6278c09a895301ea287a038c5cd0b46018c045895280cb015c0248017014601941028bd7012a0b5c0c383fd00220554310849f02f222b4074898280cb022405e4057802e015c5244063865e2e8202dc02b1911015e00b80570146299c02d80111205016e0188070809302242a680ff0822012402b854d05ae1f2c11281808093005c5248057009202242a6841101fe005c0518a6706420b5c091805b122a1fe428c87710fbe04c425887710a720b5c3e5854d002205540a68621046208941c5849f0f221ed408b81a902f2070412e826f01a60db41b387d880b700c43ad40578112005c4f940498112153420880ff025a1dc200bc0c3015e0fd402480890a9a028c16b8017012a016c29b808b062a028c102884700ae047c56b852f10e60b143b64057814605740b0819d028d005e0fc80c301120124057817b00ca028c07d8063062a1534051884701ea14dc16b83f5002e03c402b813b02b204dc3d4876103060eec086879f0f5e0aa43d2413b826e1dfa02bc84700ae1f343b9878b021a05f43e282a70f7d03c618a854d0146211c07a853705ae0fd4099814102762bbc078818d0eed04de0f68b49140503c60518847011e01e43e682670ea608c411287930f6e070413d8851041d01960fc80a301f603d4195853705ae0c541fa854d108e067c03288e7072a04dc1eb819d0c82058c2e2876d0f522b341dd82ab0fa501962a680f5065614dc16b83f5014601944d88315108e04dc078819d0896058c24083bb0ed9067e05188470f9a058c3c58137136105ee02480af02f624320cec315108e1d640c6c3bb1905051e0ae8161028e316c3c3417b833e25520a3c15d02c21e2a07dc2d707ea24440cf8957011e22ec249859d0ba205dc0bc8133026e03a44e08aef132503c61ca81370d49030e05780490112153420880c30a9a028c16b83f501e20254051805b9176016c0458956818702bc02480891482) (ReplayFast.packedGroup 6 0x209c1d18079028e00fc5e98b93012a02940ab81df0422016a052c1f70746149401f8b93014e046c052829d173e02d41828b73010a03da05ac4630222130a03fc07100e605a404380a900fe140405e8bad028d01fe02380a9010e116c0ff832f00fe079414980db01ae04d405e407f810e0e9c05480b702560c6400e81930a4a011c05a832f04120894114807f039a04b42d484d50ba202f406280db017e0452062c40508d6233a05fc135035102ee05a831902ce01840678393026a007406381a9032601942538861025a135446740b783fe0c6456a8013003902a609080ec810f048403d407790ba01c201dc26103ea063c0ed803a80eb0e346404073801205b2034c17101ea04a201ec14d010e058a007c10d01e2003c05b40098242002200ac0a300e1002607680a3002a01ec01e8071017a002403b8afb022e146c5f484350bda036c09a80a900d21294257878d00ea01cc11a81ad0f5a1f3c14f82a30f8d01a603b806881531dd40bf84ae80ef00245e98133014e046c01f80a1008e043c5d94069817e07dc097403d80f602540604015814602f403d80150012013c0388c730b4a2bf430e8c45022d0056051801500f6002404a80610262041c03b813f00d2033c1c68c450c6e29dc0fb803c80d301e40134015801201ec09380c48013028c038814702d2005400482dd0796121c05e80bb014100560b48009002a02a420380a116820cc403440a9968202f200ac0a901ca005404c40e5822e101c198802b027201ea054c331008e02a42d18a77022e0e5c1ff811915c6052404c82f70212030a054c58f03b202f2034cb530bfa182461a83630652072430385950c0614cc015804700ce02a453b85a306a60f2c6008bb30fb631dc60980e50fde0e2c0a28143038203ac04e844f00d217540c58b4a802b057c00a808c82730e5c2968c01175503965d987db16fa039460940bb865200ac07481d915ba16442c781390bfe168c30482e905ce1f6c61a863b0846074a004c1470176051c00480ed812e01ea004c173028e002405dc16901760b7405e40bb808e05ea004c14702d2013c03d8097065a00ac076831717d202ec01b811f085207bc0044169818204840b4417b8fce013a0bcc09d186d05ce0278117168e02f2026c783009905a604a807a819b10ec066413b970e03e2041ca7717de020a089c1c30b4a2f02034c03300d100760fc801c80fb0cb403e4109822604ea028c40b00a102ce25e8168810b06445bb402d863200b2025c32d0095020e2d18a7701060214084404d809a0432017c02f0165014e18b825309b2137c64f403b807606fc029400b83de092c00581a4801b00345684171801a295a0b6c00d14a5059e00687e882c70034487415f801a213a0aec00d13d10566006883082ab0034419414d801a23ba0a5c00d11cd051e006898e828300344334137801a20d2098c00d117104a60068a22824b00345254123801a264208bc00d1481043600689e2820f003445a40ff801a264a07ec00d11bd03c60068a4c81cf003445d40e1801a291206fc00d14b1036e00689bc81b300344f540d5801a26fa069c00d1381034600689a8819f003444a40c3801a26c2060c00d116d02f600689e4816f003450f40b1801a2602055c00d140502860068a2081330034480408d801a2872044c00d144d01de00688b280cb003445e4061801a227202bc00d141501260068a0e808b00344524037801a274a018c00d12f1006600688f880232554006c011001a0114035880c802304840068057012a00640328011009200c40228323006e0184514403180920194008832300ee00c40308a0480ef003404a80e68093003404a806500220c8c03b833f0c321664008804880ef015c18a81311501007e18a801e80cb02f404c800c80af004451a885d008900264d3809d0cda191c2eb85c703c216a4004807c80a30d746564049920a1e8c00040458022003404a8904801b004400688ae805b116c20e4027807e029c08d8b9f06062f44052887302ce03645b780da803b2d7c11480c0801b0074045800c803f129c293847d081612041888573077e106c013400d803a003401680a30366007c00885fb019e02ac19d86190b32124c02b402d803a00b400f8011008a28bc1928906808b004442e81531206242407e80a0805b00740168011008a28d4008885d02a62fa44844045805a004451a801110ba051c0bf80d107fa242a016c01d012200b404889fa805b2174478401d801a209c0168049008a01941028bd700ee02240208c5d003a03a402880a117320fcc14c84210c4211f424f83d5127d0146051880f12c60d5c0288964803b24c400e80a0811301dc1028bd712be2e6430c861b00be164c4998b7b000e03a409b40438b6e08a40214065805a07dc006802d0092011403b8bd700ca24cc0748041031e257c0508b990842186c0db8593191901965eb807700ca01dc044879d014102264b085db1291019649a893100ca24ba03bc09712850116024802d001a011c022820517ae01dc2fa80b1133101de1918089040a2f5c04b8975012e08140158077073a047c62e808d15ae004c297863f10e60b1411484bb16c6053203bc097008e0c8c03389a7067a185c03b866d13a90116024802d001a02dc0fb80470bea2f5c022804118ba030c5d189c28187011c2fa8998808b))) (q (q (ReplayFast.packedGroup 5 0x51c01a8087062e00340ba83e901b6047c3098aff069a17b40058000802707dc029813c801b021c00680710042004c04b80bc802700240b68013040a2f5c0a34013832a009c009824b023e08145eb8319001201e400e801b032600a4016812d16da10dc11a84ad0136042c14f87830f0a1de4158878080270cbc1028b7915ae004c5af8209045202045b4816e804f16942e28027041203ec08f80b9052605e406d40278bb200cc03c80090496009c08f820517ae0c640ca801d003606240c98029005a04b42108b6d046a08a40d287b305621ec2014c20517ae209c04b80950a5214841db83bb077a06e401484c304d6097c0808382805302cc19b4027849608145eb819516f2004c05b805316be08a43b3400d800201c4090807b001a00860018116801b081c0208c5d0632010a001c12100f6025c00180bd028e02545a080c0800702f4039803700aa036c0018029006e0034039803f065e01e40538027173e2ba409980f90b5217440d4802115ca10140a04021815a016a006c073089a00ec28d83a700f2003404a810702ce029c41381f7074a008406680b5008900de0018037012a04c201bc00300fe04941f7813f005201cc1978c73027616940718afd015e01fc092813f07de31cc2d485d102ee011c039832f00f203540b080d7054607dc3ab40298236000c03980950052033c02a81308053046c0018073065e011c01480d500fe0e4c09a8063024a031c06b85a507de2bf420f402982360036039805501b5000e01f820501e6025418c846700e60cbc033845b003a021400d8189031e064c01b800301a201141c98135018e018c03f81a90b4a015c02483ef094e21a2001c03f0632025410280f308b6021400e801b0312063c0c9803708ce01cc197800d0052033c05d807f072604d4063808306b2041c0d485d707de01940ba84a710c2038c096842101960b2412480b9034a08240018b748053036c014804708ce01cc1978079072604d404180d70bae0a4c05c8229044a032421081a505421dec03f8160801b00fc18c8095040a03cc22d8085003a006c0c4818f032600dc233807f00e60cbc006804d0096168c04180f9019d012e02786370b9a0fbc0bb82b1034d00de23380ad104e01cc197806700f205540ac813700c2269c01b807f008e00a4086804d02c201f4025866d0cfe16942d48293052a175c04f8643017201d41148213044a0364064812d01ee108426a851d09860d6406581a3049207440e781a50b1a0a8c2dd80ef0ea101561c9844d065e044c0b280070b922bca01dcc4508e618da010c18f00822f4c01d8021014a055c1088054816b07bc3af405b810e) (ReplayFast.packedGroup 4 0x8c2a0800a805b0e344214015802a00a2004c02100e2002400040298002041400dc01b0002038407a808c804f01a4000402381220002010c08b0001007607485db003a1e8c564859b000e16d4017401d8132058c05180dc802303f408e814a80030004008401b874e05ac001401381a603d406140038006005405080f502d9003609180b1014603d407f400380061674249808b00f5000e54580030116119c18d800d007205fc1c5811509c602f2006c4670017217401e400982a605b2001c04f0be602f2000c0010006013a000c08700422bec0398009001a0004214802280030004010808715f601cc006800b0062012401a851708d9002e006807303de0932000c021010e2bec0398001001301041008095012e31740a380c1017a002406d40018002004c0108397010e0c5c0288afb04a6002c0a340138bda0032005c24b001a07bc043846703ee10d43cd4009813a03a403180090b4a017c2e28185054205e2004c1350126018a001c003022e002430e80868013000c08b8087012a003404383170152051c19680090016039c030844d05fa033c08f8aff00260112005c1470152002400d815d01d231cc2d285a900be17142ec85d11752002a00dc01b015202f200dc00d089a051c19680e918e60bf42d285a900be17642e8800b827e)) (q (ReplayFast.packedGroup 3 0xe0008013004201ec00180a300ed000e00080910002000c04780c1004a0084082800b10ba00340368a8f177e00740748ac90b36108405580070b2616d4101805d0309000e0008015029e00140008003023a00540a7815b011e0bcc082800b05ae1dac00b4003800200540a78003022d0056577802300510046010807a800b000400280df01ea0222002c021000a01ea005c85d004d001603b80010016102c1ce88270206023c0608021094e0c5400f8bbd0a4e05440028c8503d6080c1a6842100de00440a6801d0031002e011801500020084005809100f6000404780c1005602f408b804f07de00b2005c00108ce) (q (ReplayFast.packedGroup 1 0x121c008806b02a6209c0018027000e003c249859714ee16bc566400780020044002808f0182041400580a101ea2efc07f80590035001605180770021) (ReplayFast.packedGroup 0 0x404880bd000a028c001816c800b001400440038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17511 : (runProg 6 (evenMask 217) (s17511,get4 s17511 0) p17511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h30 h34 h36 h38 h52 h56 h72 h85 h88 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s17511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6087 u52 52) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1133 88),Z7486,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2464,Z3635⟩,⟨⟨(R Z324 u8 8),Z6728,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1421 91),Z2803,Z3875⟩,⟨⟨Z612,(R (R Z7001 u99 99) u104 104),Z612,Z612⟩,(R u101 Z1890 101),(R u57 Z3110 57),Z4544⟩,⟨⟨(R u72 Z818 72),(R (R Z7257 u99 99) u104 104),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u108 Z2271 108),Z3319,Z5236⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6229,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,Z2541,Z3696⟩,⟨⟨(R u1 Z424 1),Z6790,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u30 Z1501 30),Z2887,(R (R Z4152 u14 14) u36 36)⟩,⟨⟨Z708,Z7028,Z708,Z708⟩,(R u37 Z1961 37),Z3192,Z4616⟩,⟨⟨Z901,(R (R Z7288 u52 52) u116 116),Z901,Z901⟩,(R u101 Z2316 101),Z3380,Z5443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6343,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2613,Z3752⟩,⟨⟨Z498,Z6871,Z498,Z498⟩,(R u27 Z1572 27),(R u121 Z2944 121),Z4324⟩,⟨⟨Z734,(R Z7074 u104 104),Z734,Z734⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3245,Z4704⟩,⟨⟨(R u27 Z941 27),(R Z7375 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2377,Z3439,Z5661⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1383 91),(R (R Z7838 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨⟨Z560,(R (R Z6913 u52 52) u116 116),Z560,Z560⟩,(R u101 (R u65 Z1703 65) 101),(R u57 (R u27 Z3003 27) 57),Z4448⟩,⟨⟨Z772,Z7164,Z772,Z772⟩,(R Z2168 u98 98),(R Z3288 u56 56),(R Z5101 u14 14)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7462 u104 104),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2431,Z3510,(R Z5849 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6098,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1148,(R Z7537 u99 99),Z1148,Z1148⟩,Z2471,Z3642⟩,⟨⟨(R u72 Z381 72),Z6745,(R u72 Z381 72),(R u72 Z381 72)⟩,(R u91 Z1426 91),Z2817,Z4080⟩,⟨⟨(R Z642 u14 14),(R Z7007 u99 99),(R Z642 u14 14),(R Z642 u14 14)⟩,(R u101 Z1895 101),(R u121 Z3137 121),(R Z4560 u36 36)⟩,⟨⟨Z830,(R Z7263 u99 99),Z830,Z830⟩,(R u108 Z2275 108),Z3337,(R Z5264 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6277 u52 52) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R (R Z7783 u52 52) u99 99) u116 116),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,(R u34 Z2560 34),Z3713⟩,⟨⟨(R u65 Z441 65),Z6803,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u30 Z1507 30),(R u57 Z2926 57),(R Z4180 u14 14)⟩,⟨⟨(R Z718 u94 94),(R (R Z7032 u52 52) u116 116),(R Z718 u94 94),(R Z718 u94 94)⟩,(R u37 Z1971 37),Z3201,Z4644⟩,⟨⟨Z918,(R Z7312 u104 104),Z918,Z918⟩,Z2335,Z3386,Z5463⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6388 u52 52) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R (R Z7808 u52 52) u104 104) u116 116),Z1307,Z1307⟩,(R Z2646 u99 99),Z3775⟩,⟨⟨Z508,Z6875,Z508,Z508⟩,(R u91 Z1590 91),(R u57 Z2948 57),Z4348⟩,⟨⟨Z742,Z7090,Z742,Z742⟩,(R u121 Z2093 121),Z3262,Z4724⟩,⟨⟨(R u91 Z980 91),(R (R Z7392 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2381,Z3449,(R (R Z5713 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6654,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1389 91),(R (R Z7845 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2758,Z3839⟩,⟨⟨Z576,(R (R Z6928 u52 52) u116 116),Z576,Z576⟩,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R u121 (R u91 Z3029 91) 121),(R Z4476 u36 36)⟩,⟨⟨Z776,(R (R Z7168 u52 52) u116 116),Z776,Z776⟩,(R u108 Z2197 108),Z3297,(R Z5125 u14 14)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z7466 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2435,Z3574,(R Z6000 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6153 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u85 Z1175 85) 88),(R (R Z7553 u52 52) u116 116),(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,(R Z2485 u104 104),Z3663⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z6761,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,Z1446,Z2837,(R Z4108 u56 56)⟩,⟨⟨(R Z668 u69 69),(R Z7014 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 Z1901 101),Z3158,(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7269 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z2284 37),Z3352,(R Z5399 u56 56)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6317 u104 104),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z7789 u99 99),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,Z2585,Z3721⟩,⟨⟨Z475,(R Z6855 u99 99),Z475,Z475⟩,(R u30 Z1515 30),(R u121 Z2933 121),Z4264⟩,⟨⟨(R Z723 u94 94),Z7048,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u101 Z1998 101),(R Z3209 u94 94),Z4664⟩,⟨⟨Z929,(R (R Z7362 u99 99) u104 104),Z929,Z929⟩,(R (R Z2353 u14 14) u38 38),Z3410,Z5510⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6571 u99 99) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u37 Z2712 37),Z3784⟩,⟨⟨(R u27 Z515 27),(R (R Z6880 u52 52) u116 116),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u91 Z1598 91),(R u121 Z2974 121),Z4380⟩,⟨⟨Z754,(R Z7144 u99 99),Z754,Z754⟩,(R u34 Z2134 34),Z3267,Z4926⟩,⟨⟨Z1003,Z7396,Z1003,Z1003⟩,Z2392,Z3472,(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R Z6689 u52 52) u116 116),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,(R u27 Z1395 27),(R (R Z2777 u38 38) u56 56),Z3858⟩,⟨⟨(R Z589 u44 44),(R (R Z6942 u52 52) u116 116),(R Z589 u44 44),(R Z589 u44 44)⟩,(R (R Z1788 u33 33) u36 36),(R Z3074 u52 52),Z4512⟩,⟨⟨Z796,(R (R Z7184 u52 52) u116 116),Z796,Z796⟩,(R u108 Z2254 108),Z3310,(R (R Z5174 u14 14) u56 56)⟩,⟨⟨Z1114,Z7478,Z1114,Z1114⟩,Z2443,Z3579,(R (R Z6016 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6170,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1184 88),(R (R Z7562 u52 52) u116 116),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u57 Z2499 57),Z3690⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z6776,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,(R u85 Z1487 85),Z2855,(R Z4128 u14 14)⟩,⟨⟨Z701,Z7024,Z701,Z701⟩,(R u101 Z1941 101),(R u30 Z3174 30),Z4596⟩,⟨⟨Z887,(R (R Z7283 u52 52) u116 116),Z887,Z887⟩,(R u101 Z2307 101),Z3373,(R Z5433 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6334 u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2592 u98 98),Z3743⟩,⟨⟨(R Z484 u14 14),(R Z6860 u104 104),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u27 Z1558 27),(R u121 Z2937 121),Z4304⟩,⟨⟨Z729,Z7052,Z729,Z729⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3220,Z4684⟩,⟨⟨Z933,(R Z7369 u99 99),Z933,Z933⟩,Z2368,Z3420,Z5587⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6594 u99 99),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),(R Z7817 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2734 101),Z3792⟩,⟨⟨(R u91 Z544 91),Z6898,(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1631 u24 24),(R u121 Z2979 121),Z4424⟩,⟨⟨Z764,(R (R Z7159 u52 52) u116 116),Z764,Z764⟩,(R u108 Z2147 108),Z3276,(R Z5072 u14 14)⟩,⟨⟨(R u88 Z1027 88),Z7409,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z2414,Z3489,(R Z5819 u56 56)⟩⟩,⟨⟨⟨Z300,(R (R Z6695 u52 52) u116 116),Z300,Z300⟩,(R u27 Z1401 27),Z2797,Z3862⟩,⟨⟨Z603,(R Z6951 u104 104),Z603,Z603⟩,(R u37 Z1885 37),(R u108 Z3097 108),Z4528⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z7207 u104 104),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,(R u108 Z2264 108),Z3314,Z5209⟩,⟨⟨(R u88 (R u85 Z1125 85) 88),Z7482,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,Z2450,Z3619,Z6081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6088 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1134 88),(R (R Z7531 u99 99) u104 104),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2465,Z3637⟩,⟨⟨Z326,Z6729,Z326,Z326⟩,(R u91 Z1422 91),Z2804,Z3881⟩,⟨⟨Z618,(R Z7004 u99 99),Z618,Z618⟩,(R u101 Z1891 101),(R u57 Z3116 57),Z4548⟩,⟨⟨Z819,(R Z7260 u99 99),Z819,Z819⟩,(R u108 Z2272 108),Z3321,(R Z5243 u56 56)⟩⟩,⟨⟨⟨Z35,Z6231,Z35,Z35⟩,⟨(R u88 Z1234 88),(R (R Z7773 u99 99) u104 104),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u34 Z2547 34),Z3707⟩,⟨⟨Z429,Z6791,Z429,Z429⟩,(R u30 Z1502 30),(R u88 Z2889 88),(R Z4164 u14 14)⟩,⟨⟨Z710,Z7029,Z710,Z710⟩,(R u37 Z1962 37),Z3195,Z4620⟩,⟨⟨Z907,Z7290,Z907,Z907⟩,(R u101 Z2317 101),Z3382,Z5452⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6385 u52 52) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7805 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2616 u52 52),Z3754⟩,⟨⟨Z504,Z6872,Z504,Z504⟩,(R u91 Z1580 91),(R u121 Z2945 121),Z4328⟩,⟨⟨Z735,(R (R Z7078 u52 52) u116 116),Z735,Z735⟩,(R u57 Z2067 57),Z3258,(R Z4712 u56 56)⟩,⟨⟨(R u27 Z945 27),(R (R Z7388 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2378,Z3441,(R (R Z5668 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z6617 u104 104),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1384 91),(R (R Z7839 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3824⟩,⟨⟨Z565,Z6914,Z565,Z565⟩,(R u101 (R u65 Z1704 65) 101),(R u57 (R u27 Z3012 27) 57),(R Z4456 u56 56)⟩,⟨⟨Z773,Z7165,Z773,Z773⟩,Z2170,Z3291,(R Z5116 u14 14)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z7463 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2432,Z3512,Z5962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6105,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1167,(R Z7541 u104 104),Z1167,Z1167⟩,(R u108 Z2473 108),Z3644⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6746,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R u91 Z1427 91),Z2819,(R Z4084 u36 36)⟩,⟨⟨(R Z643 u14 14),(R Z7008 u99 99),(R Z643 u14 14),(R Z643 u14 14)⟩,(R u101 Z1896 101),(R u121 Z3138 121),(R Z4564 u36 36)⟩,⟨⟨(R Z852 u21 21),(R Z7264 u99 99),(R Z852 u21 21),(R Z852 u21 21)⟩,Z2276,Z3339,Z5297⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6289,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z7786 u99 99),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R u34 Z2561 34),Z3715⟩,⟨⟨(R u65 Z450 65),Z6805,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u30 Z1509 30),(R u57 Z2929 57),Z4212⟩,⟨⟨(R Z720 u94 94),(R (R Z7033 u52 52) u116 116),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u37 Z1972 37),(R Z3206 u94 94),Z4648⟩,⟨⟨Z920,Z7315,Z920,Z920⟩,Z2341,Z3390,Z5493⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6389,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u30 Z1324 30),(R Z7809 u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2700,Z3776⟩,⟨⟨Z509,Z6877,Z509,Z509⟩,(R u91 Z1591 91),(R u57 Z2949 57),(R Z4356 u56 56)⟩,⟨⟨Z744,(R (R Z7091 u52 52) u116 116),Z744,Z744⟩,Z2112,Z3263,Z4728⟩,⟨⟨Z985,(R (R Z7393 u52 52) u116 116),Z985,Z985⟩,Z2382,Z3463,(R Z5734 u56 56)⟩⟩,⟨⟨⟨Z247,(R (R Z6657 u52 52) u116 116),Z247,Z247⟩,⟨(R u91 Z1392 91),(R (R Z7849 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2760,Z3840⟩,⟨⟨Z579,Z6929,Z579,Z579⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R u121 (R u91 Z3038 91) 121),Z4480⟩,⟨⟨Z777,(R (R Z7169 u52 52) u116 116),Z777,Z777⟩,(R u108 Z2203 108),Z3301,(R (R Z5138 u14 14) u36 36)⟩,⟨⟨Z1095,(R Z7467 u104 104),Z1095,Z1095⟩,Z2437,Z3575,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6154 u52 52) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u85 Z1176 85) 88),(R (R Z7557 u52 52) u116 116),(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,(R u57 Z2490 57),Z3666⟩,⟨⟨(R u72 Z390 72),Z6763,(R u72 Z390 72),(R u72 Z390 72)⟩,Z1447,Z2839,Z4112⟩,⟨⟨(R Z669 u69 69),(R Z7015 u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R Z1904 u69 69) 101),(R u30 Z3168 30),(R Z4580 u36 36)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z7270 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z2285 37),Z3353,Z5402⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6319 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z7790 u99 99),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,(R (R Z2588 u98 98) u116 116),Z3722⟩,⟨⟨(R Z480 u14 14),(R Z6857 u104 104),(R Z480 u14 14),(R Z480 u14 14)⟩,(R u30 Z1518 30),(R u121 Z2934 121),Z4272⟩,⟨⟨Z724,(R (R Z7049 u52 52) u116 116),Z724,Z724⟩,(R u101 Z1999 101),(R Z3210 u94 94),Z4668⟩,⟨⟨Z930,(R (R (R Z7366 u52 52) u99 99) u116 116),Z930,Z930⟩,(R (R Z2354 u14 14) u38 38),Z3413,Z5519⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6578 u99 99),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1358 u94 94),(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u37 Z2714 37),Z3786⟩,⟨⟨(R u27 Z518 27),Z6882,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1606,(R u121 Z2976 121),(R Z4384 u36 36)⟩,⟨⟨Z757,(R Z7147 u104 104),Z757,Z757⟩,(R u34 Z2135 34),Z3268,Z5041⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z7403 u104 104),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z2395,Z3475,Z5752⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z6690 u52 52) u116 116),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u27 Z1397 27),(R Z2778 u38 38),Z3859⟩,⟨⟨Z592,Z6944,Z592,Z592⟩,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R Z3076 u44 44) u52 52),(R Z4516 u36 36)⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z7187,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R u108 Z2257 108),Z3311,(R Z5177 u14 14)⟩,⟨⟨(R u30 Z1115 30),(R (R Z7479 u52 52) u116 116),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2444,Z3603,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1190 85),(R (R Z7563 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u121 Z2519 121),Z3691⟩,⟨⟨Z406,Z6778,Z406,Z406⟩,Z1489,Z2856,(R Z4140 u14 14)⟩,⟨⟨Z702,Z7025,Z702,Z702⟩,(R (R Z1957 u98 98) u104 104),(R u30 Z3178 30),Z4600⟩,⟨⟨Z894,Z7284,Z894,Z894⟩,(R u101 Z2310 101),Z3375,Z5437⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6335 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7794 u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2593 u98 98) u116 116),Z3746⟩,⟨⟨Z488,(R Z6861 u104 104),Z488,Z488⟩,(R u27 Z1559 27),(R u121 Z2939 121),Z4308⟩,⟨⟨Z731,(R Z7060 u104 104),Z731,Z731⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3234,Z4688⟩,⟨⟨Z934,(R Z7372 u104 104),Z934,Z934⟩,Z2371,Z3432,Z5596⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6600 u99 99),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),(R (R Z7833 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨⟨(R u91 Z550 91),Z6899,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u88 Z1640 88),(R u121 Z2980 121),Z4428⟩,⟨⟨Z765,Z7161,Z765,Z765⟩,Z2150,Z3277,(R Z5075 u14 14)⟩,⟨⟨Z1029,(R (R Z7453 u99 99) u104 104),Z1029,Z1029⟩,Z2418,Z3495,Z5829⟩⟩,⟨⟨⟨Z317,(R (R Z6700 u52 52) u116 116),Z317,Z317⟩,(R u27 Z1402 27),Z2800,Z3863⟩,⟨⟨(R u108 Z604 108),Z6953,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u37 Z1886 37),(R Z3100 u116 116),Z4532⟩,⟨⟨(R u72 Z805 72),Z7210,(R u72 Z805 72),(R u72 Z805 72)⟩,(R u108 Z2266 108),Z3315,Z5211⟩,⟨⟨(R u85 Z1127 85),(R (R Z7483 u52 52) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2451,Z3620,Z6082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6092,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1137 88),(R Z7533 u99 99),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u108 Z2467 108),Z3639⟩,⟨⟨(R Z352 u69 69),Z6732,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1423 91),Z2805,Z3886⟩,⟨⟨(R Z639 u14 14),(R (R (R Z7005 u52 52) u99 99) u116 116),(R Z639 u14 14),(R Z639 u14 14)⟩,(R u101 Z1892 101),(R u121 Z3132 121),Z4552⟩,⟨⟨(R u72 Z823 72),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u108 Z2273 108),Z3322,Z5245⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6258 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z7774 u99 99) u104 104),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R u34 Z2551 34),Z3708⟩,⟨⟨(R u65 Z434 65),(R Z6798 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 Z1504 30),(R u88 Z2894 88),(R Z4168 u14 14)⟩,⟨⟨Z712,Z7030,Z712,Z712⟩,(R u37 Z1969 37),Z3196,(R Z4636 u56 56)⟩,⟨⟨Z908,Z7291,Z908,Z908⟩,(R u101 Z2322 101),Z3384,Z5453⟩⟩,⟨⟨⟨Z88,(R (R Z6386 u52 52) u116 116),Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7806 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2641 u99 99) u116 116),Z3756⟩,⟨⟨Z506,Z6873,Z506,Z506⟩,(R u91 Z1585 91),Z2946,(R Z4329 u36 36)⟩,⟨⟨Z738,Z7080,Z738,Z738⟩,(R u57 Z2074 57),Z3259,(R Z4716 u56 56)⟩,⟨⟨(R u27 Z954 27),Z7389,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2379,Z3443,Z5692⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6619 u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1385 91),(R (R Z7843 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨⟨Z567,Z6916,Z567,Z567⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R u57 (R u27 Z3014 27) 57),Z4464⟩,⟨⟨Z774,Z7166,Z774,Z774⟩,(R Z2193 u44 44),Z3292,(R Z5121 u14 14)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2433,Z3539,Z5966⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z6106,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1168,(R (R (R Z7542 u52 52) u104 104) u116 116),Z1168,Z1168⟩,(R u108 Z2474 108),Z3645⟩,⟨⟨(R u72 Z384 72),Z6747,(R u72 Z384 72),(R u72 Z384 72)⟩,(R u91 Z1428 91),Z2824,Z4096⟩,⟨⟨Z647,(R (R (R Z7012 u52 52) u104 104) u116 116),Z647,Z647⟩,(R u101 Z1898 101),(R u121 Z3142 121),(R Z4568 u36 36)⟩,⟨⟨(R u65 Z859 65),(R Z7267 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z2278 37),Z3341,Z5301⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6291,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1242 88),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R Z2563 u52 52),Z3716⟩,⟨⟨Z459,(R Z6851 u99 99),Z459,Z459⟩,(R u30 Z1511 30),(R u121 Z2931 121),(R Z4216 u36 36)⟩,⟨⟨(R Z721 u94 94),Z7037,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u37 Z1973 37),(R Z3207 u94 94),(R Z4657 u56 56)⟩,⟨⟨Z924,(R (R Z7316 u52 52) u116 116),Z924,Z924⟩,(R Z2350 u38 38),Z3401,Z5497⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6391,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,(R Z7810 u104 104),Z1347,Z1347⟩,(R u37 Z2703 37),Z3780⟩,⟨⟨Z510,(R (R Z6878 u52 52) u116 116),Z510,Z510⟩,(R u91 Z1592 91),(R u57 Z2954 57),Z4360⟩,⟨⟨Z747,Z7094,Z747,Z747⟩,Z2117,Z3264,Z4732⟩,⟨⟨Z989,(R (R Z7394 u52 52) u116 116),Z989,Z989⟩,Z2388,Z3469,Z5737⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z6658 u52 52) u116 116),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1393 91),(R (R Z7850 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2774 u38 38) u56 56),Z3841⟩,⟨⟨Z582,(R Z6937 u99 99),Z582,Z582⟩,(R (R Z1786 u33 33) u36 36),(R u121 (R u91 Z3040 91) 121),Z4504⟩,⟨⟨Z784,Z7171,Z784,Z784⟩,(R Z2222 u99 99),Z3304,(R Z5147 u14 14)⟩,⟨⟨(R u30 Z1112 30),Z7474,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2438,Z3577,(R (R Z6013 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6155 u52 52) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z7558,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,(R u57 Z2493 57),Z3670⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z6771 u104 104),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R u30 Z1450 30),Z2841,Z4116⟩,⟨⟨(R Z670 u69 69),Z7022,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 Z1939 101),Z3172,(R Z4584 u36 36)⟩,⟨⟨Z883,Z7278,Z883,Z883⟩,(R u37 Z2291 37),Z3359,Z5431⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6320 u104 104),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,(R (R Z2590 u98 98) u116 116),Z3724⟩,⟨⟨(R Z481 u14 14),(R Z6858 u104 104),(R Z481 u14 14),(R Z481 u14 14)⟩,(R u30 (R Z1526 u14 14) 30),(R u121 Z2935 121),(R Z4276 u36 36)⟩,⟨⟨Z726,Z7050,Z726,Z726⟩,(R u101 Z2000 101),Z3211,Z4672⟩,⟨⟨Z931,(R Z7367 u99 99),Z931,Z931⟩,(R (R Z2355 u14 14) u38 38),Z3415,(R Z5568 u56 56)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R (R Z6585 u52 52) u99 99) u116 116),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u27 Z1377 27),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2729 101),Z3789⟩,⟨⟨(R u27 Z522 27),(R Z6893 u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u30 Z1618 30),(R u121 Z2977 121),Z4412⟩,⟨⟨Z759,(R (R (R Z7148 u52 52) u104 104) u116 116),Z759,Z759⟩,(R Z2140 u44 44),Z3271,(R Z5053 u56 56)⟩,⟨⟨(R Z1013 u52 52),Z7406,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z2404,Z3483,(R (R Z5784 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z6691 u52 52) u116 116),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u27 Z1398 27),Z2790,Z3860⟩,⟨⟨Z593,Z6945,Z593,Z593⟩,(R u37 Z1879 37),(R (R Z3077 u44 44) u52 52),Z4520⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z7198 u52 52) u116 116),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R u108 Z2260 108),Z3312,(R Z5181 u14 14)⟩,⟨⟨(R u88 (R u85 Z1122 85) 88),Z7480,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,Z2445,Z3613,Z6028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6217 u52 52) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1229 88),(R (R Z7770 u99 99) u104 104),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u121 Z2523 121),Z3692⟩,⟨⟨(R u1 Z411 1),(R Z6785 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1493 85),Z2857,(R Z4144 u14 14)⟩,⟨⟨Z704,Z7026,Z704,Z704⟩,(R u37 Z1959 37),Z3186,(R Z4608 u56 56)⟩,⟨⟨Z896,Z7285,Z896,Z896⟩,(R u101 Z2311 101),Z3376,Z5441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7795 u99 99),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2594,Z3749⟩,⟨⟨Z491,(R Z6862 u104 104),Z491,Z491⟩,(R u27 Z1560 27),(R u121 Z2940 121),Z4312⟩,⟨⟨Z732,(R (R Z7064 u52 52) u116 116),Z732,Z732⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3239,Z4692⟩,⟨⟨Z935,(R (R (R Z7373 u52 52) u104 104) u116 116),Z935,Z935⟩,Z2374,Z3433,Z5606⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z6613 u52 52) u104 104) u116 116),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),Z7836,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2738 101),Z3813⟩,⟨⟨(R u91 Z555 91),Z6900,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u88 Z1652 88),(R u121 Z2981 121),(R Z4432 u36 36)⟩,⟨⟨Z766,Z7162,Z766,Z766⟩,(R u108 Z2155 108),Z3280,(R Z5089 u14 14)⟩,⟨⟨(R Z1039 u116 116),(R (R (R Z7457 u52 52) u99 99) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2429,Z3508,(R Z5847 u56 56)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6723 u104 104),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1403 27),Z2801,Z3866⟩,⟨⟨(R u108 Z606 108),(R (R Z6955 u52 52) u116 116),(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3105,Z4536⟩,⟨⟨Z806,(R (R Z7211 u52 52) u116 116),Z806,Z806⟩,(R u108 Z2267 108),Z3316,(R Z5218 u56 56)⟩,⟨⟨(R u85 Z1128 85),(R (R Z7484 u52 52) u116 116),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2455,Z3632,(R (R Z6085 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6094,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,(R (R (R Z7535 u52 52) u99 99) u116 116),Z1140,Z1140⟩,(R u108 Z2468 108),Z3641⟩,⟨⟨(R u72 Z380 72),(R (R Z6744 u52 52) u116 116),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u91 Z1424 91),Z2806,Z3891⟩,⟨⟨(R Z640 u14 14),(R Z7006 u99 99),(R Z640 u14 14),(R Z640 u14 14)⟩,(R u101 Z1894 101),(R u121 Z3136 121),(R Z4556 u36 36)⟩,⟨⟨Z826,(R Z7262 u99 99),Z826,Z826⟩,(R u108 Z2274 108),Z3327,Z5261⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1236 88),(R (R Z7775 u99 99) u104 104),(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2559,Z3712⟩,⟨⟨(R u65 Z437 65),(R (R Z6802 u52 52) u116 116),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u30 Z1505 30),(R u88 Z2900 88),(R (R Z4176 u14 14) u56 56)⟩,⟨⟨Z715,(R (R Z7031 u52 52) u116 116),Z715,Z715⟩,(R u37 Z1970 37),Z3198,Z4640⟩,⟨⟨Z911,(R (R Z7303 u52 52) u116 116),Z911,Z911⟩,Z2329,Z3385,Z5462⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6387 u52 52) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2644 u99 99) u116 116),Z3763⟩,⟨⟨Z507,(R (R Z6874 u52 52) u116 116),Z507,Z507⟩,(R u91 Z1586 91),(R u57 Z2947 57),(R Z4332 u36 36)⟩,⟨⟨Z739,Z7081,Z739,Z739⟩,(R u57 Z2076 57),Z3260,(R Z4720 u56 56)⟩,⟨⟨(R u91 Z977 91),Z7390,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2380,Z3446,Z5696⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6628 u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1388 91),(R (R Z7844 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2753,Z3835⟩,⟨⟨Z570,(R Z6924 u104 104),Z570,Z570⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R u57 (R u27 Z3015 27) 57),Z4472⟩,⟨⟨Z775,(R (R Z7167 u52 52) u116 116),Z775,Z775⟩,(R Z2195 u44 44),Z3295,(R (R Z5123 u14 14) u56 56)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z7465 u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2434,Z3572,(R Z5994 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6152,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z7545 u104 104),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R u108 Z2480 108),Z3661⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z6760 u52 52) u116 116),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R u91 Z1429 91),(R Z2827 u56 56),Z4100⟩,⟨⟨(R Z666 u69 69),(R Z7013 u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 Z1899 101),(R u121 Z3144 121),(R Z4572 u36 36)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z2281 37),Z3351,(R Z5309 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6295,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z7788 u99 99),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,Z2574,Z3718⟩,⟨⟨Z463,(R (R (R Z6852 u52 52) u99 99) u116 116),Z463,Z463⟩,(R u30 Z1513 30),(R u121 Z2932 121),Z4256⟩,⟨⟨(R Z722 u94 94),Z7039,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u37 Z1974 37),(R Z3208 u94 94),(R Z4660 u56 56)⟩,⟨⟨Z927,Z7317,Z927,Z927⟩,(R (R Z2351 u14 14) u38 38),Z3403,Z5508⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6570 u99 99) u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1355 u94 94),(R Z7811 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u37 Z2706 37),Z3783⟩,⟨⟨Z511,(R (R Z6879 u52 52) u116 116),Z511,Z511⟩,(R u91 Z1597 91),(R u121 Z2973 121),Z4364⟩,⟨⟨Z752,(R (R (R Z7141 u52 52) u99 99) u116 116),Z752,Z752⟩,(R u34 Z2122 34),Z3265,(R Z4908 u14 14)⟩,⟨⟨Z992,Z7395,Z992,Z992⟩,Z2389,Z3470,Z5741⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6659 u52 52) u116 116),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1394,(R (R Z7851 u52 52) u116 116),Z1394,Z1394⟩,(R (R Z2776 u38 38) u56 56),Z3854⟩,⟨⟨(R Z588 u44 44),(R Z6938 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,(R (R Z1787 u33 33) u36 36),(R u121 (R u91 Z3041 91) 121),Z4508⟩,⟨⟨Z787,(R Z7179 u99 99),Z787,Z787⟩,(R u108 Z2252 108),Z3307,(R Z5172 u14 14)⟩,⟨⟨(R u30 Z1113 30),Z7477,(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2439,Z3578,(R (R Z6014 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6156 u52 52) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u85 Z1178 85) 88),(R (R Z7561 u52 52) u116 116),(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,(R u57 Z2497 57),Z3689⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z6775 u52 52) u116 116),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,(R u30 Z1457 30),Z2854,Z4120⟩,⟨⟨Z698,(R (R Z7023 u52 52) u116 116),Z698,Z698⟩,(R u101 Z1940 101),(R u30 Z3173 30),(R Z4588 u36 36)⟩,⟨⟨Z885,(R (R Z7279 u52 52) u116 116),Z885,Z885⟩,(R u101 Z2304 101),Z3372,Z5432⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z6333 u52 52) u116 116),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u88 Z1249 88),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u88 Z1249 88),(R u88 Z1249 88)⟩,(R (R Z2591 u98 98) u116 116),Z3742⟩,⟨⟨Z483,(R (R (R Z6859 u52 52) u104 104) u116 116),Z483,Z483⟩,(R u27 Z1554 27),(R u121 Z2936 121),Z4292⟩,⟨⟨Z728,Z7051,Z728,Z728⟩,(R (R Z2009 u99 99) u104 104),Z3219,Z4676⟩,⟨⟨Z932,(R Z7368 u99 99),Z932,Z932⟩,Z2365,Z3417,Z5571⟩⟩,⟨⟨⟨Z141,(R Z6590 u99 99),Z141,Z141⟩,⟨(R u91 Z1378 91),(R Z7815 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2732 101),Z3791⟩,⟨⟨(R u27 Z531 27),(R (R Z6897 u52 52) u116 116),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u30 Z1622 30),(R u121 Z2978 121),Z4416⟩,⟨⟨Z763,(R Z7150 u104 104),Z763,Z763⟩,(R u108 Z2144 108),Z3274,(R Z5058 u14 14)⟩,⟨⟨(R (R Z1014 u24 24) u52 52),(R (R Z7407 u52 52) u116 116),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z2406,Z3488,(R (R Z5785 u36 36) u56 56)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6693 u52 52) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u27 Z1399 27),Z2792,Z3861⟩,⟨⟨(R u108 Z595 108),(R Z6950 u99 99),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u37 Z1881 37),(R u108 Z3090 108),Z4524⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z7200,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,(R u108 Z2263 108),Z3313,(R (R Z5189 u14 14) u56 56)⟩,⟨⟨(R u88 (R u85 Z1124 85) 88),Z7481,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,Z2449,Z3616,(R Z6066 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6219 u52 52) u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z7771 u99 99) u104 104),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u121 Z2529 121),Z3694⟩,⟨⟨(R u1 Z417 1),(R (R Z6789 u52 52) u116 116),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1496 u94 94),Z2858,(R Z4148 u14 14)⟩,⟨⟨Z706,(R (R Z7027 u52 52) u116 116),Z706,Z706⟩,(R u37 Z1960 37),Z3187,Z4612⟩,⟨⟨Z898,(R (R Z7287 u52 52) u116 116),Z898,Z898⟩,(R u101 Z2313 101),Z3378,Z5442⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2606,Z3750⟩,⟨⟨Z497,(R (R Z6870 u52 52) u116 116),Z497,Z497⟩,(R u27 Z1570 27),(R u121 Z2941 121),Z4320⟩,⟨⟨Z733,Z7067,Z733,Z733⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3240,Z4700⟩,⟨⟨(R u27 Z938 27),(R Z7374 u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,Z2376,Z3437,Z5637⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z6614 u52 52) u104 104) u116 116),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),(R (R Z7837 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨(R u91 Z557 91),(R Z6909 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1655 u94 94),(R u121 Z2982 121),Z4444⟩,⟨⟨Z771,(R (R Z7163 u52 52) u116 116),Z771,Z771⟩,(R u108 Z2156 108),Z3283,(R Z5100 u14 14)⟩,⟨⟨(R u85 Z1079 85),(R Z7460 u99 99),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2430,Z3509,(R Z5848 u56 56)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6727 u52 52) u116 116),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1404 27),Z2802,Z3868⟩,⟨⟨(R u108 Z607 108),Z6957,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u101 Z1889 101),(R u57 Z3106 57),(R Z4540 u56 56)⟩,⟨⟨(R u72 Z817 72),Z7212,(R u72 Z817 72),(R u72 Z817 72)⟩,(R u108 Z2269 108),Z3317,Z5221⟩,⟨⟨(R u85 Z1131 85),(R (R Z7485 u52 52) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2462 108),Z3633,(R (R Z6086 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17511 ok17511)
