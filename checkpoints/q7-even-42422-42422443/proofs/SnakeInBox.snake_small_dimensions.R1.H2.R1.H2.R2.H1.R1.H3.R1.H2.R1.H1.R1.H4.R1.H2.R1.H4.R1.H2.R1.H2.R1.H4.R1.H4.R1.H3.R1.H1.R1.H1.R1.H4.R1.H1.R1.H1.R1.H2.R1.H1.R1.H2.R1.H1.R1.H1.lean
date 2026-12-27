import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39461 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3358995) (lf 130849266253850) (lf 90119)) (node (lf 1859747) (lf 1135030264486920288) (lf 1859747) (lf 1859747)) (node (lf 8523341855) (lf 135799081689100) (lf 8523341855) (lf 8523341855)) (node (lf 129757741858980) (lf 6493974564656153624584) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 112161730035853) (lf 3309885) (lf 96768029491236) (lf 112161730035853)) (node (lf 6789194545579406164104) (lf 14362935382) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173398220994) (lf 9529876494) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203907735759) (lf 76970511777804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7895918115861830975622) (lf 3539303) (lf 15838576710) (lf 7895918115861830975622)) (node (lf 1450033) (lf 8264925057125391384604) (lf 1450033) (lf 1450033)) (node (lf 15101239497) (lf 135800692539428) (lf 15101239497) (lf 15101239497)) (node (lf 2040055) (lf 78070694494222) (lf 2040055) (lf 2040055))) (node (node (lf 120956816359564) (lf 109964250251288) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564839) (lf 9297969747952281223198) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 130853897093200) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 8707583860102396117012) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9463472261) (lf 3277083) (lf 15972810778) (lf 9463472261)) (node (lf 99517413499043) (lf 94568469331996) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362543137) (lf 990866690986631176) (lf 4362543137) (lf 4362543137)) (node (lf 8255283307) (lf 96766150443016) (lf 8255283307) (lf 8255283307))) (node (node (lf 1812111379) (lf 3162443) (lf 1153011673150914596) (lf 1812111379)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9932529684) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 738667309400621068) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84122774184073) (lf 3506547) (lf 15972810832) (lf 84122774184073)) (node (lf 132504104607919) (lf 1080966175619760156) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376104027) (lf 990888681219186736) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 8117306060842591354894) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882882575) (lf 878307491057238046) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639513) (lf 1144024267790204968) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 15838666860) (lf 1843297) (lf 1843297)) (node (lf 14167680482238152835136) (lf 8781442893991406600212) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 8707655924293503942688) (lf 9597689991)) (node (lf 2751782947) (lf 125354929586206) (lf 2751782947) (lf 2751782947)) (node (lf 1153027620231053472) (lf 792710503654096908) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 68726792429613) (lf 8191345235418162102280) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182981059645553156114) (lf 3539285) (lf 1071953475719970864) (lf 10182981059645553156114)) (node (lf 15906218125) (lf 6346391615862070296604) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 122052099334170) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 1062926485121712140) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 3383707) (lf 8781713150650979549278) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 120952453644339) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615725) (lf 1062927584633339918) (lf 8389615725) (lf 8389615725))) (node (node (lf 999903581552427150) (lf 1116999922052169780) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16845889723) (lf 9372080991117006307372) (lf 16845889723) (lf 16845889723)) (node (lf 123710025212065) (lf 630578719320277000) (lf 123710025212065) (lf 123710025212065)) (node (lf 9482770506747171700960) (lf 9445723839029763080212) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 900812293645844612) (lf 3309873) (lf 120957017227296) (lf 900812293645844612)) (node (lf 22542605918217) (lf 16107552814) (lf 22542605918217) (lf 22542605918217)) (node (lf 745551) (lf 1071955127001006092) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 639588117598289932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 3318163) (lf 9445804919216218685488) (lf 1237015)) (node (lf 11142328850567594819598) (lf 8412471988117571960860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 12013797408) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 129751768203276) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830101) (lf 1638595) (lf 2214830101) (lf 2214830101)) (node (lf 1098977826827436180) (lf 9298185919634883772444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103322218701) (lf 120952453726259) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606910172) (lf 130851414065166) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 106113677893785) (lf 117661167542358) (lf 106113677893785) (lf 106113677893785)) (node (lf 8388976669) (lf 1135039060378615872) (lf 8388976669) (lf 8388976669)) (node (lf 15772459235) (lf 666607517010395144) (lf 15772459235) (lf 15772459235)) (node (lf 3227913) (lf 990882084149297178) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1161947396767301638) (lf 3195157) (lf 655386) (lf 1161947396767301638)) (node (lf 55528357404707) (lf 1117019164512288870) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 806222407751811080) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8707583853505326350344) (lf 1892455) (lf 1892455))) (node (node (lf 9961593097067773902854) (lf 3473729) (lf 90165322760228) (lf 9961593097067773902854)) (node (lf 828759099802173576) (lf 1966280) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129757137707148) (lf 1062927584633184270) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203773452463) (lf 1062926485121351692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619768329) (lf 3260781) (lf 1153051255569743942) (lf 18143619768329)) (node (lf 35737416605737) (lf 9297942725255005323292) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711852185) (lf 12013830180) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 1152999578522566670) (lf 2039929) (lf 2039929))) (node (node (lf 18144022454287) (lf 1144021517937393688) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 9298167906335885885470) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 140749501890640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105473) (lf 8117306064141126238228) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 6493992592248802672672) (lf 11074117765)) (node (lf 125905692598437) (lf 13423050780) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953509409) (lf 1062947927477813256) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726115) (lf 990866690986786824) (lf 15906726115) (lf 15906726115))) (node (node (lf 82814444134824463330082835) (lf 3293515) (lf 8781641061171104284708) (lf 82814444134824463330082835)) (node (lf 3288702989) (lf 138555109113976) (lf 3288702989) (lf 3288702989)) (node (lf 184724396580942) (lf 1062930883906732052) (lf 184724396580942) (lf 184724396580942)) (node (lf 974965) (lf 8707601870102859120652) (lf 974965) (lf 974965))) (node (node (lf 10268893321) (lf 3408249) (lf 1153052355081388112) (lf 10268893321)) (node (lf 132504104607913) (lf 7822284264148849655836) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255168603) (lf 11811577904) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 8781388847497343172622) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357582479) (lf 1135014319756378152) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622837) (lf 1135039058768003112) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 15972884590) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969537) (lf 1062930883168223252) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 999887084515278880) (lf 11208351879)) (node (lf 6912598055) (lf 123156577386536) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 76973800472588) (lf 1859779) (lf 1859779)) (node (lf 13429788191944845590572) (lf 9445723832432693313544) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283283) (lf 3473751) (lf 1062946276331094064) (lf 117110136283283)) (node (lf 130303739076749) (lf 7084261378811794538524) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852499029) (lf 130853897093146) (lf 7852499029) (lf 7852499029)) (node (lf 1728691) (lf 999876089399083020) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 3211649) (lf 140753461313646) (lf 1286173)) (node (lf 1482805) (lf 1080980469271134236) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 1466438) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067549) (lf 999877188910710798) (lf 8658067549) (lf 8658067549))) (node (node (lf 53330676293663) (lf 1144021520219095098) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389140539) (lf 1026930678283665460) (lf 8389140539) (lf 8389140539)) (node (lf 17248821469) (lf 8781280757807751200776) (lf 17248821469) (lf 17248821469)) (node (lf 9482770504547611443392) (lf 129752305074196) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 106507) (lf 3424565) (lf 122056528871456) (lf 106507)) (node (lf 31338833158153) (lf 13423247412) (lf 31338833158153) (lf 31338833158153)) (node (lf 745483) (lf 98415820357646) (lf 745483) (lf 745483)) (node (lf 1957999) (lf 8707502790911056789516) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 3490145) (lf 129749620490310) (lf 2080563219)) (node (lf 16040468655) (lf 900814493943431196) (lf 16040468655) (lf 16040468655)) (node (lf 14967038163) (lf 1071944679626792992) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 6051198666989325418510) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241394717) (lf 15033983072) (lf 6241394717) (lf 6241394717)) (node (lf 417831) (lf 1144046257217454108) (lf 417831) (lf 417831)) (node (lf 139103053717661) (lf 122052099571763) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726687) (lf 792714901499101204) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008894837821505688) (lf 16107765955) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658900736126495326236) (lf 1144037464077221984) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1876069) (lf 8707529810309797806088) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 1071946878649925658) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 14764703770) (lf 1597573)) (node (lf 55528894341157) (lf 139654084452478) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 738665109102297096) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 8117306057544056471560) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 96217938911367) (lf 3227973) (lf 1062939679261245476) (lf 96217938911367)) (node (lf 15772016813) (lf 16107864148) (lf 15772016813) (lf 15772016813)) (node (lf 7449747535) (lf 98416223010836) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 6493974566855176880140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 31338296188937) (lf 3211631) (lf 1062970465587003472) (lf 31338296188937)) (node (lf 1369129474381430828) (lf 7822230220953321111580) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711753881) (lf 1071955128611618852) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756623416) (lf 720654011073822734) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 52229017165847) (lf 109964250284060) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639465) (lf 1080962877890134056) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612319) (lf 16577691740) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808609) (lf 8781388850795878055956) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3244321) (lf 8191093047033168429088) (lf 1006706695)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744801) (lf 1112519958971924488) (lf 141300197744801) (lf 141300197744801)) (node (lf 16846282987) (lf 1071931485487415304) (lf 16846282987) (lf 16846282987))) (node (node (lf 945853788350218387) (lf 3244369) (lf 129753378816036) (lf 945853788350218387)) (node (lf 7315234853) (lf 7084252369413516525592) (lf 7315234853) (lf 7315234853)) (node (lf 22549364817) (lf 90163376324634) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 8117360102938608271372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268876937) (lf 3506553) (lf 9445732885811436437596) (lf 10268876937)) (node (lf 1080969475564880044) (lf 9150449837458353291292) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967087323) (lf 1062947930162167856) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 8191147080333092323342) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365609119) (lf 963877534184423468) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416524441) (lf 7084360466799689891884) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 17180917879) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224751809) (lf 999880487445594132) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 145137145552902) (lf 3506473) (lf 1153009474127577120) (lf 145137145552902)) (node (lf 15503532199) (lf 105564659515436) (lf 15503532199) (lf 15503532199)) (node (lf 21744091220) (lf 135799081926668) (lf 21744091220) (lf 21744091220)) (node (lf 132507057823949) (lf 9445732839631948070920) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136316053) (lf 3195229) (lf 8707854091473201627184) (lf 117110136316053)) (node (lf 61026184060967) (lf 8412426952121298173980) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832804051) (lf 1112485875721568288) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 1152998479011381260) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521691) (lf 13087522846) (lf 51129505521691) (lf 51129505521691)) (node (lf 101716973625493) (lf 9298122869240100470812) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788973043740) (lf 129754385449030) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 1152999578523009038) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625612834976808796184) (lf 1008913531800387648) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8389091357) (lf 1026930679088971840) (lf 8389091357) (lf 8389091357)) (node (lf 1153045214564941984) (lf 639585918575034376) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 9445804903823055896596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 147336437276682) (lf 3473719) (lf 129753110380576) (lf 147336437276682)) (node (lf 10920724719606218145800) (lf 105565599039546) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794253) (lf 78070023610382) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 6493920523659648335884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 3391845) (lf 14764703814) (lf 10671562903)) (node (lf 11745419407) (lf 8412490002516081475612) (lf 11745419407) (lf 11745419407)) (node (lf 16711868629) (lf 806241101328810020) (lf 16711868629) (lf 16711868629)) (node (lf 16443547829) (lf 8117234003248553295886) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241361933) (lf 1966275) (lf 6241361933) (lf 6241361933)) (node (lf 1515699) (lf 900812295054360606) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 1466448) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457101795695841518534718) (lf 9932324884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1008911880453062808) (lf 1008922877850550356) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 1144052857240010876) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918501) (lf 792708304429334536) (lf 64328745918501) (lf 64328745918501)) (node (lf 3293453) (lf 999895880608120858) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 14898937882) (lf 1335443)) (node (lf 10773348927599370633253) (lf 123155503644696) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4362592305) (lf 74772159815688) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365720846502) (lf 8781388844198808289288) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 113261375774854) (lf 3162439) (lf 999889283538616356) (lf 113261375774854)) (node (lf 128654538801314) (lf 16107962464) (lf 128654538801314) (lf 128654538801314)) (node (lf 5302181903) (lf 98416223453204) (lf 5302181903) (lf 5302181903)) (node (lf 132507192107185) (lf 8191075021639542636556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 1062971565098647632) (lf 10330428896601853558792)) (node (lf 106114751783085) (lf 900822190524940316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117010369560772760) (lf 96762392371248) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153058410315284664) (lf 8781370833098833657870) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 17044242358287) (lf 1008913529384468508) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543129) (lf 1008916278968844328) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 14899634270) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590849) (lf 8117360107336654782484) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543626759) (lf 3391779) (lf 792721500045443104) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 94568603549726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 98415686139916) (lf 141300197630113) (lf 141300197630113)) (node (lf 1941613) (lf 9127460872) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3375445) (lf 96762392526896) (lf 46732801155093)) (node (lf 11879686285) (lf 1144024266716463128) (lf 11879686285) (lf 11879686285)) (node (lf 6107619411) (lf 5369126938) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 76971183226892) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 3375485) (lf 8781713149551467921500) (lf 12416458905)) (node (lf 434227) (lf 963880281889751068) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 5369282611) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 78070694854670) (lf 17114816699) (lf 17114816699))) (node (node (lf 999887088878010510) (lf 878304193998700596) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1531963) (lf 1008916279237279788) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1153057310265835630) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141303956250849) (lf 1153002877057892372) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 110512261111943) (lf 3522863) (lf 1062937480238071840) (lf 110512261111943)) (node (lf 15503581351) (lf 16107536428) (lf 15503581351) (lf 15503581351)) (node (lf 1468229558850871302) (lf 9396215820) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104127590573) (lf 8781713103371979554824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3342685) (lf 8781650074967428808752) (lf 7822230220957885309074)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832803989) (lf 98417028759584) (lf 14832803989) (lf 14832803989)) (node (lf 8389566549) (lf 9445723834631716569100) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378253) (lf 13087703092) (lf 1946378253) (lf 1946378253)) (node (lf 828761849185206420) (lf 9150593952646429409308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103053766869) (lf 130849870561350) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 8707863079980758712334) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10625756967207516209176) (lf 1116999922857476160) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362444829) (lf 1080981571198697536) (lf 4362444829) (lf 4362444829)) (node (lf 6778806307) (lf 8707502788712033533960) (lf 6778806307) (lf 6778806307)) (node (lf 3383707) (lf 10737680410) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552966797) (lf 3440955) (lf 792723699068698660) (lf 112711552966797)) (node (lf 101716705222821) (lf 16107700288) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 78073312182286) (lf 1925327) (lf 1925327)) (node (lf 13503584176538181550126) (lf 81373255860236) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642899) (lf 3408231) (lf 14898937926) (lf 14429642899)) (node (lf 16040452239) (lf 9371720694350722990108) (lf 16040452239) (lf 16040452239)) (node (lf 15101255833) (lf 90167940005924) (lf 15101255833) (lf 15101255833)) (node (lf 991351) (lf 8781316789903305113614) (lf 991351) (lf 991351))) (node (node (lf 121506572181645) (lf 878287699444989976) (lf 121506572181645) (lf 121506572181645)) (node (lf 2023609) (lf 7084324430306089467934) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 129754385449040) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204578824415) (lf 720657308937617428) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10699552943005363372067) (lf 1135024766928781398) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228341791) (lf 1144046261780856928) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 999873890375385096) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244303) (lf 5369282586) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3490067) (lf 140746078863386) (lf 155655)) (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 1466487) (lf 12953575611) (lf 12953575611)) (node (lf 134155788370084) (lf 720650711867850760) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 918828892453707908) (lf 3326269) (lf 8707655926492527198244) (lf 918828892453707908)) (node (lf 828759099802173604) (lf 15034024032) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906611405) (lf 12013649934) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 76971182866444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 3178861) (lf 15972810822) (lf 1253401)) (node (lf 26941189365801) (lf 8412499009715336232988) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950549) (lf 990882084149420068) (lf 16711950549) (lf 16711950549)) (node (lf 2089207) (lf 990869989521309710) (lf 2089207) (lf 2089207))) (node (node (lf 990879889489035404) (lf 1008913529116033048) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564823) (lf 8265006123018195828766) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 130849870561360) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 6493992585651732906004) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3293467) (lf 17180917786) (lf 10000343173)) (node (lf 125906229436579) (lf 95667980976156) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362477601) (lf 9127223304) (lf 4362477601) (lf 4362477601)) (node (lf 7449960547) (lf 8707655911099364409352) (lf 7449960547) (lf 7449960547))) (node (node (lf 5570207763) (lf 3195211) (lf 8191345250811324891172) (lf 5570207763)) (node (lf 3288703013) (lf 16644964472) (lf 3288703013) (lf 3288703013)) (node (lf 14966972559) (lf 12013699092) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011731837104) (lf 738667310071709708) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268893333) (lf 3539315) (lf 17180917840) (lf 10268893333)) (node (lf 106114751766697) (lf 9150422815860589019164) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 990888683031461936) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 8191093037137563779086) (lf 8389615675) (lf 8389615675))) (node (node (lf 52231030431759) (lf 1008913529518686238) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526453) (lf 1080987067146305576) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 16577822828) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002353) (lf 81369229738004) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 8781442900588476366880) (lf 10134560903)) (node (lf 3154452519) (lf 16107421726) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 1112485874379390988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639378441399517284) (lf 120955406614536) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10182981059645553180693) (lf 3359063) (lf 990888681219424304) (lf 10182981059645553180693)) (node (lf 97318390243469) (lf 6420178592157042720796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 417818) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1071933684510670860) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 3408255) (lf 9445804944504986124382) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 1144024266984898588) (lf 1532083) (lf 1532083)) (node (lf 51133398294557) (lf 122052099489843) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615709) (lf 1071934784022298638) (lf 8389615709) (lf 8389615709))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 1318945) (lf 1318945)) (node (lf 137451705688242) (lf 1026930677881012270) (lf 137451705688242) (lf 137451705688242)) (node (lf 17248821471) (lf 630578719991365640) (lf 17248821471) (lf 17248821471)) (node (lf 9482770506747171700928) (lf 122055723565076) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 7379454317793297612932) (lf 3326257) (lf 8707854082677108604960) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 138550143057966) (lf 26940786663433) (lf 26940786663433)) (node (lf 876623) (lf 1071933685114978316) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 639588118269378572) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910035) (lf 3342687) (lf 120952453726278) (lf 1677910035)) (node (lf 11879702695) (lf 9297915703657241051164) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 10738393120) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114405) (lf 130851279847436) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521685) (lf 14228676692) (lf 51129505521685) (lf 51129505521685)) (node (lf 516153) (lf 9371972895929856196636) (lf 516153) (lf 516153)) (node (lf 123709890863261) (lf 120958292295760) (lf 123709890863261) (lf 123709890863261)) (node (lf 1139548161054703836) (lf 140747018862606) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123708011454621) (lf 123158725681248) (lf 123708011454621) (lf 123708011454621)) (node (lf 11658630516849915559964) (lf 1144046259633373248) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15369789603) (lf 8117233999950018412552) (lf 15369789603) (lf 15369789603)) (node (lf 3260681) (lf 999889283538255898) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 129749620490266) (lf 1106053)) (node (lf 29140078370853) (lf 1135033563021803622) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 74770213453832) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 6493992579054663139336) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9961593105863866925062) (lf 3547567) (lf 990882084149575716) (lf 9961593105863866925062)) (node (lf 828759099802157192) (lf 16644636792) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695823) (lf 1062947927880466446) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 1071933684510310412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143619751945) (lf 3309933) (lf 1153052355081388102) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 9371729701549977747484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950537) (lf 11006828580) (lf 16711950537) (lf 16711950537)) (node (lf 1693423836756623476) (lf 6051252710184853962766) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 34636831121435) (lf 878300893853155356) (lf 34636831121435) (lf 34636831121435)) (node (lf 2023575) (lf 9371954882630858309662) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 140746079264848) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841401) (lf 8191093040436098662420) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 738678304516898848) (lf 11074183301)) (node (lf 125906229469349) (lf 116558702215196) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 1071931485487259656) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 999873890375745544) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3342667) (lf 122056797306916) (lf 10134659219)) (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (node (lf 184724396580942) (lf 1071955127537877012) (lf 184724396580942) (lf 184724396580942)) (node (lf 958515) (lf 8781388846397831544844) (lf 958515) (lf 958515))) (node (node (lf 88520954912905) (lf 3424633) (lf 122060555403356) (lf 88520954912905)) (node (lf 864788446912544936) (lf 7896071240443822080028) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 12013928496) (lf 6376087579) (lf 6376087579)) (node (lf 8255266875) (lf 792711604440793102) (lf 8255266875) (lf 8255266875))) (node (node (lf 122606352326807) (lf 878307491996762156) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526441) (lf 1144046258022760488) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 16577839214) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358904033) (lf 1071938082557181972) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1122313) (lf 3375401) (lf 10737991712) (lf 1122313)) (node (lf 11342766243) (lf 16107503656) (lf 11342766243) (lf 11342766243)) (node (lf 21744091220) (lf 135799081844748) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399468076) (lf 122054918258696) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 99516339658901) (lf 3490135) (lf 1071953475720052784) (lf 99516339658901)) (node (lf 1062946280693858444) (lf 900806797361922076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241820693) (lf 140746078707738) (lf 6241820693) (lf 6241820693)) (node (lf 9224480056518695862450) (lf 9395896332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 3309953) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639445) (lf 9150539909450900865052) (lf 3825639445) (lf 3825639445)) (node (lf 68725718556701) (lf 974918) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389501021) (lf 9530114062) (lf 8389501021) (lf 8389501021))) (node (node (lf 53328528777241) (lf 109964250579008) (lf 53328528777241) (lf 53328528777241)) (node (lf 3959857197) (lf 1144024268595511348) (lf 3959857197) (lf 3959857197)) (node (lf 15101304993) (lf 639585915622244360) (lf 15101304993) (lf 15101304993)) (node (lf 9482761497348356702400) (lf 130851816718356) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 122891) (lf 3359031) (lf 8707863089876363362336) (lf 122891)) (node (lf 31339370061833) (lf 16107601972) (lf 31339370061833) (lf 31339370061833)) (node (lf 1486246157188972554) (lf 135799215702030) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 69826438324327) (lf 8781289767206029213708) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5838659603) (lf 3514795) (lf 130849266335814) (lf 5838659603)) (node (lf 97318524477583) (lf 7822194192156302082076) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967038103) (lf 1071955128343183392) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 6493920524759159963662) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946329101) (lf 15302418532) (lf 1946329101) (lf 1946329101)) (node (lf 417815) (lf 9298275991627431346204) (lf 417815) (lf 417815)) (node (lf 9298167940976811344076) (lf 122057803939920) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 69827243663455) (lf 81368558288916) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8265006124671624773784) (lf 136352865214584) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11658900732827557789724) (lf 131956697792612) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7315693667) (lf 8781316786604770230280) (lf 7315693667) (lf 7315693667)) (node (lf 3195149) (lf 96761721258010) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1062970465587003418) (lf 1204359)) (node (lf 10773132750418941878306) (lf 1144050657881211000) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325167) (lf 806234502379896840) (lf 17114325167) (lf 17114325167)) (node (lf 135255904018658) (lf 8191093033839028895752) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 113810124955783) (lf 3260741) (lf 1071946878650204196) (lf 113810124955783)) (node (lf 12550774947) (lf 16107880534) (lf 12550774947) (lf 12550774947)) (node (lf 5436465167) (lf 806234503185203220) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762097385646) (lf 720652910891106316) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 1071977664975962192) (lf 84626873552489231146975240)) (node (lf 1369129474381430824) (lf 8264952078723155656732) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227720) (lf 1112519960850972708) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018101) (lf 8117288046444081840142) (lf 17249018101) (lf 17249018101))) (node (node (lf 34636831121423) (lf 954870333855924252) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825639449) (lf 1080966176425066536) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 1062970465587003443) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 9445471637450629873684) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543577607) (lf 3277089) (lf 90170691190816) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 138548935098396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 1153057303420731400) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958123) (lf 1152996279988043784) (lf 1958123) (lf 1958123))) (node (node (lf 1220629) (lf 3260753) (lf 130852890460196) (lf 1220629)) (node (lf 59926403915789) (lf 1080949682676662296) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 98417296834586) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 8191147079233580695564) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 3539321) (lf 129757136912476) (lf 12416393365)) (node (lf 1080969475564880040) (lf 9298023790048298139676) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832853203) (lf 1112518862144634928) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 96766553096206) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 878307492130979886) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622825) (lf 900818893063749676) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 17181892736) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224686305) (lf 9932767252) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 145138219294726) (lf 3522857) (lf 990879885126402080) (lf 145138219294726)) (node (lf 11745419427) (lf 13423181868) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883271) (lf 999897532962947084) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507057823917) (lf 129751499767816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136348821) (lf 3244381) (lf 8781641067768174051376) (lf 117110136348821)) (node (lf 34637904994319) (lf 9150296715071022415900) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916693) (lf 87965628260384) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 120955675049996) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944730714125) (lf 13087604776) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702591025317) (lf 9371909845535072895004) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441811996) (lf 129750358917190) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 120955809267726) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10625756950164884652056) (lf 1026927930309902400) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362510381) (lf 131954818678848) (lf 4362510381) (lf 4362510381)) (node (lf 1859683) (lf 639585919246123016) (lf 1859683) (lf 1859683)) (node (lf 3252619) (lf 87965628104730) (lf 3252619) (lf 3252619)))) (node (node (node (lf 147337511018506) (lf 3506487) (lf 130852622024736) (lf 147337511018506)) (node (lf 97318121824421) (lf 138550948364346) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 78073312100366) (lf 1925325) (lf 1925325)) (node (lf 13503584176538450182222) (lf 666609715362562060) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893319) (lf 3457381) (lf 1062970465587003462) (lf 10268893319)) (node (lf 16040452263) (lf 1080958479038251036) (lf 16040452263) (lf 16040452263)) (node (lf 14430150809) (lf 1112485875990003748) (lf 14430150809) (lf 14430150809)) (node (lf 16443416757) (lf 8191020979543525720078) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223348365) (lf 16644595832) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564857) (lf 8412471989217083588638) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 974928) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358985951) (lf 1062930883167862804) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 9298185950421209350228) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 74771488522248) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 11811553306) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597587) (lf 3162395) (lf 1062971565098647578) (lf 1597587)) (node (lf 95119098552483) (lf 16107372568) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356162593) (lf 98415418146824) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 792708306576998408) (lf 1925227) (lf 1925227))) (node (node (lf 113261375897743) (lf 3211591) (lf 11006509092) (lf 113261375897743)) (node (lf 128655344124076) (lf 138553498501216) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449862223) (lf 81371847065620) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 87970325725196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330428900450345598984) (lf 3359091) (lf 1071978764487606352) (lf 10330428900450345598984)) (node (lf 132503030849709) (lf 7822257242551085383708) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867253129368) (lf 98418102501424) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 6493992582353198022670) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 1026927927893983260) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120705081) (lf 1026930677478359080) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 16577708126) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889394241) (lf 8191147083631627206676) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3457315) (lf 792721500716531744) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194036617376) (lf 806232303625043980) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 68726792478821) (lf 1062924286098538504) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46732801187861) (lf 3391829) (lf 990888681219342384) (lf 46732801187861)) (node (lf 15906250925) (lf 8486511163792654336024) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 12013142042) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 990868890010042380) (lf 2007219) (lf 2007219))) (node (node (lf 12416393353) (lf 3416479) (lf 129757271130206) (lf 12416393353)) (node (lf 483379) (lf 1008916278163537948) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 12013142086) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 990869989521670158) (lf 16846119099) (lf 16846119099))) (node (node (lf 999903581619609750) (lf 878307492533633076) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341787) (lf 1026930677746794540) (lf 4228341787) (lf 4228341787)) (node (lf 12987084341976450596896) (lf 5239505895649074839560) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141303956250817) (lf 8191345242015231868948) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 110512261243017) (lf 3178801) (lf 1071944679627030560) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229559387742214) (lf 16577036300) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 130307497500845) (lf 9445795890026731372552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 3162463) (lf 129754184122416) (lf 7822230218758660702340)) (node (lf 61027123585039) (lf 6862945485923151052828) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443416725) (lf 87968916832288) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 122055186694156) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 13087752250) (lf 51129237069837) (lf 51129237069837)) (node (lf 1098979476296319140) (lf 9298167905236374257692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733455517) (lf 135805658841158) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 8781650056275731136526) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357631641) (lf 1135014321366990912) (lf 88521357631641) (lf 88521357631641)) (node (lf 8389140525) (lf 1080987068756918336) (lf 8389140525) (lf 8389140525)) (node (lf 7181492323) (lf 8781289765007005958152) (lf 7181492323) (lf 7181492323)) (node (lf 3424519) (lf 792723697592205338) (lf 3424519) (lf 3424519)))) (node (node (node (lf 94568470126724) (lf 3178813) (lf 792723699739787300) (lf 94568470126724)) (node (lf 97318121808009) (lf 136352327729216) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794243) (lf 135799216144398) (lf 1794243) (lf 1794243)) (node (lf 140203907735787) (lf 8781316788803793485836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 3424615) (lf 1062971565098647622) (lf 10671546503)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868617) (lf 90165322604580) (lf 16711868617) (lf 16711868617)) (node (lf 1040503) (lf 738668406630465550) (lf 1040503) (lf 1040503))) (node (node (lf 87971467526284) (lf 878296495538143256) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564851) (lf 1080958479172468766) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 129750358917200) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204578693311) (lf 720657309608706068) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11208532131) (lf 1026943873429831776) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 1135043461646352504) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 9127018504) (lf 134706081079461) (lf 134706081079461)) (node (lf 3260687) (lf 122052099489818) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286727) (lf 3522835) (lf 120952453726234) (lf 286727)) (node (lf 29139809902627) (lf 1117018065000661092) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 806221308240166920) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 720650712538939400) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1171471) (lf 3350935) (lf 8781442902787499622436) (lf 1171471)) (node (lf 792726454291169416) (lf 15302459492) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738445) (lf 9530433550) (lf 14832738445) (lf 14832738445)) (node (lf 132507191861423) (lf 990868890009681932) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 18143619768341) (lf 3195245) (lf 17180917830) (lf 18143619768341)) (node (lf 35737416622125) (lf 1080959578549895196) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852233) (lf 990890335318802468) (lf 16711852233) (lf 16711852233)) (node (lf 2023655) (lf 9529671694) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 1116999920173121560) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 1144024267119116318) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 135805658841168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881518900173848766) (lf 738671707447132180) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3326235) (lf 1071986461069115418) (lf 11074084997)) (node (lf 99517413531813) (lf 102265050841116) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575985) (lf 12013600776) (lf 8657575985) (lf 8657575985)) (node (lf 8255299691) (lf 8781442887394336833544) (lf 8255299691) (lf 8255299691))) (node (node (lf 1812127763) (lf 3244363) (lf 120957285662756) (lf 1812127763)) (node (lf 26941055082509) (lf 16913399932) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 9933086740) (lf 16040714383) (lf 16040714383)) (node (lf 140753663541424) (lf 8117306059743079727116) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 88520954929289) (lf 3252619) (lf 1071986461069115472) (lf 88520954929289)) (node (lf 132503030833321) (lf 9297996768450533867548) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255152219) (lf 999895880608145456) (lf 8255152219) (lf 8255152219)) (node (lf 8523833451) (lf 90169483231246) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572614550798358) (lf 878307491728326696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 1080989266169593896) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 15972810803) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002305) (lf 999880487445512212) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 87966299504672) (lf 11208302727)) (node (lf 6912548903) (lf 138549069316126) (lf 6912548903) (lf 6912548903)) (node (lf 1153027619828400288) (lf 76970511982604) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1639370194860933164) (lf 8707854069482969071624) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 99516071190675) (lf 3408215) (lf 999895880608383024) (lf 99516071190675)) (node (lf 130304007577765) (lf 6641539521041959993372) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820755) (lf 1466394) (lf 6241820755) (lf 6241820755)) (node (lf 2056371) (lf 1152998479011299340) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 3441023) (lf 130857722298476) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 122057803939910) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 1152999578522927118) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022470681) (lf 1144021519816441908) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362559541) (lf 1144024268192858158) (lf 4362559541) (lf 4362559541)) (node (lf 15101321377) (lf 8117197971152999383048) (lf 15101321377) (lf 15101321377)) (node (lf 9482770506747171569856) (lf 8707863083279293595668) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 900812294652502150) (lf 3375413) (lf 8781641058972081029152) (lf 900812294652502150)) (node (lf 31339370061861) (lf 102266661453876) (lf 31339370061861) (lf 31339370061861)) (node (lf 647179) (lf 1153019920293822476) (lf 647179) (lf 647179)) (node (lf 9298226494919463764140) (lf 8117206980551277395980) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 3375457) (lf 122052099571782) (lf 2080579607)) (node (lf 12819243183) (lf 6641602571436743295004) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 16577200160) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114389) (lf 140746884644876) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214830093) (lf 14362894422) (lf 2214830093) (lf 2214830093)) (node (lf 466967) (lf 1117024659453181980) (lf 466967) (lf 466967)) (node (lf 139103322218653) (lf 120954265763920) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609204256988) (lf 8781713106670514438158) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 123708011454617) (lf 125357748936804) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658900736126495391788) (lf 1144030867007455316) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15504007331) (lf 8191020976244990836744) (lf 15504007331) (lf 15504007331)) (node (lf 3293449) (lf 11006148634) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 130849266335770) (lf 1204357)) (node (lf 55528357437477) (lf 136355549569144) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 98415417704456) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 738665110377365512) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9961593105864873598986) (lf 3178821) (lf 999889283538534436) (lf 9961593105864873598986)) (node (lf 11745468579) (lf 16913072252) (lf 11745468579) (lf 11745468579)) (node (lf 5436465223) (lf 1062927585371848718) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 1152998479010938892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31338296188949) (lf 3342701) (lf 999920069864292432) (lf 31338296188949)) (node (lf 11215908654132681343016) (lf 6862999529118679597084) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101141145) (lf 16577232932) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 6493974567954688507918) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52229017165851) (lf 878304192388087836) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076653869361316282518) (lf 900814494748737576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 14764703795) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841377) (lf 90169885884436) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 738671712145571973) (lf 3178785) (lf 738678305187987488) (lf 738671712145571973)) (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 1071955126732570632) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941739) (lf 9127378952) (lf 1941739) (lf 1941739))) (node (node (lf 14161191059) (lf 3178833) (lf 8707863092075386617892) (lf 14161191059)) (node (lf 59926672416781) (lf 139654889193596) (lf 59926672416781) (lf 59926672416781)) (node (lf 22549241934) (lf 1112519959777230868) (lf 22549241934) (lf 22549241934)) (node (lf 1007667) (lf 792710504929165324) (lf 1007667) (lf 1007667))) (node (node (lf 101715631349909) (lf 3449251) (lf 8707863122861712195676) (lf 101715631349909)) (node (lf 8855301943827497320616) (lf 8265006121918684200988) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107586587) (lf 11812134960) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 792711605111881742) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282383) (lf 109962705862667) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 900815594528817196) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 17180917811) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358904001) (lf 1153002877057810452) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 22541666164743) (lf 3408169) (lf 1062937480237989920) (lf 22541666164743)) (node (lf 11745435815) (lf 98967589650476) (lf 11745435815) (lf 11745435815)) (node (lf 2654292) (lf 98415686582284) (lf 2654292) (lf 2654292)) (node (lf 139104396091627) (lf 8707863076682223829000) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 3539287) (lf 8191345257408394657840) (lf 117108525703317)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 1112479278651703328) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 1062926485121794060) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 13087473688) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557072917) (lf 9298113862040845713436) (lf 3557072917) (lf 3557072917)) (node (lf 12839366271999406669852) (lf 2023494) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 1062927584633421838) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 53330676293661) (lf 954870336271843392) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389091381) (lf 1080969476167958586) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474209) (lf 6051171642093026263048) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 140747421515796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 221195) (lf 3408183) (lf 8781650066171335786528) (lf 221195)) (node (lf 10920724719606218145828) (lf 138550545711156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695949) (lf 806234502782550030) (lf 1695949) (lf 1695949)) (node (lf 61030076833839) (lf 666609712409772044) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5838725143) (lf 3539297) (lf 140746078945350) (lf 5838725143)) (node (lf 105015240155279) (lf 7895981168451274506268) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 1071944680231256096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 666610814874189838) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 15436636262) (lf 51129237020685) (lf 51129237020685)) (node (lf 516119) (lf 9372062967922403770396) (lf 516119) (lf 516119)) (node (lf 8265136760400524181660) (lf 122053777408080) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634747966) (lf 81369229377556) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1008911880453079196) (lf 138551888470140) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11658900736126092673052) (lf 1144039663100477540) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 6778806309) (lf 9445399573259522048008) (lf 6778806309) (lf 6778806309)) (node (lf 3244301) (lf 96762392346650) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1071977664975962138) (lf 1335431)) (node (lf 10773348923201055662114) (lf 1144052856904466556) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325151) (lf 738665113665699848) (lf 17114325151) (lf 17114325151)) (node (lf 135255434215590) (lf 90169080578056) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 95668115988614) (lf 3293509) (lf 1153011673150832676) (lf 95668115988614)) (node (lf 12550791331) (lf 125359358771296) (lf 12550791331) (lf 12550791331)) (node (lf 6375989319) (lf 81371846983700) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 720652911562194956) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 1153042459476590672) (lf 10330320810210796666888)) (node (lf 1369129474381414440) (lf 9297969746852769595420) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1008923978503880856) (lf 1153057305299779620) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114361) (lf 87970459942926) (lf 16712114361) (lf 16712114361))) (node (node (lf 52229017165839) (lf 963877533110681628) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639541) (lf 1080969474959999016) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 1062970466325332060) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023611969) (lf 792714902975676436) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617319431) (lf 3293473) (lf 8707601881097975398432) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 139648446742556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 806222408020246540) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925347) (lf 990866690986868744) (lf 1925347) (lf 1925347))) (node (node (lf 46730922074131) (lf 3293521) (lf 140748495257636) (lf 46730922074131)) (node (lf 7315234829) (lf 900812294651707416) (lf 7315234829) (lf 7315234829)) (node (lf 6107603027) (lf 96760446189594) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 96766418878476) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 3187075) (lf 130856648556636) (lf 101715631349897)) (node (lf 1080969475564863656) (lf 9371810766343270563868) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16846135515) (lf 1071955129416925232) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 8707655914397899292686) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 1116999921649516590) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622809) (lf 8412526040109193527340) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 1071986465699643500) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224686273) (lf 1062930883168305172) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 145138219417609) (lf 3440943) (lf 999887084515360800) (lf 145138219417609)) (node (lf 15503515811) (lf 125355869110316) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387799623) (lf 9395658764) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 139104396091565) (lf 130851011411976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 122057602613296) (lf 6641530511650192507012)) (node (lf 61027123601455) (lf 9297870667660967264284) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330785941) (lf 87968916750368) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 8707854071681992327180) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378261) (lf 13087637548) (lf 1946378261) (lf 1946378261)) (node (lf 134702591025301) (lf 8412724189696705167388) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890978005) (lf 130849266253875) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 8707854072781503954958) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625756967207516225564) (lf 1035935129564659776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362510365) (lf 1144024269400817728) (lf 4362510365) (lf 4362510365)) (node (lf 6913040483) (lf 8117206978352254140424) (lf 6913040483) (lf 6913040483)) (node (lf 3326211) (lf 87966299193370) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1206988891270258698) (lf 3522871) (lf 140748226822176) (lf 1206988891270258698)) (node (lf 92919941079177) (lf 13423345728) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 78070694699022) (lf 1695939) (lf 1695939)) (node (lf 13503516619794991923246) (lf 666609716033650700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429659287) (lf 3539301) (lf 1071977664975962182) (lf 14429659287)) (node (lf 12819226767) (lf 9150359765465805717532) (lf 12819226767) (lf 12819226767)) (node (lf 15101255881) (lf 90164651515940) (lf 15101255881) (lf 15101255881)) (node (lf 9298276040562678857908) (lf 81373390077966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515687) (lf 1080956280149180446) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 2023504) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887647) (lf 6051252713483388846100) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2617548835) (lf 1144030866671910996) (lf 2617548835) (lf 2617548835)) (node (lf 8523358271) (lf 1117024664016584800) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 74772159610888) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 1062946276330831898) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597603) (lf 3195163) (lf 1071978764487606298) (lf 1597603)) (node (lf 99517145063587) (lf 86871887822876) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862583857) (lf 74774777298952) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449976939) (lf 8117360100739585015816) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354310790) (lf 3227975) (lf 1062939679261327396) (lf 927837191354310790)) (node (lf 128655344107682) (lf 16107995236) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989263) (lf 135799618797588) (lf 6375989263) (lf 6375989263)) (node (lf 141303419347121) (lf 8781370831999322030092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428900450345582600) (lf 3391859) (lf 1153043558988234832) (lf 10330428900450345582600)) (node (lf 106114751783081) (lf 8264979100320919928860) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867118911640) (lf 96765009854512) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 738668408912248846) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696870927) (lf 1116999920441557020) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825541145) (lf 1117002670025932840) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 15838576691) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926620958785) (lf 96766955749396) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764852231) (lf 3522851) (lf 8117360113933724549152) (lf 4764852231)) (node (lf 8412526040113757855876) (lf 102265185058846) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231119024) (lf 1112477078286237708) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930565189677) (lf 1071931485487497224) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10182836931263069331474) (lf 3473749) (lf 999895880608301104) (lf 10182836931263069331474)) (node (lf 11611185293) (lf 9150593950447406153752) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 16576544794) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 999876089399001100) (lf 2056439) (lf 2056439))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 130856782774366) (lf 6789122479188201341064)) (node (lf 417827) (lf 131954818383900) (lf 417827) (lf 417827)) (node (lf 53332555817045) (lf 7986610246) (lf 53332555817045) (lf 53332555817045)) (node (lf 9372081034554964132026) (lf 999877188910628878) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581619609742) (lf 109964250480692) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8254873627) (lf 1035937877001551916) (lf 8254873627) (lf 8254873627)) (node (lf 15101321437) (lf 630578716367486984) (lf 15101321437) (lf 15101321437)) (node (lf 141303956119745) (lf 120956211920916) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 756688309476966532) (lf 3211569) (lf 1153009474127659040) (lf 756688309476966532)) (node (lf 1384489) (lf 13423198254) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511622) (lf 1112518859728715788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9298240007368016167116) (lf 5903597691702104670220) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 130853695766576) (lf 7822230220957683957892)) (node (lf 11142328850567662002214) (lf 900812294920142876) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134705007206549) (lf 1112511164489383968) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 8781650055176219508748) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361947) (lf 13087801408) (lf 6241361947) (lf 6241361947)) (node (lf 1098979476296319124) (lf 9371954881531346681884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766813) (lf 140749501890630) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 9445732842930482954254) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 106113677910173) (lf 1144021520621748288) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389140509) (lf 9371954901322555981888) (lf 8389140509) (lf 8389140509)) (node (lf 6913024035) (lf 6051198663690790535176) (lf 6913024035) (lf 6913024035)) (node (lf 3178761) (lf 90164651393050) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112160656171140) (lf 3195197) (lf 8117360116132747804708) (lf 112160656171140)) (node (lf 101716168319113) (lf 138551351017536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 990869989521514510) (lf 1925315) (lf 1925315)) (node (lf 140203907735783) (lf 720652908340920332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3457383) (lf 1071978764487606342) (lf 14429708439)) (node (lf 131404458745999) (lf 7822203199355556839452) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430052505) (lf 98417297195044) (lf 14430052505) (lf 14430052505)) (node (lf 974951) (lf 792711602964217870) (lf 974951) (lf 974951))) (node (node (lf 120957017759892) (lf 878300893584719896) (lf 120957017759892) (lf 120957017759892)) (node (lf 1466535) (lf 6862999530218191224862) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 135805524607056) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 8117288049742616723476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351843) (lf 131956429316192) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 1144050660901109880) (lf 4228243487) (lf 4228243487)) (node (lf 134156258156770) (lf 1062924286098096136) (lf 134156258156770) (lf 134156258156770)) (node (lf 3293455) (lf 573466) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286739) (lf 3178773) (lf 122052099571738) (lf 286739)) (node (lf 55528088969251) (lf 1144039662764933220) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 1112466082901360648) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156708) (lf 87970057289736) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 25840603750407) (lf 3375425) (lf 9445525689442251440164) (lf 25840603750407)) (node (lf 828755251310133384) (lf 15436677222) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480269) (lf 16577052686) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 9395453964) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13745439023113) (lf 3244397) (lf 1071986461069115462) (lf 13745439023113)) (node (lf 35737416622121) (lf 9150368772665060474908) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295834777) (lf 11006271524) (lf 14295834777) (lf 14295834777)) (node (lf 2023639) (lf 1062927584632979470) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454295) (lf 1135014318682636312) (lf 18144022454295) (lf 18144022454295)) (node (lf 1368215) (lf 1080987066475216926) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 140746078945331) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 738671708118220820) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 1153052355081388058) (lf 10000375941)) (node (lf 95119098552453) (lf 105563585773596) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575969) (lf 16577003528) (lf 8657575969) (lf 8657575969)) (node (lf 16040960235) (lf 74772159971336) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570256915) (lf 3260747) (lf 8707854084876131860516) (lf 5570256915)) (node (lf 59926672416805) (lf 17047617662) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783569038) (lf 1062930883168067604) (lf 130856783569038) (lf 130856783569038)) (node (lf 140753663525040) (lf 90169349013516) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805780631) (lf 3375481) (lf 1153051255569743952) (lf 10805780631)) (node (lf 132504104607917) (lf 9371783744745506291740) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869851) (lf 1112511165563125808) (lf 6241869851) (lf 6241869851)) (node (lf 8523833435) (lf 8707601871202370748430) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550765582) (lf 1116999921246863400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622745) (lf 1117024660258488360) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 15973376110) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358969585) (lf 9932685332) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 990879885126320160) (lf 10134610055)) (node (lf 6912532515) (lf 13423149096) (lf 6912532515) (lf 6912532515)) (node (lf 1728707) (lf 98415686500364) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517228) (lf 8781641045777941495816) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516339626131) (lf 3424599) (lf 11811815472) (lf 99516339626131)) (node (lf 130304007577741) (lf 6862900449926877265948) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933397) (lf 129754385448986) (lf 5704933397) (lf 5704933397)) (node (lf 1859763) (lf 990868890010124300) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 3506559) (lf 140753327095916) (lf 85232590957989897410068490)) (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 573491) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067565) (lf 990869989521752078) (lf 8658067565) (lf 8658067565))) (node (node (lf 53328528793625) (lf 878307492936286266) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362559533) (lf 1080969475765305396) (lf 4362559533) (lf 4362559533)) (node (lf 141302345490593) (lf 76974940848136) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506746634698944) (lf 8781650059574266019860) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 900812294652502148) (lf 3391797) (lf 9445723845626832846880) (lf 900812294652502148)) (node (lf 26940786647049) (lf 105565196386356) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 78068748337166) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 78074720927756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838675991) (lf 3440993) (lf 655430) (lf 5838675991)) (node (lf 11879702671) (lf 6862963500321660567580) (lf 11879702671) (lf 11879702671)) (node (lf 12618104422856248672278) (lf 1112518861070893088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 8781713105571002810380) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521677) (lf 15033171979) (lf 51129505521677) (lf 51129505521677)) (node (lf 516147) (lf 1135039057962696732) (lf 516147) (lf 516147)) (node (lf 121510330736797) (lf 135804450734160) (lf 121510330736797) (lf 121510330736797)) (node (lf 2089087) (lf 738671705165348884) (lf 2089087) (lf 2089087))) (node (node (lf 864779649745649816) (lf 16107765771) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11658900736126495391772) (lf 1144031966519083094) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 8634112179769926238370) (lf 81372987424776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 1062939679260966938) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 140746078945306) (lf 1335429)) (node (lf 55528894308389) (lf 138554572824700) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 720650710592782344) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 738665111048454152) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044522893318) (lf 3195205) (lf 11006427172) (lf 81605370723245044522893318)) (node (lf 12550791341) (lf 17047289982) (lf 12550791341) (lf 12550791341)) (node (lf 6376005711) (lf 81367283220500) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 6051252709085342334988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759285257) (lf 3162479) (lf 14764703824) (lf 31337759285257)) (node (lf 1369121227842879528) (lf 7084360458003596869660) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950489) (lf 1112518861339328548) (lf 16711950489) (lf 16711950489)) (node (lf 1693419988264583224) (lf 720654010402734094) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18144022421519) (lf 878307490923020316) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543157) (lf 900818892795314216) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 14765416540) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841345) (lf 8707601874500905631764) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1105927) (lf 3211553) (lf 8117306070738196004896) (lf 1105927)) (node (lf 125906229502117) (lf 16107405340) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 1071931486091722760) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040943843) (lf 1062924286098456584) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 3211601) (lf 8781650068370359042084) (lf 14161207443)) (node (lf 3020201997) (lf 6346382606463792283672) (lf 3020201997) (lf 3020201997)) (node (lf 184724396580942) (lf 87964353036314) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 792710505600253964) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 3473785) (lf 8781650099156684619868) (lf 10805780629)) (node (lf 1080961229026328744) (lf 1080969474154692636) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8255135771) (lf 16577331248) (lf 8255135771) (lf 8255135771)) (node (lf 16980599019) (lf 8117360104038119899150) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326799) (lf 109964250415148) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711688377) (lf 1080959579623637036) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 17181335680) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751857) (lf 990873288056635412) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1188972293469052934) (lf 3457321) (lf 1071944679626948640) (lf 1188972293469052934)) (node (lf 11342766215) (lf 102266124582956) (lf 11342766215) (lf 11342766215)) (node (lf 2654308) (lf 76973800554508) (lf 2654308) (lf 2654308)) (node (lf 139104396091621) (lf 8781650052977196253192) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516071190661) (lf 3178845) (lf 120958090969136) (lf 99516071190661)) (node (lf 26941189316623) (lf 8264852999531353325596) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879316) (lf 792721498770374688) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 1071933684510752780) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214830107) (lf 13087506460) (lf 2214830107) (lf 2214830107)) (node (lf 93091568007182266614972436) (lf 8265105201110486532124) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861148) (lf 129749620408371) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 1071934784022380558) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53330676293657) (lf 963877535526600768) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389091373) (lf 1144024268998164538) (lf 8389091373) (lf 8389091373)) (node (lf 17248821409) (lf 6493893499862860808200) (lf 17248821409) (lf 17248821409)) (node (lf 3195139) (lf 8781713109969049321492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155085) (lf 3424567) (lf 9445732852826087604256) (lf 1155085)) (node (lf 10920724715757726105608) (lf 139650057355316) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679555) (lf 1112485874513608718) (lf 1679555) (lf 1679555)) (node (lf 69826438324271) (lf 6051198665889813790732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893331) (lf 3375461) (lf 999920069864292422) (lf 10268893331)) (node (lf 131403519221903) (lf 8264916049926136627228) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150857) (lf 1112519960582537248) (lf 14430150857) (lf 14430150857)) (node (lf 16443547861) (lf 666610815545278478) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361941) (lf 1966091) (lf 6241361941) (lf 6241361941)) (node (lf 93696104730989123072213014) (lf 9372080982320913285148) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 655411) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634616894) (lf 999880487445151764) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1008911880453079192) (lf 139651400097918) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564735) (lf 139654084493438) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 738665108095582216) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 990888681219162138) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1153042459476590618) (lf 1597575)) (node (lf 10773348927599370608674) (lf 94568200896536) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 74771488727048) (lf 1581121) (lf 1581121)) (node (lf 135255904018598) (lf 8707601867903835865096) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 113260302033030) (lf 3342661) (lf 990882084149657636) (lf 113260302033030)) (node (lf 102266259734690) (lf 126458870415456) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731143) (lf 81369229582356) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363565) (lf 8117288045344570212364) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330428900450345598996) (lf 3342703) (lf 14898937936) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 7084387479601361141788) (lf 97318524526761) (lf 97318524526761)) (node (lf 1117015867253227672) (lf 135801497763888) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018041) (lf 8707583856803861233678) (lf 17249018041) (lf 17249018041))) (node (node (lf 52231030448159) (lf 1008892084880637963) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362543145) (lf 954873083440300072) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 1071977669606621276) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590881) (lf 792714903646765076) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764803079) (lf 3326241) (lf 8781388857392947822624) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 92369580261406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 666609714087493644) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056427) (lf 999873890375827464) (lf 2056427) (lf 2056427))) (node (node (lf 46731190542357) (lf 3342673) (lf 8781713118765142343716) (lf 46731190542357)) (node (lf 11879686309) (lf 1080969473886257176) (lf 11879686309) (lf 11879686309)) (node (lf 5704933395) (lf 12013060122) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 8707655913298387664908) (lf 2007267) (lf 2007267))) (node (node (lf 10805780617) (lf 3219847) (lf 140752253354076) (lf 10805780617)) (node (lf 1466419) (lf 954873082634993692) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 1112519961656279088) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 8781442890692871716878) (lf 17114816731) (lf 17114816731))) (node (node (lf 855771900802154638) (lf 1135014320159031342) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9150449853405299277976) (lf 1080969475228434476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12986944728738600452128) (lf 1153052358504087662) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224555201) (lf 1071938082557263892) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110511187370119) (lf 3457327) (lf 10738073632) (lf 110511187370119)) (node (lf 11745419399) (lf 126455380754476) (lf 11745419399) (lf 11745419399)) (node (lf 1468220762757849094) (lf 12013633548) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507057627309) (lf 140746616209416) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822122132367603810436) (lf 3293533) (lf 8707863098672456384560) (lf 7822122132367603810436)) (node (lf 61026184060943) (lf 9371657643955939688476) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 87966299349024) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 8781641047976964751372) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237069845) (lf 13087653934) (lf 51129237069845) (lf 51129237069845)) (node (lf 134702322458773) (lf 1080987066340999196) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218715) (lf 130853897093190) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 122055320911886) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625756967207516225560) (lf 131954483134528) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8389140533) (lf 1080980471687053376) (lf 8389140533) (lf 8389140533)) (node (lf 7181475939) (lf 78074452492296) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 990879885126008858) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1206988891270258698) (lf 3359035) (lf 8781713116566119088160) (lf 1206988891270258698)) (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 98415820800014) (lf 1794255) (lf 1794255)) (node (lf 13503584176538449985582) (lf 8117234002149041668108) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546515) (lf 3359079) (lf 1153042459476590662) (lf 10671546515)) (node (lf 16040583343) (lf 9297933718055750565916) (lf 16040583343) (lf 16040583343)) (node (lf 16711950551) (lf 98417297113124) (lf 16711950551) (lf 16711950551)) (node (lf 2023543) (lf 8707529813608332689422) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682637) (lf 17047249022) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515671) (lf 6641602572536254922782) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 129749620490291) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 6493974571253223391252) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6644080675) (lf 1008923977362178134) (lf 6644080675) (lf 6644080675)) (node (lf 4228341807) (lf 1135039062526099552) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 990866690986426376) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211535) (lf 1071953475719790618) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 873787397950718084) (lf 3244315) (lf 15838576666) (lf 873787397950718084)) (node (lf 125905424130211) (lf 92369446043676) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362543153) (lf 135798813491208) (lf 4362543153) (lf 4362543153)) (node (lf 7315742819) (lf 8191147077034557440008) (lf 7315742819) (lf 7315742819))) (node (node (lf 1204243) (lf 3342663) (lf 1071946878650286116) (lf 1204243)) (node (lf 128655344124066) (lf 16108011622) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731087) (lf 1112510064172433428) (lf 7449731087) (lf 7449731087)) (node (lf 140753663541484) (lf 9445453618654073847820) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 88520954929301) (lf 3473779) (lf 15838576720) (lf 88520954929301)) (node (lf 132503030849705) (lf 8412553052910864777244) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 135801497845808) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 738668409583337486) (lf 8389615723) (lf 8389615723))) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 1135017068535447592) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 15839158380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238421270592) (lf 8707655917696434176020) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 79187223900077411688054791) (lf 3178789) (lf 96767761055776) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 13423067166) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119008) (lf 806234502648332300) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68726792478765) (lf 1152996279988125704) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981046451145187346) (lf 3490133) (lf 11811733552) (lf 10182981046451145187346)) (node (lf 15906218149) (lf 9371954879332323426328) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 120958292295706) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 9395814412) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 3359103) (lf 140752387571806) (lf 85231410240267290920763402)) (node (lf 417811) (lf 1117002669220626460) (lf 417811) (lf 417811)) (node (lf 68725987057755) (lf 16576544838) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 9530032142) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 1008913530995081268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11585104751532957909018) (lf 1144024268058640428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 6493884492663606050824) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303419248833) (lf 8781641052375011262484) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 900803497552822404) (lf 3244337) (lf 8191345248612301635616) (lf 900803497552822404)) (node (lf 26940786663461) (lf 116559910174766) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646728) (lf 1071933684510515212) (lf 1646728) (lf 1646728)) (node (lf 9298240007368016167084) (lf 6493893502061884063756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957885309060) (lf 3277151) (lf 140749300564016) (lf 7822230220957885309060)) (node (lf 91277957943850287122137102) (lf 8264898035527627112476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364884) (lf 10737836064) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 9445732841830971326476) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 1638411) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002839869819446395028) (lf 9150611967044938924060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928797) (lf 140754065293382) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975708) (lf 129751902421006) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 106113677910169) (lf 116561655914580) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389042221) (lf 1117024661869101120) (lf 8389042221) (lf 8389042221)) (node (lf 15504023779) (lf 6493920521460625080328) (lf 15504023779) (lf 15504023779)) (node (lf 3211529) (lf 90165322481690) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112161729912964) (lf 3277117) (lf 8191147092427720228900) (lf 112161729912964)) (node (lf 101716705222793) (lf 139650862661696) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 1112511163281424398) (lf 1925339) (lf 1925339)) (node (lf 132507192058031) (lf 792710503452590092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 3506535) (lf 1153043558988234822) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 7895990175650529263644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868569) (lf 90167940087844) (lf 16711868569) (lf 16711868569)) (node (lf 974935) (lf 78070023405582) (lf 974935) (lf 974935))) (node (node (lf 120957017759884) (lf 878307490654584856) (lf 120957017759884) (lf 120957017759884)) (node (lf 1466519) (lf 7084360459103108497438) (lf 1466519) (lf 1466519)) (node (lf 52232909938719) (lf 130849266335795) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099734106334) (lf 87970862596116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 1144052859924365436) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 1071931485487054856) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326223) (lf 129749620408346) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p39461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe431991bc95373c3c9638e0294ef118c53b86470f12123c248849309164b4c9678f431e7a109496d8a9b1e1d4b662e092d8a5b7124c2478f3d1212244c46a8905126e252424584610b6a1e7c3b392db25aa3cea96dc53125592a6e2e292d91e761d8454d52d9890a05dc298859b0ada15c43bc92d78dd61d7296ac1690a9d2a6e2d78a9aa5a7118c53b8647121623843f8849308ca4b3c730807502b23bfa967c46314ee191c482893710ba122c96752d189b2035a967c09b059a4b16212831094ef1244249848b220e3d0421292cf14ee025c00592bb21e616bc9604a77884a4b143c48301088241342da8a76a59f122c76092b3126e217418882cd013a005403987f111c2220496681591ffd4b361f492cb87724b26319829ea58f010404b52c5884a123c87d85a1258216f487952c382ca01d2960d2c102ba3ffa960c4931e82122c230854f11ae238443092bf86220b3404d52bd88c64ad487d52bb890a4ae60bb807ca56f118c82692b58556191a959c7eb120a118c32380731d814ac613384b1062a4abe93088b4a55b16f42cd52ab88c64a12954c7070e06167a953c4650b4215bc952c4c324554a8e238846d25431c1c3818594a53f11cc17881ff05314a760da841301394a6e0fe801ea533000c029529785de0262935c1af24d54a5682692811d254a4e0d78fd2a523053492c80a1245d20864898820a34307f416540e98286051407491a1034d4a3e0fe829ea51b06bc2cd528b8eea166a944c1fd046d4a1e48588e10fe201c2942d27100e54a0e24790f8a5031d2c15a817124ff191c93ed15900e949ee32392798b3a235a93bc431086e0e3293ac46f24e70d1c1a2801ea4e34564323526f84ce084a936c74b0aa149ae17c809ca4d3097418a52678e7e191a932c7cb0d061f12931c2f9013149864708860a4bf06bc2cb525d916e236425584610a99496e2438082a313120c8c4525980d2057c0385257835206b41c64227848a089a92ac5b109611676470890a8b33167423b85988d0311e423f85968cf71a0433d8480a3af1c0c20791d68f071c0c3c152538682032c1d3835c8feb1fd449a87dca4a30ddc1b981c0a49f17042b848ab915611aa926c88f115d492e03992498956491e3f98885116d4916204843ca48700c4920c0730fda014c8fec9250fc124fe8fe893ea47f1fdc91ec937120948ee26c817aa47310243d68442a46f0ddc1b981b68e33250449f43b38e020ecc38c52358a56067c0a0523381420502918d22700e5223e49b888ea45f0504916d15d0fd148ae0389229889a489e3f98885112d48961c381b6a447227449287f8a443236c49a88aca43f1bf4113521d8262017a43bc94110ed09461288614a4371c0438c5219826e017a8e8c70123a1485e26886caa42b04bc06a52138e020ecc8e8521188261a3a907c3ab08120ca421e520d81a215b2905c6f90da6455438788c3a3fa230a8b4c26d06de45a44255209834a46861b791a11051481e0b78e84a40b1c0c396877ea40724ec45d5201a3e204628ffc34107461bb41ae51d98e0a4762435c36f0e1e21ac8fec941124d09c61cf86f904e1213e48c884ea3f70e8c21e51f98caa1d82495c92d125547de84082a91d4d47d6374875ea3e7046c8f8c7d712610d861a08360a3df1cb43ae427184e21c3c8f6c84f123224ba8f5c34107460d72433c867125106f626c80dc837306e41c181bca3d31fac8f3c937105d4796376875e902b24b440a51e38166045a8f0c8c911fb246447e51df8e021b9c1d48718a3bb24ec409491b9022045a3ecc7d912361ac28edc867102547662ef861490cf24ec43351d78e721e0a8eac7d910d60dba47bc94111ed474e08b836f22d220428e8c6e10e31205e362838c8faf1f5c40b51cf86861c0c39c86ca86b70d041ad435f86820d7a8e6c8f7128220428e5c20d04d9472647b89411095471e4a088c2a38b1cb43c051c38c5a46f28e0c5cb025e46fe0ba81f0a37b07f414c51bb889a02fc443c8930ecb244c406435986820d623b0c7650d6a1d82303c6eb0ec518061f8842d06de45a444344458c021adc3034441888a0dcc220516588d601dc8b288a097f72f7c5fd878f17f946e637785fca36f0ec414451b582e646ce013807ca3630b24243802900fd46be48391ad924a22428d5c3ab051246a61c0843ca34f1214013817900f946961b791a390aa4686496886ea33f0b0c03f48579232215a30bc34701ee454a145c2510c2d0a16142837505154676152807323370c3c8ccc7eb126e21728cbc2e90d1d465603991938fda1f4e3e98891089d46463f7918f922623528c6c5f3089d462e12a82530d1d46263168480a30f189c240518584021b2a8c1c2c10cc1460609580d4a2ff113c10b917d912a211e4708846a2f714dc365517985ae45c28bbc24b0505455e8ab807380d201ca8bac26722e700dc029517180d6022a8b7c2e7013145b627386b1118a45ae49d891c913324d444c5169928221aa8b3c27b00c1459649a87e8a2c700f404551618fd2457e49a87f4824b04941c6515d926a206a8adc81d126e1fda8acc90b11c21fc28abc2150fda210e492884291d323ac47451558966139a8a9c70504a20e328a8c40f0e720f0a8a7c4a50139453638186890c33096430c514b89da03d428e42278baa183a10dc21b044e007a385c6f90e15) (ReplayFast.packedGroup 6 0x423a6a7c0291a9d4c8e240932188921b2a98fc63326354c76718826721254c6e15e91bca63307f414b531783fa08ca98ac81b24654c4e8ae890290fb24dc43e53118b4a153a93ec46524f94c3e1a880daa61b49dc0f7523388ca1184919530b926a206c701ce0302854c1675e81591ff54c0e20b8310a5ef1194485930311c23a043f88074a5e7002c93152f1a08a053c7fc52d189861542961c029257b07f497152b7857a0a5a7e9cfd3260a3a4a7e9c16502b23f4a787c91310fd29de15582a91d81224644287f28d53118c2498491212229dc3548f410c8e242c47087f11212244c46a8905126e1f7c48189351036124c4488f0f1dfe2a6c73092b702ba055479d91a71dd94ade2498eff030a11942308141013e000c0508eed02e6009c8d38f3b0aa24adc2618dd10256035a95bc4610aa24ace26180d7250f040c0284a9b88ca056403a4891892622440a78efe9123124c484891311aa2a6c79d890b11c21fc48158e61091e3cf4211887f120e24944488905126e20bc0c281d103aa0fb42da8f4510aa3bb405c844ca057119496146a994ee0614247849108ca1aa40d790fd257a3fec4818935103640ac9438ebca057122c23284611c06050c0ae815521de469c7d24e0387720be4319829f002a026242ac531090a05e42df92f48d53124c2489091091e122c3549049257a108c482893710ba0c4416688551c56354e020809890ab1aa42479049257a242448988d5153643bc211849309224244482893710ba0c5443f882f21f629dc0c292ab04ce3af48468485005221540a48d4f857a020a42ac1d107da040c08583491f4a05e426c80de8d5329dc0c284930922424423192d110aa4acc9788e030d52053c7ff90030c8e16d44828937115e12c2354c42308c61aa47ff90030c8e16d448481d51067244c41946a98846119423184610d52191c4818905126a24dc40d882f10ba050c0ea8311062a0ee42da82cd04ce425431982bd05351aa6211848f0922119423091091aa6353c2da81d5105e20d449b88e1103a21f4430894b028605041f68311062a1e7c1dd83bd01420294121826b04ce1dc497986a89c07215453b92b309261244848818525a2122c2328461256e4a4c81589030a62121449a881b05f24bbc0a185bd0292055497b4855892612448488a77030a4b4470184232616053c42a530b8916118c7ff8df30c8e01044828099126e0b34984c85d06212156245846310aa191c97d8e2ea60f24d442d485588461244249846508c2240c4828909126a24dc489881b105e217443f814302820744188831507da0eec05080a504860e441708119102a2152982c165029e3a02981c46508c2240c97fc9351036050c17c83b9234318cc14f91a10535380e2498491212229dc0c292d10916380c97dc04124c54a1e0ac9286a5e34bec81584930922424423192f125fd4c0649b88d0a057124c248909114ee0614968846508c24adc9499047120624140ae8935126e206c3ef814302820be41dc800300a618cc14f826703fa40aa97dca772566124c2489091030a4b4423192fb25ff191c88052fd8c661a4297dc4850a6216fc0c28903120a242449a8937122620bc42e887f25f2108c1888315048609ac13392fb0292053c0b0856d09b23daa97dc1d107d20fb4085810906760fdc434c6a9125a215417046a990de21a41b786a9069d4be640d8531030a122c232846125260be49778147028602840a492f79ef24bd626c856ca5df0ee4976c633053e007424052b3892612448488a77030a4b442458465256624dc42e92ed209a3b042118165062201d416687f10132238400a888125994bb624584630c8e4aac4848e931d02244c211814f10fe0be404c92eb802a4b32968c49108ca118c2309107209e4bb480086470846053c9438903120a3b0c49a8937103620bc0a081d1013e02840818fab02f2009c9684a77892629dc79f4a9b88c24bba53bca9b0922123c2458a7725d643f496fc2f9013529de248848f0926424453b92df06021d843538aa491f723ec979c92d12894bae248849321222a6c24585c725d6025c04d8049008e0b3417c846508c611846ad91071aae49dc32381ef03da240c4828907020605240b98935126e24947d590011036217440580a1017a0c441e28144a5d744049558ebea5bf122c96092df25d64b4c87d92ab1d794bae88492ab1d894b7e88392ab1d854b0695d800b012d2a6e2498491212229dc247848b08c6118496392c1153638bc96e864725d638a2960c48f21f2412c96f846309261244848842325824bc432352c1a1e616c496052f188c2242448988d521e24bbe2d892d4a583124c2489091258243ca976c49108c6118488390f50c8e4bae2d8816912124b968c7854ea5bf412c21184930922424453b92df0916118c242853125ca442c8848647120a24dc42e8311059a4ba604e801725cf18cc24052e5891614c4954842308c64b6c3ba8777220e355c3238905121224dc489885d10fe0c4418a82cd04ba099c04e9093001600540248047071a4b8c1a4835107da05847d552e3857a08ca970c5310b354b7e245929508464acc49b885d257d4b767158e311c664b4e298877525a54a5624784910916119423190512092413c94a8775208e4b6e29892d38b7e166a848d09105563d02848c2a105460aac8489107259f)) (q (ReplayFast.packedGroup 6 0x4ce279ecd4f2111203687684850a6216fc2b5857102ee3cf42df853109163ce424f90eb25a61dd44064f3da1da16fc24285310ae205dc82284231ff205e47d181490ad6130c2458f3d030a48cc40d893510b620b418881d1059a042c6a98e269e7b3fe40bc8fa3014205dc8228149258e389c08580bf1016249442f92be89bb1aa426e8f3d2201412617c92fc9e7b1d2c87844dd891e124c27786a90e7e122c24284dd02ee38cc99c8f3d20074bcc95d4e338a62493a26ec4ef09261244848848f0d521cfc26e904921f61d1c87f8e33030a400c7fd50958082008403050038846124c2478f3d090a053c8019233103624d442d882d062a074412e8103021642547154e33891e41247198ffaa0a317242b84e33891e124c79e874721fe4ce4242873f1c66400e7d281790b924bda7a2c1d9116e20de44288369c67053c24592c71c56108c232846308c202840858e33124a202c05e8349079a0d340a2908d103600a449a890310b6191418883150bd20b3412e9295047138ce42f881f0c664a9a26ec4ef090a124424986a90e7e122c29884dd1e823d0c3a38f450b7e357696987750ad620362ca80fd036e101c94944dd8926124484884ef0d521cfc4068185036a13743a3904d1ffe16d40a78d55105e24dc40e9233234e3ea226ec531090a0c0424592dd25f211048288d5d1abe400c211814f1c663eb40bc8573131e137426a92e9090138ce919881b126a216c416831503a20974081810b212a38ca97cc5310b7e1dd42b585950e0e12ec27884d70f8a10ec1b8837525d21204224861505f21a52974c6310c5e1b2a96ec531090a442c82790010b7e108c0a7857102f23eac919881b126a216c416831503a20974081810b1c624256020802100b92036354873f09de124c2489091101a1d1c883853121292036298880d212b121424582f925d120362458491091e4b1c96e8531090a442c82785bf084615c42b5814902f2130c7d590010216028405f880b101a2494489885f0fc60c44166809d005e0142277c6a908ca118c2779095265643c2941d0e90e96438a84acec10e963aea6aac42303a913be35484ef1aaa42548738a770e7e1194249848f1e7a3af487d874721fe1734941847f260a3fec03a87f10fd2238449a886110364a9c7d2817525ef13642ba52a78916119423080a1246605140c283b907920c4416692a5853e4a5600a809ca5071cfc23284610ae215ac0a48175098601d47d292831ff5425653b873f08ca118429885c10ae215ac0a481750986425475c8fa3252a3fe284ac53114ee122c2328493092242547a08e611e863bfc776874700ea3d143f4928b126a061498a5095892229dc2328461212a1d1c7608fa91ffe4a5603a928381421fa43f68935124a206c4059282a12b122c0d7853108ca118484a80750fd21fb449a89251036202c95292d31f5a4a5480152a588ca11847d59001252b0284941c145079a03026aad28309de439c2458493092235547a09107035e4b7a6aac4931e7e1aa43a384910b8211c424581af258e42546aa814902b205ac0f4812f1ed54a4e27887c4a12b3b149458ec29aab122c24885770d521d1c0d792dd14ee119423180750fe223844858861110219142f48d5506220c54166825d04ce027400580151fa64c7496990949fa711cc11c834907c60ee414f4d5594ee119403a87eb126e1f7c3f489351036122c2e08471035e166c35487470aee11cc20f83c908323f4c04e8015005e35549698d5d22a20a7a6aacd552477098c0294fd388ca01d43f4893510361fc447088610aee0b34187826305f235562488493038611942308d551ab203a480044ef89de4a0a2b3c3a3087513be87384ef14ee122c24984911fa648ec7a0904d1d82441c211902b0fd624dc417856725be16d40c281d4a477124c7e9853109de1aa439f84650e8e159c7308f450b7e4a942b545679fa614c453b86a90e7e122c2b39293084640ac3f887eb11c224dc430882f06220b3491d809aa52714c476285bf15372a6c2b8523b830a07542d092a7153748ec2b5456789224a547499051209e4a4c54d85bf0fd224d497c44ef89de124c87344efa50629dc180848b08ca118c2308fd309de34fc8748eb9208a3ce403a84230fe2238448588610c8a0c4418a85e90be60b3412e9089013602640c281b50366002c00a80491ff208e4948933f1f4513be7e9847314ee122c2328461092213bc7a08ec1220e01d496f87e9030a24d47ff881b05f2050c04c83b90ac7005414f44ef8d5211c439f8563145e412c180848b0846289c22087bf0f5a15bc2ca84ef1451158e79f85632546159c2488a770602122c23284632096108c99e92df030a06d40d9817b25ee19142f482f90132004c005801500924cfc06d810303a220bc41a893711c21fac4308075062a09742f982391d414cfe1a0838d07460d441658a50a67b122c23284631d86355c03a87f111c2242c430864506220c542f485f3059a0974849809b013206d40d9800b002a01240bd823906a20e3299dc18501394a0e94190e6a6734774875849b21c94776248848f21f922ee8ee88baa66f028405e51ef8a624b4c8f7859aa66b05d42b646a98d52439a999c10301ad4cc6100829ea517171c945532f8efa166a996c6b70d821d8a995d28122014ca63ba8690a64f1b843b1532584ce) (q (ReplayFast.packedGroup 6 0x21547318f4d1e223d440b28423144e1d1c2b28a7c90ab168462785bf091a122c93e8423165e3b34154816510aa40aa597c48d092e168462785bf24fa108c24c83010916118c1558b2f030a4a9c3a38647120a242c49b88e1105e1fc481591ef1aa92cbe220809b165e4b8e0b291ef829e3a0a597c2f922521a8c3a38b2f0aca2f82627c499092a12342458ec922323d2482a82ad02ca108c97c88558fe21fac470893710c220bc18881d5059a061404d468789ba125c24c8495091a0c04245846310aa110462786871e923d3c7a68f111ea20aac21187470c8e240c48489351226206c43f91ef030a4b8c0a78f00a5c7123424c8f01092a123424c8f490a62125c7a78485091648cc777863302f2263c24051ef8a6212142cd92e307d205242b8856d0dd647ba971c485077218cc97684810d06275a343cc4f0602110424a848d0916118c343911d223241543a384250556191c4818905121224d449b89131036217443f92bf030a4c7424a8497091a446c245846508c20fa41f6834925c6401c91981411f62027c013817901ba156459952e3877212149a052bfa63a0fb41a492e28d0f313c1808441092e123495f912520b2108c343930585420a8c967909c8d0f123424b91250a621214245846508c21a1c0c2900b029e4c1439f930907d2050c8ae887aa6130ee49a05305829e123424b9125090a122c2b8856b02f2130c7da80a1262a4bec71d46878b36026c341868713ae120295fc531189e0c04220848d08c60aac95f93050c8e241448489371226217443f9309234e4cfa984c48d26114cae24b848d201a48cc7db530988461214180848b14f21a8c99e81791666263c2b684810dd618c43ae5305890a125c246848b0e7e1d1c2b8856b225205240bc84c31f72403c050931525f638fa95fc48d20ad313e24c848d08c64afc6278e631e9a3c447a882ad0e8e49c481552bf892a12342318ec9223a4464156874724e24be2627c49709321234245853124fa108c62792959aee35ec76682a920561fc4470886106220b3404d81851aba402a627c423092e1264246846305564a540c292a70e8e191c48189051212242c49a89371226238440d885d10fe1fc481583150622313c741814f1537090c24b849908ca11841f483ed06760e441fb8141014a2a6a953ced11b16361c6ae900ea52b0aac2118301092e123424584630136166c16692950e8e191c482893726114a5622091291b121a0c953527d88c6416482e8e9505561d1c93e8646a34705647ea485589ba125c24c8495091a0c0424588551aee35e488c8d7b1e9a449482c853125a606140da900b1aba3b3424292bf0ea20f0c9a04d5d829e108c2328461055240ac3f887e90fd6238449a893710c2206c4178311062a05040a181d104860fdc052839d15370dbc8d182e090ab137424b8499092a12342458463055635743238903126a206c54d92951e923d3c78892d3030a2154777816124663c0294ad29526554b8e21192c71c6e0c4418a82cd04ba099c04e9099001600549715295890a118c15586471212244c43f8905126e21744178903126a206c24b848d0a624c1494a885526794d0617c92eca67b4cfc2118311059a4cf299fc14f02c23db299ec48b25df4bbc1f452958846122c232846106220c541668d531c7a099c84f802901360614806814f252a05041f681d11f6e027c1a4810302f20352982c497091a122c82d92d3030a3f5442a8f7b02aa48ca54dc46305563574323890b11c21fc426e8499091a4be454d8e6320563c4297cc495091a3b2481590549537137415584631aba191c48588e10fe24be4482893710ba1234180848b15364b4c3a881b5260a108c8158311189a0b341e191a0a60f1194230902b1d06053c919814107da074473a809f0692040c06c53059d2a49f67ea815924f94be624b848d20b640ac7674a9b89ba4be454d4d5d89ba125c24c8495091a122c39f9305090a4c1c7a48f4f0a623572983d3050e7e1374983932b892a123488b531d829e401a983c4850556125c2468301091614c495f85710ad6416c0a4817908463edc80680a10986125c2469307262a38f2983c48b258e354c0c282cd24660c44983881aa62b042c8dd530589ba4c1439f8495091a445c54dc53115354c1624c848d1e961254246911725f312347658497091a122c98292d3030a1234155846508c6118403987f111c2242c43088810c8a17a42f990572012426c211816525220c4418a8fb3059a097497c53058556122c232846308c2416c211816520561fc4470890b10c222043228311062a17a42f982cd04ba427c04d8185201a4a447db92f9805607f47e952f7a60222ba979c17d00f94bc64828937115d4b761668310a57f4b4c0da92f8a54f2edc16582f90c6607f414f91510d21202649b8808a507040c0f74383870610ea3f0c3150fc2249442f5091a1f2127479f4f3d88ca15c42b58149098648a403b48c78182202e492880a906b206c49a888c901b24b446346a983fa08e2277c4490c6a120226ec6a90e7e122c27784dd21d24a0c1558747101a4ce4872849d1e72400c87293390e7e42440c290450846127479c848509164bc47fc82f91aa6389c94a8fa302f24bdc2d08d55106a2384430831504ce3cf294ac10b24664a4e0e8924f903624d441650918916439424e8f3925be) (ReplayFast.packedGroup 6 0x444c0ae900c81d31a1c03a84dd092e1254246848b08ca118c23080e9030a06bc88d9119200e400c20c910d0e96191c985890281d31a1c03a84dd092e1234245809b05f2122c04b809b059a011c02492c108c611848928d811b0a444c155874b0c8e241448489371226217446a854f0b420bd41c69303027207ba03ac68709ba1254246835301d206140d7900708323b240ac830108ca118403a92ff0fd112ee319829a81d313743438353092a123424592c701d213bc25d8dc302b237d2277c7f302b205c480244bb897613bc7648159200d13be431848b0b8214c4969859b25524cbc40d84ee90c73b340ac900a9037106424584630e8e191c955890d1036218644288629037313420c830106220c54166825d04ce0274751800b002a0124023838d22a23a0c513815504660d4473a44ef9da2056480744bb87ba109420c84ef09761fcc955817122211fce763815d1d0513be76492ab223112ee24592d31da24aac89340e989161a1c96384dd091a0d4c20c849508ca118c0748dc31c6e38ec25d92811c6912ee24592c708ca118c9698e3f0e8e49fa074c4dd0d0e03a4277848d06a6106424584650fe63b3403a87f111c221844408311059a027400a84bb25991fce26e868701d213bc24683530832122c23184bb103513be2468495222e12341a98419091611942e0853125a613bc76680750fe21fcc470888510c2220444b8311062a0b3412e8267013a42740058015259a1cfc2278f3d0bd23f4a277c48d0832122c23184ef1037191c4828909126e244c42e887f06220b34975809c89df00dc24684190916119439f87471da201d43f887eb11c224dc43088810fbe3cf48ca8053062245d42f4825d059a428404e800b002a3f4a074c4dd0d0e0d4c246841909164b1c07484bb223e137424692ab1d9512ee24684bb0e96447a25dc48d221d03a62128495091a122c0748e3725a638fa20cc2ab260903a620c841f084a105c24a848d08ca12ec7649119223a4aac2e6807507921fa43f58935126e206c3ef9007091a12546b68d69006e070c24c846508c203a40a282630142013c6278fb0897700dc20c841f084a070c24c8495091a122c232846125a6449c7688d8b1b0e4aac03a83c90fd21fac49a893710361f7c029826301d2403a1a9c497091a3b3c1a9815920190d4e231848d092e44941558ecf0916125488d81af258e38f403987f111c2242c32285e90fd624dc3ef87e9126a206c440886125561d1c89484652502444c96d87730eee14c42e085970e7e36146c08d5d06220c54166825d04ce027484f800b002a012402382391fa60e341a9856b09de12ec3654d5d892a125c246911b0b8200dc6bf8d83038612642328461082e107c1e48419201a03a40a282630142013c7db8c4f820605d40f54c1d820602f254dc5bd25e9289e165891d85f221a6319928e90ab2474358468789ba125c24c8495091a122c23184610d0e2154886911b22323d2482a874b02d20aac2118647120624144848935126e244c40d882f10ba21fc46a83e90aa2313c0c28495091a12644348f4890ab137442a848d223d215642a868709ba125c24c848d08c611841558a270846357454d8f471e9e1d2c0b486471206242449a8913103621fc46a83ed07d215442a78349098616cc7a88775183931ee05c81d0983b0ee424b8499091a3d3c63d8185091611942308f01028248cc04f8eef004e18cc06d927d01e210440db4a9b891a40ac6ae818508460aac246848b08c6118494a91ef0c8e240c4828909126a24dc489881b105e217443f88d507d24adc2a8886988460fb41f48497093212342458311062a074416680b91aa621a460e8a9b1be921a61c883f704860ce4084826710d14ade1dc842305f218cc14d8d53057a38d484b92a784ce0c5294ac4230556125c246846508c61184889900d0e96191c4818905121224d449b8913103620bc43f88d5265605041f68551004e027c1a484c301b6040c0e84d5d88460aac24b8499091a122c23184612056357463d8f471e9e1d2c3238905121224dc489885d10fe23541f4854f077216842d98f510eea166c23f92dd24fb1a5414f820103fe1852815c14f02d240126aec48b08460aac24b848d08c640ac6ae848d23df1d2c887502b89164b1c21182ab08c6444c71e874b0c8e241448489371226217443f8311062a0fa416682670772027484f8015256d35763238909122621fc6ae4e03802a08da513c2ab0d0e137424b8499091a122c232846308c2414c788905b0e96191c48189351036289c0c28fd502ba380a6aec3e9189f0ee4597c2f90c664a92513c4dd091a122c24c8f11092e4b7c82d48558d0e137424c848d08ca118c42a8e631e8e4a047a6485589ba123424c868710aa108c24b848b252a13742468687093221545978423092e118c23082ab144e06140bf8c4f0e96191c48189051212242c49a89371226238440d882f10fe23543f892d1260d313e6b28d611d8e35748024a2789ba123424b8687144e122c96f4b2f82ca05a47634a2788ca118c88992811d9d2156232846320b2414c9408e948d0f137424c8495091a122c23186870b4221545138b2f223a44647a490550e8e10941558647120a242449b8913105e217443f92bf030a4c740ea4b2f8b7a1a1a513c5c90d0d21562d08499091a0c0462785bf0882)))) (q (q (ReplayFast.packedGroup 6 0x1f2c3e4872d0f0d4ef620787390f0d4eee2fb88db10e54ee623684790cc14ede47e883aa76b025c023838ca767189c34c8660a6b3127c9ac53b1904211aa9d7c0370faa225c22653ada65611329d5c7330cc94ea6012804104f64e9e09b805ca74b128c2cd53a385ce470a9d0c52b273f22ac4128140a73b149c0a2539b8a421532092c13502494e6640d86b50d821ccc3018664a72f22440385395a2e608342275393859a470a9c8c40b1035037601380dca71f00a4161807aa71b1dd42ca538b9d2e18c29c4c0a102ae05029c3c73b07854e161c6938381ee03ec00f5381a2be02229bfc8210ff602229bec0a102814dee3fb8088a6f31bbc26f537785724db4007807aa2ab17ac8aa53758996207c8ae91ad119e4d0c31d85508c7f132c31f863d26e7154446a9342a6e320d49a1536f8026017a9b6c2b925294dae141805ca6d31d14323536785320a6c0f983b90fa2207c0a25283882e4a0a9b2d32b089d03a625080e8a6c711b403e5361826e01929aec02926b94d7e971805ca6bb0af403d535b857201ea9acc03122f14d5e21c81eea6ab215447c53538d2a16649a8c60909c211729a7c52702854d360b68076a697191c9a4c4670a9d4d1e0078298a68b068443a534389961142998c02b26614d06293883ca67b20e44a2532f8a4e4c160508144a5a7009413d805ca52310bc9824a278256289a945c52b245d48d60188088825b0ab4039411f823e04b41c6522b85de129404d51ef806245c28eec479053145560fc883aa2970b5c8b15049833e23cc4a5c0030111250630e82d70ced24ee2e085310942166a49bc27704fe0e3249ac0310fd2457c8b8492d83f221ca318c6bd0c612496034922a924701b494849218e0e452a48fc48d09592466250928a921f128499748f380da48d2113c6fd044d184637e86108c1f1bf430743bf86760efa273c6ff09cd23c637f91548e231be4388470d8df21c32387c6f90e1d1dbe37d876e8ee31bec3b8476d8df61db20a3c06d028d04fe036813e828b01b40a2414380da050a0a0c06d02810236035808c869f0ce41a7408f80d6023a044c06b011101c6034807080ef01a403b48eb911647ba470c4a52091222e24691dc910b128496948039116200a3e7c88b0f9d2166445885890a7222c429482b911620aa40cc88b103120e64968838807f24b401f47d5910a1f52441c885110521264428848904b2214412480f910a203a3ffc8850ffd21be49b886e801324dc0044841926e21023edc8eb0fb5232e47588ca917f23ac45f41f9923207e246dc91911e5215649d8854900324ec40048a9927623c2054c9410151209e4a08826914f23844a5488191c222023e8c9250fa12276492889c907b24d441e47cd926a1f32452c935121d228e49a88da8d63248c35848a192421ac2439c91f0d6111ae453846a90e32294235486f914611aa436c8a908d520f6450846a86df21cc1b7483b90e20dba41cc86f06dd2016436836e83f320ec0fc4803907a07e2400c83903f102a640080a88fb7200c05447cf900a02a201fc7db007d00263e780088fab1f5400447d18fa200223e6c7cd0011458e24c806b22c509463828250a38b1c0c8e2520f8f5a483a145c70505151dfe381877e8f0f1c0c3c347818e061e02260c44709811e16381878481630d1c058435d86820d7230ac7050c29186638286188c271c1430945e78892179a276c70709d94a062529280a3870afc8e14913898615b246fc91311bd48be0348153014248bc03b5339856e46f2998c38d025a0d4406a532b911e1f7a993c2b7046d49f629a927ca63b009494d531588da11dc2b6530b85d60e3248ac8e112294c2615b82e703fa0a5c8de84790c6e0f0c04d525f894614c42e0925ea52f129494b5307829204dc0f8530588664b8a981c02b046d022e01e806b0fbe1fdc44d805100a60224045845701ce0ff497fc24325b14be615985f323294bd6399829ca5c7010c97152ed890a05dc975c2b901014b8e022838ca5b7187433b52d980a601441ce9168a5a3128429885c10b2d47268e4826ca59b46bc32252bf890a05dc95bc02100f94aae26184e10206172c28a406780ce12b23f3c8850fcd4aa627081030a29019e45787eb00e10196032800b00cd4a5631982e9053145ae3a5854e847b0dbc358916b10d908d611e800f04694a0602482fb013149fe1d280d4a4fb14cc3655151a2a241228f7d339092a125c88d51a3a5c6468c74a487586de222c43a51e78f8e4c9c3e4481d926e20728a7c2bd259d44a600c80daa05718d49985003871a0124178809c9faf0764468d1e711a13f4e3ef87eb926e1faa79ec44709013a5e1a191509d0b27444ee879113b139f623084cb0aa2113446ac8d51226224a71fc7370f05362e3a586469b0f132c7e44d7f852212026b6d1990621357617a838c989f0104513c02300b90f0e1a1840d078524164828165029e05a4742490b85f2453a482c90502e2057473e49059d2e05647eb487f8a7213ec2ca46318d8218c430a869490c716cc2a7481b86860f0a26ec4230621119631b86ca80eb137403a84648fe705cc09781e88d0f10941f44465891a12647a54419857a0d4e0fe829c81d34b4c96c40758d0e137424b8495091a122c03a80e906a606bc88d900720060574886435389161374246868700ea4b0424b80e925be) (q (ReplayFast.packedGroup 6 0x55ae38e876caad31e8c2098683238947c6369811723e21c32ab3c6ed0e66206c1b9840b23860d6aab2c0b9022d161624784a924421612ab1c63b10795586231955f916212b2aaec493095a54548b8555b8c4e198a988c521262153d6035819f0a5653d404454738fda1fac8d6918d28e6113aaacc53109421202aabc91f2a2a458aaaac2e70c66129494b922b09020054aa9d38725915546457891eaa9f227448f554d856e07f423f8535237a0a74172881aaa970b0c0414787882a1e1aaa4c5af095150962609424aa8f1724a835545a6aa183aaa1c03d0111550630d873f0cc554fe44c91fd29a954f62b685750a3e1cfca9dc83d1206191a8cfc029233d1a063408595082a1e02a9cc10928e15486a908236a8e700dc3ef889b00a2014c22c839d28e5535601b852129a92136136884d0bed072e01b94810fbe226c457805108ae12ac08485ab039601c449287ed28e246b436e844eaa6f06bc0f753dfa7be17da454c47f0cc12136454884caa6b11fc2b655338b7e4e32a98c02702f2020aa97c1490a9d54b626884d7284d54aea9492472a1954a60b38070aa4f542c255552582ee511aa91c139024e0e329c6c4a127194e069c087dcaa4307cc00454258cce19843979424aa3f1f443f6551d894606bc04b551b887207c2a8cc4390669545e9c088acaa2b1ffc45b5513907a22b2a88c8ad22be48d29bdc0a126f5543e0c48088aa1b16c4255484990922432a85c7e7116d542601b9480aa0f1d642b5489d913a22c2a82d24700e1540e45a84aca2b345640395501a48e01caa7fc52710dd4e8605093a0a9fb06bc91553a5835e4e92a7dd22b05de495c2198279065553e68af885aa9ef457ca6b54f58ffe22aa117c6f1045d5036319940ca9e702ac1c654f1800a014aa77d3b1028953b62f494eb8e7e1992a74c7331035539e15394e6a7af121c9eb54e78c3a5374a554215a2fa0852a72c01f018e08eaa70c2b929c14c2e98594e38366025aa70c2e700fe0264239801505314d968ba85f326c9537e2ef86caa96714e4a5954dd8b3a21b2a6dc5f308a1536631d886ea9af00f424c8088a5674acc22654d58a4a148c22b805101ce1134227845708b213242ea916ca9a7477c28b4a9b8a6205e454d422f845e0d6aa68d2c70822354aa67c4a3036a4b1aa66c2d70119532e082823ca98b531422654c9804252b28bcc49f22f1531e26593c7298b23549cd54c3872a1c32a60c185028152fe44988970eca1f9ca5ec0bf00060142a5dc4c3089952e60509486881f1ce42078780a96f23a4450532b8062514499593c6a96b0b1c03f546b832a169ca35446ba31e11aaa59c637090152c601894510fbe1f7440e915f28cd52be0c49234a95b0ae403f537b80da00f40c4800926f552ae2f99458a95316f42b554a789061982a52c1b5013545be020916ea94704ec094838ca6471d4ca139322a94314c48c4549f893620f2985c09726160262a4ed18f0a99526e1d3835ca327464c03b5499901e2362a4bc1851aba0272a4ac2fb05fa0e329ffc1fd27fd524e0c681d4a92304c4a47c04125a535761788d5ca91b06cc0da838ca6171044985548b804a01048b3539b8b4e4e6aa44c7eb00e14cee166933b03a14c3e081930ea90f0634a42c52b0281520e2e4856aa903057c9f49450826704cc987547f88b2116c24a84e6a8fb011c024838ca8f714b42979479899e51de45f88a0a8eb12cc2ea84cf0bee236e46d88bca8e709148e48226a8e312cc27384cf24062312a37c875119a139c47885230a99493e92781d2a8db149c0c4937f028151aea3181d328d320cc3fd5463893a518aa33c18924660222a32c0a1017d518e0ca8088a8c3008c09880d6a8bf13a4260545d807a12640c4814d28b702248b08070a8b31874322532783fa4c9aa2bd1ff046551560188050a8a7464c038545182160142a27c299053a5136126840b05fd51262439448a897121c1648029010551261608082a88f121c1638080a88b01c43b287eea887202c40f5441854a01caa1fc2010bcd50f60cf922ea85350a48b1543b85c60a62a1cc49d033e0232a1bc0d50de6035aa1ac733078550ce0d784a3258d50c6252928124ae4b1aa17c04124c71294931542d89b20362a15c13725a550a63fb87eb00e5509e31594258c521b2aa05c4832815508e06a80d70de60d6aa10c6f106c1507e15d9294a83b02840a988f2a8374a54a0cc2010c05505e11982370bf60d72a0ac69d0eb2198aa09c459059a182434754118ab21992a07c01500b9037e06f8212a81b0be414f540b8cc219943ac86a4a8134764347540784ba014aa02c2bb0cc14f7624e93dca7cb4f948b95303a6060d72a01d15f2726458aa00c4592446458a9d6d3ad00a1037e1a480d981be003406c53ff857e08da9fec53510354fee152826724814fe631682bb05314fde09c81f0a7eb1d4c36553f385f2470a9f8c5d5048a183c36e93ef91f222a42fb53ed8906197479ec75b0ea649f479e86caa7d7054c9be53e99fa601c29f3c2a522ea4f967e98072a7c705b42658924a7c3223c8fe9395a72a01ca9efc81911e94f760cf8088a7b70afc33053d9890e00849ebc2c100fd4f560c293d3894a4b1a9e8c4cb017d4f3e3f58076a79b24dc02e53cb89064f263ac865ca78f132c22653c5874a0d729e1c73f0cb94f063f48076a77f) (ReplayFast.packedGroup 6 0x124c8f7808d1be6067c715560986223ccaaf0c2cd02ea578493e55d3ab865714174829302ee11fcb07829d059615740ba96032ba65822b07c345040249f2b04c1fd004a08e2b01d1eb06ba0ea493255d384fa097423b847b08e211fc29a829302ea05dc8a880252b8607f414e82a10ab6571417b82e9059a15740a485312c061b1ca1f92e30d1219fc00f87c7013e105cae985312c1e01dc3f892612c121fa48af87f124c20c2c8b190bcac1f583c7b880770fd245744798ef4ac1f147cb0780770fd2457c78291631ff9583e03b943d0fe24984b04c30b1e65580e299853108f649f41bf927309da016428a55c5ac125722ae1c5352aab0f0cab681eea2a30be404c955500160054020804905324b241a18e971036454434a83730d2e47641658615051208e435b835c852714d423b829305f25824ae295c30eb2530c9c396032b91583641087ef00ed582623f84770e0a1c0c34a55e3abc60ad4b02c2a9055e420aaf1ce711d530aac1518ea8852707a4298847b2bc65824b02840d05264e0c0e0560b81ee007ab02d6092bc607a4b0280fb8a6211ecafc81c1071603ec07b95c9051a007ab04c1e90a6211fc9c3829d05360d1410082f703820e2cb0455e383d211fc00795e3270e0a72affcea70be63b82af1d5e32bfe07a4298800f2c0207041c5837f08fe4e1c9648689287e582693e96058eae135c2b755e38a6207a4007960103820e2c1bf960324fa177c23b85e9054211fcb02868f059a58243ac82c10ade130caf1560984621112b02c2312c0957fe29881e9001e58040e0838b06fe11fc23b95ff0462580c93e85df0d16581634b8444ac071d5c377856eabff07a4298800f2c02070407e95ff2c061564b0256079d0e574c0508e78ac0b07c43d88516ac0715bc3e0850515115806208840d259157fe00781e90a6211fc9c392c903e20bdc33f87b5038250fc2b7837f0716135c93e55fd8af223c2afdc71911c957e61c284112b9157de249808c811f00f424c808eabeb124c25655dda49a12b2ac0d5810959530e23f84710d2e197236ac6d5298539c673f8e5f1ce20284aee55e388a2223444b915f112201ccaf191631d7d574e73c8e871cce574c76d55f3a4621132af8cff91d723e8c872943d1e7157be23f84772bdb1c14381868aabd700c402955e988fe11c4041800f0539579e0ac8076abcb57941888f3321aa3e74a1e8eb4abcb217442d87eb22be578c8b1943921f1578e0398e66abc314c4aefccc519063664aea8ca2abbb3accae98e70abb70c4403a9503a4c2540aaeccffd2012555c78255d788fe11dc3d487bb0d15575605095d382aa5732ae8c31129f2458aae7d15f22c55736a1c95cba2b623caae4d2c920560d1493e54f38056036406b834129e5018e9718062ab8f00340058100ab8b14d4238847b08ee0be4aaa95c3270e4684964800f2575570e0f5956d165d570630e84911079265e4cb909aab7f0ab432355b7830a165aad8c94b028156260ad8527028153663f5957e932f536481995b72b6242944cb95892155265e4cb8f8d2b6242940b789971f1a56c485284cb0a42168cadb9582ab5f05b4ac591910a995366ad785b129b156be4cb8f8d2b6e56bc85295bbaa1a22bc44793c6ab5f56dc4cb8f8d090a3a9c9249258ab0715348c788b3095d265eadb8997215656ec0a484ad115e1fac98080711d4e121c24290b1214a3f94ac1874b0a4e153a4cbc99729b356c48524997ab5e560c29088af0fd64c04adf90330fd657044cb815d1fc9265e98087eb00e2153c7538487216211143a290b50b9e2d544cb94d8ab8305240b980711d4d56fe0b495290a9e3a9c243874b216156f6290848f10dd56eead890a52b5e22bc98087eb2b0656ec753848721621114ac490331fca01b4293815110de153c3a2863b216a170c5aa5589ab5e22b48af95832b1206140d78f25011200f484755bbab624294abf8fe4ab73426cadbc48d211d56d63f687eb235a22bc22684ab098656ce2d0856eab63121475380692136563c847848d00cd15d601e84588adf15bc2388574ab5f560c25554b1829652c2ad6c14d055a01daad5c473053d56a607d80f100bd569e02f8061049a528aad2c0212969568e3b48588a4e349c403b55a1807a115aacfd32f01820f342a853898a4e4e22acec2c12b3718b414e559991aa1542acbc82511b1565622688d50a99564e0958023085e10cca1192e301564f32ac8c48723654bfe01891ef0112014c02883fd01ca0c0c97f558f82b23f92ac4d589214a1214241909b1d4e42c425588af0fd6563615a8072ab1705b403855899fca562445784ab21355626293806d08e21fac980886f2afe3a9c24390b10c3a42cc48c90b50e8a561e0ae854eab0711c42d185b10b5e42ac81990b5095a22bc45687eb103a223c8af958712323f94859806d0a4e55fc41e8ea70c3a560aac3c185035e3c947f280890a4e000c22685470281561601b8456ab07121c8585581a49a1132abfc15b00e155f602f806101e224da9b1c02126c6354aabdc6a1145d52d624394b4aaf30d3c8ed8118aaef477c11946678da21c2a32fc65f08e6199a30cc67f0c3155d640c88ec84a7007c939825307191cc6397873109011db61ff876c85fb0bf40d6809a83a7064408281d2aae712140bb856caae318cc99c556f8daa1c3aab6c4031035))) (q (ReplayFast.packedGroup 6 0x47f43f48899006e125c02892a908ad0d4e15f8352ac3f187431293baa9c325143b75413807a457c44c941322e14d1e173934700fe002c00791dd01314d1e173846d08e64d1ca7053998572121c316807f001e0a6414e82e5273158762118314ac37149c0a88140ac3305a42d3852122d5585e0b28076ab4f354ca6895a6ac2b17543109355243d568644c915f007a568404484e12b6d584e01892ff041a014a326c48308fe19342b95611806e1162489c1491225583e04b81ef008e012493b5609912a167432153978a9e4e5c46c5607a45a01c2a83c5310b7e541ab02c5312a8f120caa355658726559208ec0ed11e1045608e83650229580e1c38288ab8b0af4ae255f9891a29baaf8c03109261fa43f6915f23fa45c4044805300a203941fe8243073a474aaf4c1592091579601884932a4f549c02845139242144aaf1c03700a1578601a91d4abbf125c22b55d98032003c06d5129805644a411d55d784da57268f6870eab8b07f411d55638966133a435c26310d5530e0a68070a79f0eb421f53ad841a083c1f65265892212b2433c867069d47c62e59572a36f00ac06d801904710f1e1e38a669d6f1264ad04ea9892612aa738c19f2469346e0b58070982700a4597c2bd00fd2a061578076947f12140bb808091131b4c38648579e4a17cc7af46a9858a556a1dac0312702014a0dec341068e06f2149d60d028907b61498ea881f3581475b40dd8af651c2016c0f9005a1d5c1da855d01ba07b21dac531270e57e4ae282f90769037601680dd01f211fc23b84370f4a1ed4af78691024e4c722efce970d21156e42b888881f713b407d43b581e2070207dc45f0a2500b606e83b501f214d423895e1147e156c01695f12bd20a8416080fb082e01f400792c9059a0bcc09392771aea576c69740fb876a28fc29a95f124ca135cae2402d982628fc1da95e101ba03e429a84712be21aa42188b2f0d2e570c15f85df2bde1bbcae4960f05e603ec98e8a81023e00b2597c0f9076a578429a95f1147e468459780d10de6580a597c3b50a6a57c4af091a105e603e4354847703be105c2988a3f1826037428f847f09b2049c93b86bf237246841668b2f2bb257941508e712bc5304e09c80f898133cfc0cf8ffc90b321644804a3f8ade05dc51f4b739d2e1a52540c47b01df03cc077801e947f0ed407c85350ade5784af881e10d531f2c93286972341037635d8343068a11fc14e86c722a21aec1a195c505d20df407c80dd026e46da300c49322e103761a186bb2b8a0be416683410a620374354802b2bbd037629880f9068a11fc1a1829d0d76571417485df05f204dc166847b01ba00bc93982cb004e577a284cc6d0062304a06ec0f9068a11fc1a1829d0d76571417485df0a620dfc1bd82f903820b3408185090c024eb426182cb02ee577c1a0834701b90ed607c812f07691806aae8c088a1335e460d8c771ad632ec67e8d1b04ce067c2f98b72876b1c0438980f9076a11fc23b81270a2213fc28491f124fa0d7498e902b1d2e1a443d780f9026e14d4815881b070211fc23b8e970d221a6c8db81c30f1215bc0ed81e114ba28fc5238a7514d22a041cb8243060e0ce437f80ed0c014c7617982f7071947c638983430a62571417c82cd2bbd45462fe82bf0c05177e3ac94c285270ab4b0240fb85e60bdc09240f98bbe575c07d8535052605d40bb855d0ab60c0435d86b30e26145c28e95f123420bcc9329277086e03fc07c845f22a211141ac86f4a2a311ec98e45df81f61c4c2ef5049a2ba457c24e90489ce307f48de823b046a0bcc012828894df1fac45784ac8bbf29bcaeb80fb0d761acc23b847b08e211fc29a829302ea05dc8a8855d0ab60524298851f0dea5784af8834923420b3417b92651ce2105c21b806906b207f414e82a1044a08b4038935f0fe21fa4440915f23e2177c7988f3507da123cab191948bbf124c8f78e1f0bbe37c28f8cf2d218a177c7f64a6fabae03ec23b847b08e211fc29a829302ea05dc8a8855d029214c437195e12be246841668e7114de3cb48628fed21920ad42ef4a6f8a6211dc23d847108fe14d4149817502ee45442ae80fb0dc65784aeb95f123420b3473893cf0de217a42ad81490a3e070c3c48f9d14de1a0c8f84a6f80e21fac45787e922ba1fc42ce95f51dfa3cc479a82b501424fac0a2848f0c960f34257857d14dd57c674b956d0f89578621c869b0f95575e07d847708f611c423f8535052605d40bb91510aba1a5ca6185e90de21b8c2fd87cb03ba05dc0ba81490a62514caeb51f194d6286c5488a4315460e4c05c80e523e1575e7338ea71d0e39e476d819f069a28eaae1c6972ab54f3e0ee83c324ca468207dc47708f611c423f8535052605d40bb91510ab6570cae28231279e03eaae9c843103d45f68be8218a79f15740ba8177029214c4166960729861a262f494528cff0d3410b45dfa8724f3c3fb42318e0e08a6380851681f711dc23d847108fe14d4149817502ee4544ae1960f053a571417482cb0cfe08c407d81ef04520bdc2ad85330a6210dc2fe86c70bbe575c9af86889be703e400f468988be248428d467fab865714174829302ee11fcb07829d054215740ba82cd08ee11ec238853522a20524ae995e1287e1a2433f87c7082e14c4b0385310a3e01dc3f887e924c2457cb0491632be2) (q (ReplayFast.packedGroup 6 0xcfc19d8069199e059403887e922ba32d40a2846100cd5b9e6b096e719715c266c696e719855c1e3f59700adc71134681d24d0961323eb7396e3191d289e51396e719620a94a2087f10fd6211c457926f2c66302ca198cc0944f0cfc19e833900d2340c15294410fe21fa442387cd24de084c0178c2104ba289ab82c62d0cc95c0e238847f0cc95c064579632adff0aa4b6d968500e5351e6a395e6adfb492403856fb894606bc04d56f989460272b7bc46d08f21992b7ac38d276a011c0558475003d5bce378835aadbb1ad43608602a76b495c9da53ab8e0e03f41c64d478c5a0b9c14d8299002a02642368d6f1a8e17a49d596dcadd318b414e83532831506eab8941aadbb0b9c14d83c301295a660b28066ad031da45534d479a8e59f63e8891eac77113cb18d24d2c65579e1f38c808cdf118c3375579856a58c2ab7c3932af153d624e94f4a6f712649bd54678296519aa36c15128d94d060369340aa8746c49cc5531891a5432a1ec52b2879547e2489548a6eb119c9ba463f88ce18faa2fc2b52db951162e3967ca87f0ad4af3402d8b9a00b2054c33f01511f6e19f87da8f9f0cfc3e74803867a200a0fcc33d03f1200619e88008d27101c349532f804a58ea394c3f52d3115d624c857487f70fec3945303872a55ba17ec4a505f94b3629b945e9537121454d529d82ae4cba916d2cd089d350e251929c9a831214a9843538c5a0d4a31ac635287d305e3769252955b11e43314aab955629fc3cc8aac918f1f4425647f9a60608d23e8d24d089d0f9e6a383e700d60cfc19e803d0f9a1f443f487f900e6458c15782cd238632c21f3c159067e0cec03887e922ba051428f813f030a41243f8888100d6547c018803d245a5ba419c8d41182e350c24185c1118e3284095817503d615c420b873f07cd231e19f833b00e21fa48ae81450a3e04fc0c287f111020ce446394450986040c2b5873f07ce105c0f7498d8c5a1704241833b067252842cd8e97131a0d4c4dc817506c21d6cb40522d867e0cec0ac9543031201c4916813eaa87335cb7a9543067e0cecb798070adeb01ac19f833b02a6547c038803d2de71fa48ae813f0312334ab78c5cb0ad9231e19f8339118e01c2b77c40505fd550e19e806b067e00f4004889b0fa21fe43e688ad111a1264b74836b0d56550c2268ea901ba115a910c62d0cc519be29085a30cde58cc9108588addb1694ad156db85525b6ab75c6f10bf95ba66b78d47092601ac19f833d007a1f34a8f888d115a11342a384aaadcf056cabf922d067e0cec9ce551f867e0cf4a8f8070a4234844345569d804a5a72b72c5c10ad95b8e19f83392b16132c0b688c7918e1fb2489c44d122601c2b70c2cd23795b7e249806b067e0cf401884ad0faa22da937c33d067249bab6ec33b067205c43a583eaadb70cec19c816508460f8aa22c33f06725112b6cc48d2c2152ae15394aaadaf14c4a5454c782c6531ab6ac12b25a5459e0129166a69b0b5c8ce5227a44e4d32b69c041243148ce0a59232ada300849ad56cf858228fab66cfd300a95b2e02883fd0486039496c56c9818a007a2abc55709015b1e41c88e70b71529e31694a6ad6b123cb5a56c58062518aa75c5210a9d4c862239320a97b16242eb872589661c94a3c54b9829652e292ec54f0c3653aa407c5b10996042c0b1925d0fce203ca5e546582965192b61c2672c895b06b329162ad7f148424a883cad7b163c3c156bb8c5a0a62b5cc4932a235444a864215842a113ab5bd3c7022d5ad62d584aaad67124ca86549f8a42527ab58c041252d5abe28f92e68c6318c440d469383be4f3a346c69308f21a322cbc4eb0b2d55c61749570a93715ec08e40d18de60344a4d56ad873e1c32b55c3a111115aa61cf8710ad4f03f40e056a58d9e1c32b51c3a32d431bb41ad569f819605eab4ec27b046d5a6e2098784ad331e3cb4bc71d0edd5a560d581b127995a4ea8a9438ad231d4cb1b47298e521dba9f4c03127d2014a354c6990d515a3e1d286f104560d7ab46c039007620e2b45c407087d5a261d4835c9287250c3b8568787521b9c1ad54138932504ab42cf0f0fdd5a0e38c884aa88b511405e56818de615aa438d1ad10e159fe4b4801ea48b0ebc3d49244a43b008c90e567d8eee06c42cd567b8dc60eca471c7ff11c559e604694f9062159de9578310aceb10943a4879eace7059c03b5671861e0e5c188566f85461372b36c2a1259d59ae13382a5062959a605280e50281578601995e0accf0a8cb0e5665859a4c7ab31d35905ae598a738c49d1ce1598ea7c830eacc31b2c97484492ab1597e23e8694965b16d4596565d894606bc960565b874e0d62b2cc6330d29595e239829cacab0ee420c5653892216bc3a4954925ef4bdc2a7565188fa007ab27c131189d544ea8984a8a68f0ae49a3564d8072063c0445381a7020142a7dd28129f5380e0058e02ac97125cb085649804a4c9ab23c493006212b4a858052ac8b247ca859172ac87010413f82772c83495c04a563f874a0d62b1ec1691aa958ee13a81fb046546468c88076ac7309ec19a56378bf617e436556358946025ab19c5a3091e12ba0e5c48d039522a623888a8ac631d2c30e9270ac5f12449e3924d2a9158b619d83f910e958ae12296298baa1842b13c1932469589624884aeac471264ad056218fda) (ReplayFast.packedGroup 6 0x5d120ebca9503ae106c17d805b2b4e2a2425286a08837122c97d888a85f7075c12e80410042017c02584ad116a498417d846d094a01fc350828b0542286c54f830f062a073c37e82490852106c2158a990a02142c27a8a9115462a4cb5580e7124e24c48ea87d70672046453580b31a8b0894b1f42fb895a22bc447918d116a498412e8021008253449638d53059a0c3c150807f132e0084150807f24ea11bcab780f72535075e54a8021008201740eb848b091a123c44594d11a8a4a04a5141d7a12a0104010805d0a0e14340948a95095a22bc91e91ed03ae12943508a990b5616c489541d7a12a0104010805d025204ecb2794d11aa6075c17d51ed8042121403f82a123da11dc252856b0d421cfc54c86470b56187489e51eda9a206ec9634a958946569c54a80750946354c12e82cd0042010425688af116a223c930918d061e0a8403f92752e8a265a54ac4a31aa6538ca67802100820174b27813b0a1a13f4283956903ae111417d848d21e216c48f68a950be63e128f6c4cb2dc50bee25688af111e4634ba68f8c83af01040eb837d05f61a848f6574dab76363c6ae556989461214298807f0ad6165403a82a10e7e55a42568971115e120491e861b0c8d114e229972eae97202c05e574989221234883574180ea12b2229c45320e20084963846d00fe0a840208095059a4f4c251848b2e82097486d84ad255e0c3aba0c6a100425d02229c45320e15d1e2428b2e88a7114c88057458946533ca71956e88a750bc86d86a1091a00842568a89115a114cba0828b153e228c2468185203e44ec8a2874d0b5614acba1c66b0b115d06544804100ba143454c8a4b8b5644ea229c48d095a22d49308041004225c493988af0946533ca718d53059a47b4229825d08460c4a229c445153a25c44b7805d2e82292c09d84fd04b2094c5498a9f013e114c8588207001147b602582032ade01740eb8a4b0a1a144411f8a99154616d41cf826f23da1c42ad3c0210082569c4b09272ae8301746cf94a283af0174a518341068a1aec36385fd0471048601181210156035a0cbc41b032e075405b81d6ae5f5cbc770556f84fa09d41c646db884622dc41b88af10fa20740a7813f07d207441f180a50db655bab9fc42318f50f061c683c10d955cf630e874cae774754425826eae7303c41c64c7b889a058463d83e289bb0aac26e572fae5e3ad2b9bd18d091a5772b9ac01f01563572080c12101560402b97d72f1d355c3607b970cae5b0634b96572f9d7e123425688b52e5e0aac166926109b95cbe75f848d095a22b402080991d0e128c252806d1db65cbc7715561a31a17cc15391ad2ac248b2b99c61d24595c56012827d2e295cc600c8232ae5f14acae0572d829e3552b95c59d295650bc6c253d182a2042c05093d09b170aac6c557299c1e52ac71e572787724d3ab92c14b26f94b2e9658146aa771874a9d488387da191c441890cae4712140bc8d4eae4310ac2d681d4ae3f233cb0c571d869a0fb2b8dc48518255c6603685272a1a5c5eae088acae2b0d4411957138b3a19222c3c18d0a56161a9d8c06d0a564ec4a5c527bac321d2c93d539b82c6132c9cd54a5871a3574a52474d80da1d32b88c5f3054e1912b87c40708755c3620681baab4f010401095a691a305a42d3961911a23552b85c16503a95c2621381d4ae0b01040129272adcf101c198568586820d1411d5407805e501c70155e782ca05c482954e3808e538aa80c45f12c15016238847f0cc51936241865f0c9a1992985d22900ed49be17681ad0129489e9e38835271138c6248848d1c6141be85284cb1f1936360958c4e9ad3489c9e34ccbaa0212b2660c62d280932c6248848d209d32be2c785930a2d048e02381b309d602ac0918100991f168c2d7906e981741840b68f7e955b120c32e847f0ad5289e2368aac931b125cac2493d8fa25ad249cc48f0e9b14ac41e46ad84ba01521f3d48f02760f9a355c5270a42401a1f3c4a300824c2a1f2c52b031a050a1b5c62d05ce0a6a1b4c54f08c212aa1b3c5ab0b6a44c201fc3e7007e3202149cc0b24de32c201fccaf054201cc3f88847131a00fcb7f829324de0afc67d403f995e0a8403987f11102289c1f28caf054201cc3f588af00d20cf419f87e90f9a45743f88881108e289c29d83e706d61ab41b483670d560cec19c86391996070c64783eb07c610943a6893d1272209c66082bf196249bc48f803e9983051409f852b034d323e6658caf054201cc5138483029238cc0ac8cc1091e56d24c6ccaf144e323c15d898c991f32bc6478caf05765c2a647c2bb1a31289e6b495e72dce363465782bf144e323aaf3cd69199732bc1508cca9ad334a415d8cae997306143b38588995f32bcaf34c1980ee5a141f14293867e0cec60c82a9286635a465c81590a560a4ab6dc1fd19694e4613e805c9a8f1cfcb824caf995e17a46a393911a51332e03987f11102332a9c8c44f112e2244692c2a900e5332eb6d8cde995f351cb848caf131a120c15480730fe22204b8283e585520cec19c873f0eb20fac1f28159084a332a65ac29d27220a624c6c33f067632d40ac80710fd2457409f8145030a147c2958d2509462632657cd47195e3464b7fd6ff19ad32be6a3833f06765c2c15480730fe21fa43f5888122ba22bcb6d8caf02b2051423084acae17))))) (q (q (q (ReplayFast.packedGroup 6 0x17a445b8837116247f445a92610052391473d876b08460af40fe8c3d280e097418982cd263611f423994e501051dae1018ca719521dac7d44e7ba28216acb9690249c8b36f4457888f089e17a445b8837116247f401484a3057a07f461e94072d0a08ec12e83a52c8a43cc7d485b12c7a048ca4b4dbd915e223c45891fd089e17a40858c4300a935f6274938c982b1d5c2b54c118b565cb2603c48d006e584402986db84c618d20e9c1d31c0d114e036845283a71b6c7299561180e22bc0e99301247a37746088e110b623002608d561180e22dc41b8a9b1c2616acb968dee980f12b42468e0c83a7558445788b5116e48f440e887d111e498441b844d278e130c708848503a6386430e82ab0c8e301c70994b91bdd0b8621587690f3d074e24284c3182230540428669094a0be4155842302c2587426e82431afa384c2d5819703a60764170810d234935f62988c0725dd349e2598d17a8ee558a36dc6db229e312c9328e549a2737ac6f18d018556318e3a58c5f8c3a191a62ec5e91879312e457888f089e17a445a926105565874621c25d187b00a415e9288986f186c98d4c078a621cfca544c0185561d2c53fc169269521ae24281790ae51b6e8a78e5924ca22d493088af111e1244014844f0bd2108c15e81fd046e0974189886b059a37a498d8d410c36391436d806d1bf921ae9e3971b1c891bde05a87cc8db721bc2938dfc8c6b17549f7860e8127075c0498379070a1bdc3808703180e30f462e8c431802312c48f848d2c8a22bc45a88ad116209ac4479261113247f4226844f2b0a578c36e80e70876108c26e8a7f14f60ffc435409381263ad2260c48d115e22b4458888f113247f4226844f2c22561402986dd048a12ccb0a409381263b84ab08ea6878323f449740939d36024c77086db059a3b8c93288b524c21372049cd010db63b8468988af116a22b445888b7247a21f44479261113247f441b844d089e1b742f485eb03fa317c30e80930136025423b84790026002c01780470092501c14f945100a60a841dc825d0c8e08e41a483c11ce64acc211814907c50f061a1849109865844ac28c370c1213841a883570c6a13041e040938c3a07f422785e9113206146318013001600bc02380490126501ca2880530542097432382390682345c73992b306a2108c0a494a503aa16ac75e4d1783fa113c2f4805304ba08e41a084910bd6113436e88992c2230dc1a8838d2e1e105421184dd0ce229fa631c1850c3a07f422785eb089a1b7404c847508f2128c8de829f05420ee4b868647003e00ac61b973f1ce530de24880372c8a5844ac295e328a209ac13186fd0966042461b84dd0e820b5411e4c5f83fa344c457888f089e17a422686dd116247f4456889918c6317c761848d006e5914b0895852bc65144668825d04c6089c25981091cf623fcb0a802b119608dc27382a124f5344e48f92651d8534060eb8dc699e701b449c46db8db63a6a677c5eb0bde247c2469645115e22b491e888f10de2264323844d096a1c84b088c7b90aa23e411346db85f2075c94084a50cd2026404d80130016005400b802f008e4b3cb0092c905420d0c9c38075071a4b9c2568489115e22c429d888f23fa1b6c668844d28a20144261930f1ce51b6e45b8837115e223c43e83b9030a080c2118c7b0db636f2673c8af111e57fc227476ba4ca22bc447844f089a1b7445891fd115a226445a89150922578cb0895850c1618342fb8111021212cc47788f510ea587c8e387d905aa19dc3b584e699a3247cb2288af115a22c4131888f113247f4226844f2c225614a2886dd243e558c666c8bf11fd075e0eb8ccd18a235f468f8ce71a024634b958894999b075c38187072cb200846668d3319a2345c24692fb1a6e18746738cf3231a17cc8d6922d11620a84b5a84a900fe349c2d0846d08e21652673c0210d7a5d3a666c0210d7a339c97d8d1319de187417d974f1999344e67392fb0d7a5d44ba3846309220bec6895747895a22d49309747070a0e2c0208d53012a128c0dd575180425d3e15e807f08da11cc96383c30831339e97d8ce7070a0de421d84230d4229e2ba2c7d9124d5cbe3b187c2acb3316c0eb52fb894a1c0c38282f92cb1075e0eb90c703ae5cbc97d9744ae9b416cab4902ca5f750bc94d841b8042010415e81fd00fe4a7c236846f29a24b1c6a9801f01ee106a94dd1212ad2426a20dc02108364bec94d805cae8f0b3426e574583ae3b2ab97c1d7223d114e29395c083af5cbc0eb8452ac175c5c25455698c3a0bea535c8950b3a192a0ebc1d714d6582a9d0c06d27414e7e050939ea4eb17cc10a4a6baad249d40208021027604a417a8a6aaad3075cab4960b888a50bc3508a9d2b4f17cc81955698082008402e827d04ea49d417a841b057a07f403f846d08de582c96354cf8b464b9297dc24d004209f420d529b874e4af293acd5308f24c6a8f6c5f32e6529ae178841b871a0af420d42fb8be60a9c91641d783ae0bec53590bd891a123c85e4a6b83ae0bec5359095888a2a4454aca9d152750bc3504a918be64202535c42914d622bc98090d52c32433a535c4a92d6a16c4866442980425d1a17dc2fb0276128c6a994e31a56357217dc4a31aa60bec248848d05f2430217dc0410042017425688af111e463417d441ba4ea01fa17dd0811a56) (ReplayFast.packedGroup 6 0x64421182ab004e5c8c1fc886510d6040c802961902d21d2ca6288d711a6130c44091ad07da113c1a485e92bb24bea435c42300a200dc87185a72c3205a47eb486588460aac0c688d1229e444c30e849b245a1d342f4885b24d230f21fcc2ab221a009c8a782bd03fa446c30e886b245a17a411d43e988460634295814f1cf6040c06c80d70692027c0a0882322ba220441683ed1aaa1cfcad941919c7220ac41892ef213620c4b8d8c4303221f7c9809619221d0646621842310620aac9778fd5192e326c7d785a72c3205a43a588d711b25314440883709920fb41f4963d03b20fe40c88111069e2194af0923b23a93f5662194c7221d39ee0c6805103a2000c417881d290d310e886927b1f6120c688c8c43213a099c73d91112016169c0c6972d105e20c440e91fd2532586a73dcfd51f6a009c13384d902f2402c0c6852b0846053c73d87df0fc6207441981412527074404f93329cf701540298103000a000c73d95d3290d3f56133810b00aa1f7c404884105460d340b082131897001c05e4c4398863ed4b9191110b4e05a4805972d105e20c440e888f23fa521c22780031895310e085842302c2402c476c18d252652e2415cc43223e38e441592ef205920ae6218e39223e20ac7bd8a9b20a63f54293806d00ea0aac3a5953b229e416a415ccdb19ae15dc95e9053278e132c44a88930b3a463c155874b02de15442a984670a4a148c9b486490b7617bc2f594b6817f4f1c449918f0eca22348ae84cb02ae02842939227253a02fc2a685512cd20fe43a281a70b7620ac47652bdae3640b48c685f3054e099c44a8847069a086295ac14f03a1310e71c911f25de4ad47ef92b5223e38e4b8d900500523fe401b8c43112a225c44087e700a6097415584230e9605a41f683492579310e7fc8029089e17a415584230e9605a462187df10fa0fb41a495c4988700dc621534b9132535441e52b59c72447c95a92ef21354ad671c911f256a4d2c44a888d1102149c0a8806d00ea0aac211874b107a0fa49f7c61b2ca94d2e3a584230556113c2f4852702a200a403680752a76453c15e81fd187a43ac11d825d006e0d2402983ed10fa1f7a95ace39223e4ad4887533b8c3a125c41e530f8c3a125c4374c439886014a97dc2bd04754ad69778a9b2e364ad47c352efa31a17cc1538267112e08543f394f0a56b042c95988970fce0154133909aa567463484d5289919604728b6c4c9098a45b293dc10b278e132c0b194bea3934f1c44393d09c031efc2204cf9855633b63a5953a99ab10243c2488380a2014c081825d236d21ae1a482ab08461d2c0b4888289a7134c67c41979d96024e0eb8093032e33544358ca989224372435c19719523354700886b19da410c81491a58c3a3de2435c86b205236f6aee918c90d721ac25688af111e4634842907d2e323f6a435c4ad0a6236f445788b1247a223c8fe918d089a4214261861d10d63e0c08595e320f14236866874d1fdd3806654819719aa3802812cf9b0e9a3da2700d71b1b7a12b4457888f089e17a486e88ad187a0974b2290bb08a63faa6dece011c4a36f470e861d1ef25c6c7054f798be60ac49164dbd892216c425488ad08a637c2676ca91127a4352674c227048a04448e44cd59952065c8a78cd5091a42fa66ac4ad115e223c8c6908099a71d443ab9660997314ac2c44ca9832e436a278c56b09e21f020e9c037091a22bc45688b1111e22648fe844d089e58449f88052832f074c65c9561032e40ca0e9c1d3032e32e4654891f24ca453c8274ca9915e48f44478cd3229e335430e8ca91b16411a66accb119d1334e457888f089e17ac2f785e9089a22c48fe88b524c248f403a914f19d218746768cd519a60aac32382bd187a1d046a0825d1ef201540298315061e131c0878107006a0fc411e4ced915e223c654c44f0bd232a2674c8af111e113c2f585ef089a22b444c923d19da33a482784c12c8a5614b0882ab0c8e12cc113874126a933e605692cc9973065c8384c4b80a61dae2f48c42832f065c6d195611a1a065c6d18075189612b20cbc1d30ed6065c65c956119f249548524cf9915e33e42d88c01a60248f46004cf9aac242924f3c45f0d42279a67ac8f123c2089a65cccb924aa44ca65cc8b524c242c4653c2672ccd304625282f911c232e404e4197832e5d02435cd4110d60a849334293a9723f920cbc1d3116e20dc60895610ed6065c67a8293211a16acb968fdc852722bc447844f0bd6113436e88b123fa22b444c8841247a558429d848d194e5614af1861d0dfe558c2598109117251c43a68f8d1a820a8414986470e821f6267ac577115e223c227844d0dba22c48fe88ad113214ec67a848d2b0a54e4af14cf595363e120cbc8af111e113c2f5844d0dba22dc41b88b123fa22d4930923d2ac2042ca2884c72bc601540178033006a33d467c826b1b7a42342d58197100a21543108741256936f6251842302c24cec26e4c118ed6074cba088af116222dc420888f23fa20dc22684c31b7a3044133805500a6040c0028fc91cf735040bc82a101bd30467c78fe718222a6c8564dbd916247f40858dbd00a93916a7882129b7b099c8584cd188e64c6a3b5d74118961daa654cc432c89329e246803719a1130601b84c08ed7074c8a7971b0ed6499492a91388ed736f4457888f089e)) (q (ReplayFast.packedGroup 6 0x30c604b801301aa0e8c0f34c2d8a4e132c0ab854c9523173c986430d86a20362148c09303ae0a4418690db152238c4712861d185a00a47bc8e0a985b4aec6f88e1d08a6223445693c7095258cc6ef85a11c3e04bc0b981af03d12a4604981d70522436c18686a108362a4454ec44515390c36186942f24f63874a178df10a4e453c17c8e0b2df6463470f874b02ba533c449430d9c4634cc6988041026e008495f93d328625b4c02e90d1030a3fd41d583a5244e35947cf4291861a30b48808c311c620a42618d433257e106c6188d132c6622bc456888f231a424c2298fdc9a2743d4ab4908a986343bc95a8ffa985b0c34616942f229e0be493196fb001638ac70692bb231a58c47144c2da85e38ba186c48d061a4bbc9b182919a26002c01480272a3a37dc14893912c6622bc447918d278e3772148cd13004e00a4008800b147e12142e5817705420a4423b93150ae2130c39f844d112a1674323864b0c3a17cc70c4291947e0a840bb8485258202640c281ad05e20a44240851f185a187417d8def1bba01b40aa939e985b172c6168c311bfe38646f59523069a208a6fbce132ad2393a689d2bb247601ec03f814902e611cc9b48df91a264e44b2a8df69a2758cc457923d111e4f1c6894df79c8e37dc6f1861d00da14ac05094ee9bf3393c6fc8e4105564fc29b4c07f08da06bc2e2951d002a4da291dc2a1057a4e44a3b918d0be648eaa3bce191bde4fc6036852719d94e4672395691c214da603f847108e6166c14e873919694d8e25282fd25020be493180150c634b2474b8630a66f1c1c3818598a5f74a0417e84a506820e8c9da52efa8664afca17841b25de4becb1988af247a223c8c68d0121654cce155874b0c954bee97d90152ad23f8297dc48d00da14ac89a94e721494bbe89592bda5324ad430e82fb1fc5106e010841b057a07f435e807f08e632d295ad2990c3a114c4818d8aa53342bc8c685f3054e48ee3a58a6a9047055405081e903e2061420b81411046207c440880b07da030439f84c30add0c3691d830d1ca549ee95d92698016498a186c041026e008495f805d04ba50bc35091331b46407c2d185212c6622bc45a9301111e49849e38fc9083605cc858936300f6057415182cd051e153c59083c9061935960b98d64a477394ca19913a9faf0be4b7d41d783ae3ad2739c87123192a562d784b093cf233440c96b689cb05d406b41d79fae279c017800b00262a5404981d71dc212b445788b12602223c8fe844d00a60144261826b020649a42728ebb0b4614849e38e7301ae1d2ca9744e581262a540eb8ee113ce00bc25688b123fa0144029826b24d248ec27252699d7e12b4457888f089a22c48fe88ad1132070cac2927b24d1279e4f38fd7891a3afa4f3ca950126075c77084ad115e48f47eb926313ce18746c58ed2a527173c35149e7a6023b5c2d185211d161d2cac344e5895a22bc44788b123fa22b444c804b038600dcb22958508b2578c13584e52526187476989e72d7d4a4e2278ed7239b089c8e696b6a47719a425688af111e113c45891fd115a22640e180372c8a561422c95e304d6139411388ff0fae48ea7ebc4ad1fae4a4c77188ad1d76114c7405293895a22bc447844d116247f4456889903865914ac295e324d209ac93dc0e7119a206491dd6b71da53f5e7eb8eda99df00dc67744c19162130467ad1fd22e91306457888f089e113436e88b123fa22b444c80372b0a1164af1805301ce175413593df2d6d075e54a80931dc248ec03a95611d4e12b445891fd115e223c22785e9115a0054a038cf503ae0a842604cf5854212b4457888f089a130c45a8915247a172c2608cf51d7a3b0c25181af0a6218742cd86470ece1cfc33b856b1d2e0b34ad54cf5895a22b444c958509c2497c76d44c18cd21302677ccf500a5130625688af111e113c62c8c551d7e3a1c260806d19dd48ee03a9263247612b40eb88ac999b558c6668226a4d7138422f8514a4d35614af180e711e148ee25688ad113248ec76d4cf5ab0a1164af180e719e948ee92f84e12b0a3afa8e2c48f095a591445788ad04ce223c437889903a6113422785d72b0a1b74271961ea2ff188cb0f4fd7894649aa7eac7a523892a5654a8dc69ac303441ae86ed0add04d6012813527212a566b08a949acb07c428080d8952b3594aff844515293596049813700ea315c6b28c5b0082009402e827d04ea495c04a82f503fa5bd26b2c093026e315c62d8041004a017413e827524ae35942d084a9115e223c76993c71cf139ee202843c9acb06040f44d619dc2358416582ab088a57fc52a451b8e02146a6b0c0931dc201d40cb82ab18b6315c0208137004a017413e827504ba172c92b9431012a07bc1668417061a216c0ebce872e7a3b8a0cbd4331db50646b5080d88127075c0498191032d312e085834d02c2312c8bf486b829e042c1a69336832306448634865889e46bc32441918322415a418c0ab003d20ae30e949e87f3109482e43e9831a4ad20c8ce39105620c4977819107f2426415583e9212e23440c68fde87d3108c01384d902f23f7c1f487df0fc62074419886a87f306440598e39105620c443287df26022074447844d089e17bc2f5972307f258646b28d61200a310e0a7948707ca0ef4053947890d706340a79293290d219671c882b1062) (q (ReplayFast.packedGroup 6 0x1874ac290ea8e0b28fc2e58177054207a43828139024e36046c28d5c8c7f01b40498bf7012234dc0eb92bb05f618fc40f8527104601d40ae874b055654ec84f918d1126463c2a8854f099616843f98fb6904741ec86590b9231a4cec446481fa12e444cab490c28c7f0bec036809317ee34dc0eb81c3010a208c293815d0e9607f49ae82bd02e601fc9b48c1d08e602fc9138d93103e0a7465a857d0c7e4ef43998bc090474aec88742fb8122129496f40919a6e024c5fb81d701223fb417d800b00523f7c8c688950b3a52ac931900c85f74aec8028823201a187417d8fdf195a33c47b64823894a4a0417c863324c6005414f938b0785207e9e3816f1cfa21c2048c093035e061469b8bf703ae01b4048800b0052009c40f92270a4e3e5c9318df0903f2fdc0488027005201b404981af030a34dc0eb92690d46207c8869097222614ac6ca481f8b9628fc1508177090a1c1488d909f0a56208c7db470580da187417d9099093634ca048c093035e061469b8bf703ae4aec3828835244e34c404886a3a18a41ec865849b0d4502462938185244e01b40d78df1236a04bc0b9846d08de11cc03d82a102ba1d2c6fb8091051a007c04f8141103e46b48c690991836427a6fbc07b0542354c04c88eb00260054a9d80d528460a7c71e909f074a0f0c133873315c537c67d88f871f6e365624d94e69a63149c03681af0e9633c460ecf971f623edc1558c1b893654ea41ac06d21864434889852b0c3a126c17d88ab212e20946988cf11f5d1c1669b809317ee075c17c8c1b106a149c0c29227250212940d68099002600546f88705229e548c60e817301ae035426192fb1b2a113260ecf97183a3e1a382c7050e06327434a8473236937c61a08c99025e307e0b980d4983720d40c2922705f2149c94084a5035206b46a980991836307c6f080132a4605cc06b80d52662130c97d8e0f29b636560f888930b4205743a592e4906b4a0495d81ad2186359c6b19523285e38d417c92bb1ac64a046b381af221a12940d481ad0132004c41a8faf02e6035c06a807b2662130c1a482a1212e11342f98d6584ce45f241ac4a50132005495d852b0142453c9649097077246340aa88350289208e0508155069a0504411881f02065d2a69bc1d7223d34d625181af013932b630e93c7235e362a60ed18d054e099c93a888d000e45749654bf783ae3b2a4b7cc2d2b2e4e22260c61d0ce90a4693c864a83af024c0eb84c105211a8e036852b0c3a39ca260d363098225bc351800b0052009ca8e8bf7091e30742d18cad0c3a12a445788ad111e4f1c8124cad9fee42147d08d652319307665684670c3a3fdc86990851f4228fc2e58177231a028415088930eca0d340aa8c1d104532b65fb848f1a6a4234656907c9a6b123c51f84850b9605dc150922d0be63f6c0368d338e9a54f4689c88d297532b6446918c97ef41fc86c8ff1231a17cc30e888d245a114c1508a3f21991a8e4b784c126c64aec3518577091e2fdc656861d2c6622bc456888f08a646349e38fdb204a33c60b9935c995b14842d18ff70e960574459c54f231e22ccb194bf7a1a63fbc30e874d111a4634227907d0bd24d7415e81fd187a05cc03f823b074a11cc1ae86b519691a8e95d896f09824d8c68986a309221874656951f095216845fb8ff108a61d2c481888d0c8e4f1c1508f9b02e601ea5fbc4a3035e5474a7196fb26d24cdc02482f505420af491685f319e234cc84346a39a6a34dc86c84a3035e1714a8e94e32df61d2c0248d5d02722a4435190e10ec216bc5fb4d13a576433486993690c3a0a8415e922d0be641f2656c8af115a223c22993c71fe23da40d785c50fe525be26093632ac225bc0058029004e5474656848f095a22bc456923d103a223c22684c31a264f1c7b384531f21344e689861d0e9a3f8451f85cb02ee0a84933856e9a2742a47c88fe90b9605dc050852b262a4b040aa94c0995b55848578fe309221874932806d115e22b4437888f08a6147c22690a3098647c24b7c4c12ac24d8c689848f095a22b46f885a30a4232b4ae0896f2526259a656c48f095a22bc44793c7089e17a445891fd21664d7415e81fd187a05cc03f929f2d0a501c11d83a5195a36526f8d2bb1be218743a690109be34aec89a4d9588da495c04b4d139b2a37c493284ad1a264a6480e935d0e9605740b98e7d1f9537c66ca88af1be248f444792bd278e4d740b98d011f8d3656ab08d9509224aec256912b1be322c48fe88b524c206bc2e2951d2df64da401782cd0542014494183109b2b4aec89790a9057a4da2260c4c121b5364e9e38d6591aa30b2260c4c1001600a4013951d2276123c25688af116a22c440e888f24c247f422684c31aca361c853917521e5359651f84850b9605dc98a82a10ada025c04c851f030a0b3418782671fce3e3c698c15526f913069b181c31a62123c25688af111e35942d193c709823ffc7d4815d02e628bc9498a2c9acb4aec6ca8d93202601b429591c521e534cea918a909a634d8c6998d312282406c932815d115e223c9e38fc502e655ea698c1af0b8a5474b7d93692e9200bc16682a1095a576c45884171a6134ce95d9139225a49949b488b121e60af48fe9175214d34c60f791fd250d344e0d785c52a3a5bec01782cd2e8222c48fe8051020607bc20b82ab2bb5) (ReplayFast.packedGroup 6 0x9b2048c63f0122431a3a0c4cb0a4249b20d9c5cb09b215ba048c63f21ce37fc0d981c3012234dc09687ed23fa1fa41568069006e45cc8ca95f300a209ac13185ef0bd61d04059807511325844ac284b301ce045c408881311ee471c901860f11e220ac26747419a6e02441568dff232a17ac2f7812d0fda47f48b982632be64d943f4863f10d21d0409687ed23fa00dc02887e911321fc42ce80690c3a4cecadf964b131a150425a87210dfa039c40086f70f9a325ca3d87db1141200619e892c8e830244af9803700a2226431f80691f6e1bdc263810703f2200446488f90c1e51fa1fbc1750add08f612381f88367024469b812d0fda46b48fe87e911321fc42ce8869055a06cc31f8069047a5ca4ba691952be64be42f785eb211233ec67f909f006e263430e8497267656fca4084b326961c84a3c423d8366024469b863f10d238e48738203025a1fb48fe87e911321fc44409261055a00dc8b991952be6014413582630bd217bc2f584c310e602cc44180752dfe0d24b0895850dfa12cc0738cd702ca108c26e83ed07c61d041fb823c99af1fc42ce87e900d2416c08b861d267656fc40887210fb121ce15691950bd617bc09687ed23fa45cc131803700a257cc8d687e911321fc42ce80691b2a5844ac286fd096621cc7db8c970c3a4cecadf934b0e42345a439c12d0fd22264ac284b32c221bf43f691fd006e01443f8859d00d2042c37b8cd720b607e430e933b2b7e1c844394d95892e3f2c085905a9b0b36547d9486990d202446c28d3683d704bc2e581750ade07acb5180d890d334dc048812d1bfe1fa444c84a50c7e0be4319886900ea439c01b8df89bff06cc31f8e3889cb04bc26c84e49bf311643048b728def1bdc0284df79f66445c94590089be324748ca4133805604ca24ac4950e99365687390572a1238e20d9cd37036618fc048942f1be235d46b88d949be318fc69b942f25353656a1988eb055a04dc0208025026a017413a9257012a07f417a96f5222e448430e8fb320121d340a993c09a670534b038d32836718fc0d990569b2710ac0ec47298682036a0d9cd37036615dc048812d0fd218fc394912111d618743a690088e53024431f87290122361609687ed235a18fc959491d8be6426a394c12d0fd24574804814d07ca0ee448e41b3812234dc025863f0366439c88b84a301360b3439482f922411ca609687f1122a49842ce82ad0c3a125ca5586772b7e59c41888675061e1ca4306968304dd06ce0488d370c7e06140d9810302623ecc09687ef1066057c21181d08367024469b863f0366361409687f10b3a1fa415680692242439c6b98d6f0c3a125ca2c933b0bde17ac804814d268251ec4924d85830a04b43f4915d0fe2167403780b302be448488b861d2b7e402439f9389221e24942de8c4f898623160bd856e83670614048812d0fda46b43f4915d0fe2211c156863f118a09746278d75222e35c46b98d6f036606d4804956f029a426c2f994db22ae086400381f70dbe0504ac4947a989f09740c2812d0fd24574156815f1aea445c6b881b3036a4024ab780a1213604fc2f983b922ae07cca0648c5812218fc4628c4f1f6523160c2812d0fd24574873900924665c94296852f1ade35cc0af8669025a1fbc41987e911321fc493082ad124a514c26685eb10aa23e4462842303a204142738315044e115269bc63f223d14a63128529107934ce0a694869a6313acae34d258fd622bcb5a4ca98ede57ec2dc4bf7a33604b25e0c491098118fe048863f21b62f0415a8ca919952f0697c8bc117ed33c62488cca83a722bc45893e103a532b615a8cca98631234a394bf780e61fac457891f217d2a7e1e483108c7f024441180910c7e2fdc54f8e52983b3f240a9901e983718dc14c4bf781222fdcba48c078e0a12b25fbc0910c7e394cb368669040601ccaf987e90fda22648fe91ad089e1b746039100953f42c49f3910094370e8c1c6463f953e286c84a8a9f143618fc0488d2b1a5e04dc0208135285e009402e8275286642f40349257258e025423a82cd217e437486a861d03fa0bd400f96f5013e3e747f9852b1272054c98788ab115a244441284a925b615f40a04a9fa1b6286e31f81370082024450d82ad25f204b43f887eb24c222bc48f84ad09160264166830f04ba0174012908e9437286c048942f2e9212b445787eb288242c250dc0910c7e50bcba48137038601040258203004a0174350828b143612b454f88af0fd6223c038844d089e02dc36e85d527be045231fc0910c7e42fc2468069207e019c0a68ff297830a84967908090e317a48ca463f812218fc411c12d0fd622bcba0463f812218fc4119107106b1c1493248238122207e48f8705915e1fac69244b18b6a12c2351c343068a4b2231fd01f0122440431f848d00d2247c03388af029a1faca2090348c7f4b3c17dc2a103af57e403940bf8b56492a049c49b0e9902460eb8bf71a6e024405f8093001600a404b8fdf1fda12948c685f3054e403444a859d28b1024e05f80911a6e024c5fb81d725763fb480282fb201a32b47b691b5025e05cc3f9846d1862079c2e78e7b013502fe0498bf7012234dc0eb81c3010a01b431f800b004200a4013951d012a025c245846d094a1a8c382881f0a4e37c405f92271b264f1c2bd8895111a167444c874d2e52)))) (q (q (ReplayFast.packedGroup 6 0x2e6eb598a1ba48e54a249cc05304ba4c9a470d57120e518de07394708ab70d0450d43b785d24b2216fc3b71c720edc97c909b056a465403985e90fda47f42ad8f4b056e07f41739339052e0b7c31b83c28ab701cc97c8d6f1ae60c0467d8df921cd0ede1db855b056a33c4ab88e548ab70edc97c8e14876f238415a855b00e61fb48fe91950bd233c412d9571056e07f499c9073052e18dc1db8e1907860b7a470c2b50ab633c41668d372ae20b9c70c455b80e60c046788c3125f2423a1f8c69b072f1dd41cb43b780e61fac45787e922be124c6ca9235038e3aa21cbc2e925f90cb627095de85bf4ce423c82b705ce501c04e4287884e0fb212dc32d050e0104a15832d050e01046f880950352354c23c926f0c720edc21c825b066610e486c89370e0224e42e682de84b70edc2ad832d050e01046f880950352354c23c926f21b2049412e832507e20a640f99274824b10e402080950352354c23c926f2d6236349d3800f053e0f0c35e86c1024a184c12d4125a1b20e34092805d001e1c5c1cb43b78ab60cb414380411be202540c296b12866320481283b71ff6113c6db9143204e2234b21852b22ba36349f58fd08ab70cb414380411be202540d48d5308f249bcb58863905420acc86c83f1215210b619584390d3d0fc66868936876f34548f68db8872f0a7c1db83c30d6a0d8216fc6b30d7a1c0cb974287865a0e5c94b801524560a1c34d82ef2592238439c83c2850f0e5cab8832d19020e5c81582ef08be4a049158669010a070c31c8445204a113c5dd8bc3112e224403b82df1b5e0ccc5e88287074a0f545e442df86020c941938b9b05be2f421cbd0cd22420cb46f896fb11d632b216fc3f104860e5c16f855b085936be21c84331b5e36cc92b50cd856a0cb4984861d219a48b286cc343068a0a7a866ccf112393fee30e9025245937c6173832c99033fec15a8c812ae237c2640cffb22423fec15a861d190240227fdc32d056a3feca1996b1210f23ac6654ffb856a3fecab88cf1065a421c6d390af22793fee15a832d1ff60bbcb7d9195210e17cc8554ffb8c72111415a8cf10f121a7c7fd8beb88be2faa857d6fb05da17140d793372a3a012425190aea17b0e7caeb50afaa464ed4219953697832f0448a88b524c942a615082e7065d425622791af0c8521962f98864a11b0b9cb7d5087891e332a81ac5a9095140ae1509297002a4a52812c5f32169406e2f986449ff717cc8594e318e8a317a6d6c74718bd18f613d9648865b0ad46d6863d065a55c47188db11c8e448c73e91209c633d8c77a8e7d1ec1386670c8f4e9b63391c7d94d179a2e01c2612cc27184a0e326d6c63d065a0ad47fd9571232a080c18085e9203645246d68db119f6395c13d8e312da9406e2f48747005607f415b82372d3a097480d92431ca9406e8ac8c5e9ff70ad431e832d1ec63fec809d5711ec13fee30e8c811e093fde94892d28c8718743214ff582ea06ca7f8c1711f7938be0b58fb29b5300c49c0463d9c5e18f46d44fe382e2390a31ec06909264be44cb8e472bea22bc45687eb111e01c4227844d029218f4261883d0a3e150cb7890a49fb75c5c9324fd3911e22b4458844f22be47f4b094fc78fbe1fdc97f4191825e05d426c819103653e6e3a38aa49ef30adc14e4e7d8c3a39f2535c5f314d6463277cc4eb0356166273ec74702d649c2739d5711df138c615b8e029bff113c2f493269bf31264a394d9580e63f4ca2a4cfb9a2e01ca640c74702b249c249cc7010e061f22196ccfb0d360cb449c82b51c8e2474916861d22410cb667d869b065a24e415a8e4719024482657d10f1ad23eca640c61d1c8e35c46ba827b004a10e46fc910f0b9a37fc7d9900902d650f403b9271222e1fb439f8531235a24b4226846d0986511409b935f26ae1c5c65787c492730ad467d8f4b0d363d846fc832d08723d4c2e693072e6617ac2f784910c3a32146408789038601a403b92710fd21fb43f595c1235a22bc390844d095212d445088e91e0a24e42dc4cfb99f6365415a8e471be1365667d8d9505663c926caccfb0c72215c2278897112201dc196843902e205ac7a98ef50b9a37fa67dc32d08723652196c32d19f636a697c909a99f736a41968cfb0d36080c1808d6f1c7235cc890958d1a2f127c01887e90fda457c8fe808922e2345c0284cfb9b520cb415a8cfa9c5347bc24f912099f710e471c807300621fa43f6915f23fa014c12e95712242127c67d91709b533d2c196c4391c5238c472782b31c2a36a434d832c9c9f38a4723c0731c831fac71ac8af2be938c615a8e309b53124cafa96df115e22d445688b1111e24548af91fd089e4bfc31e86731b5138c6714957104060c0403987ed23fa1fa48af849319e2369472a8da9006247bc04496cb00a538a67148e2fa5f23c92714d571056a38666788f609c271c9c9aa4e0d898656026ffc12b237d37e60b895789b2b0adcb1c432d854234dc166832d04ba591a69bc0312ab9345e07283fd05b24b6267dc2cd056e0cb266bc5f30c91244e3f5888f1225325e26b921690c71d14431492d8ad615c426188bd82924c2a339c6fb0dfa19ca232c29f20561192441c4912bb9037e00280de82a7054c04993c090e7099cb66944090d3169ca75482b859a4672400c041026a50c23edc2cd2cdd18fe45e8111109e) (q (ReplayFast.packedGroup 6 0x2b406b4bd189064cd24a5c62d267207f47fd45d980625142172c2e504f309e4139838c850f06244a5961a8483059482c408f811e090414385d91b6235a4723910e8bb30a1c60e824117a2023c2ec8daf27c6443a6d7cfb30bb30f9c1808daf27c6176472193e3055e05ac72790a48bb305ac2ec4daf807e36bc7e98ff128a60abc2f4863d132d36be65284931bce3fc46db42878482023c1434c1d811e09045e886990d3a36bc60e95f5115e1fac68d87eb1fe201c26d7cef51ea63d2c7b0962f1ec5307688793e31f650a1e77a93e31ea509061208c1d17a2023c14391411b5e17a4a298d9582d605947bf4287a282120c34e8d951eea415c891815f24b2514c3f885e9110243bc31682bb0c7a199484d873f050d43be15790eea2833654241914100e657cc3f691ad089e04dc2f4862d057618f43328a170eb602e41b08a4ca28336547ba8e2f28a60abc2f490ef8c7a426a7bad5f51eea22ba7e9c2a1055e3e34316827b004a58e40fe94570cc536567d98e472bea22bc447844f0bd20abc31e8f8c8483023c5e88c1d07ce0c046ca8e391f66090471785d89b2b124c01f8e472bea22bc6ca8f758fd6346a6cacde7194a365269bc44f089a19362f484c30c9930767a5808f1dea2f442418d1b02d634da5e8c08f07ce3d7c1f3911f07ce3f241808c1d1ca6391c1f3816b055e514c5e890b0983b3f247238c1d0bb138660b28f748fa712342554287869a0a1a129c25304ae0e32120c0732be61fb412087d2809b084c001804d0179090636e80730fda47f43f48069048136567e988ae99cb120c32f94051c3215c20e9c48d0956123403488af115a22c43f5888f23fa4e540e9844f089a4d2c438c6dd098a45fa120cd95006257ac1ce86f7040e09022ecd453124a01c43f691fd0fd21b74034803127d2515437b820d021e090208fc88f016e1132047c11f0bb243bc6728871011d44e62da9104811f023c6bac2bb14b135ce97a8cb4811f00fc03486990d3a391c89091231ae6127c047905700e657cc3f887e90fda130c440915f113246b431e82bb2c9a113c84d85ed026235d488790e7007a458c2ba8eb728c619b48b68525107935d631684830cca1cfc3a98165084e32d41f683492bb1023e72391211aea443c873808f089a225c448807702b64022047c49f1ae601a426284c92012149c0ad80770fd2457c44c883d0aea3adc31186250cda228404788cb033e04726bacd751ae205d468b91c099cb43bc08f8ce51c8e38e2672c11f0bb243bc059803f1c8e01cc3f691fd2be61fa48af88991b2a439caf5839d0062126475b961129ae458c37f80e7048a0ff4672836f28c64a22672c39d006247bc044824319c944b6370875e9a6f514c3f585e9115e34dc66051298576198a877c11f1e9601cc3f588af21de3c5489492551ea544a608f80730fd622bc2ec8d370fda46b422785e91b5d43be2ec8f4b023e01cc3f588af1a6e1fb48d6844f0bd21fbc8c78c87190643bc7a996331eae134c782815b20563d8c15d865f0e9e1d543658201220f18b465a50efabe6130c24185cb219a0fdc7ab8759091e3d8c870c5a92495433629881752dc942a60b891911fed40ae2d7874906d1409eab180e71175409640c81169fef1d249884fe38b6a492a6f8c18d1e0136e621c82bb066935be23f85728bb3047c1f385d91c8e447a192c325063e0a6268bc12b1fee564a2ecc3e71ebd090612085d91099339607283fd23a5309e26788bb9176045a08fcd171be2309c08f8e4f054205241f0816507b205c4015827b1792470c31e9025059a17a42fd85f9089e22348d6915f1162458c6dc8ce520c235bc82b4db9805609ec5e48d4d1b7138a60b28070984f047c6f88d17184e514c03885e90fd2457c01591c3264e0b3412e916327d238b2613c11f1be2345c15083e107b2409c1a991c32ae20d0c166902b0bd217ec2fc844f111a46b48af88b1184e38a471c4c278292124c8f78c271ade3f8a815c35303fa00ac11d95670cbd409e0159025a3860c7c19093270c9e29f208fcf4b1be255c47b08d17238607f401582a10922047c78a81652a56514c7a985e91ff7120c11b831f1981047e68b8df123860b9417181fd06a6321c641802b0542047c7fd892528a6130c2f49129046e559c18f865e9ff705647824df1855e3c947fd8df121353fee157958e9fa3563c0384db9804604ac6dc4d17855e0f9c1808d9d1b423d7c8589571123a45147298d1702b2407a7e3c7490aa5393e344863c9c8312746d44e1982921a226ffc5e9198122a645494249bf30624b0d4df19c8201c2681cd03089d36e602e9291066936dea29807127d21fac1068fc69b5f120c6604d6f8c5a120c93e86630ea61b2c99084d5231215b424585a1095534de34c92651ec134568af91ee9863127c295819f2b452f462f4863c923b0adc13d80250c7a07f411986f10bfa178636085e119690f9e16f825b056a0f9c48e905687cf0b7c61896b1056a2f4497c807319e236ac6d390b30fd622bcb5a83e7227930c615a82df17a230c448ec16500ee1fb48d6844f0bd218f448e4c31856a393a5e8c2b518620ad45e84cfb8aea3adca6b91630492487c8f0949a995b10243484c3198620b7a640c88f1bfd1ca61a38728986321c431e4bd184b6569c8ca4bc986820d141194bc3830a535a5ddc633232d) (ReplayFast.packedGroup 6 0x17243ac8483155a54b432e40eb997203ac05f8069092e379c0af806681d7286c03480372a12072c3f5888f00e64e54226844f0fba47f42fa8209113222c43e6898d2d6a03aca384cb9817e381c05f845f055e125caf980732496130c2d096209897125c6654c438eb2197a10ac18d297214ac10a4c1d87720daa572c4a329412a069a387cf95ca312c5408c1d1d9602cc6219057007e01a401b80b3092e443ca9481670fd21fb4a2989251132228c8fe91ad0bea17b42629611131a014402986fd0f9d310e0348037092e41646bb8d7b222254a40b39453124a1fa43f685f50bda131444c88a323fa46b4b08898d00a2014c3e7d34b29aa19ac08482070c4a45b43e686b10b4e1f3c0c685889503312c5728c1d0a7602cc54090570a7602cc7658037092e01a401f8165124a01c4a2987e90fda17d42f6915d113247f4b08898d00a2014c37e8c42950300dc82c8d771af63b341208a8100d21fa43f6892528a6457444c91fd0bea17b44c6805100a6310e25995630212081c46094710f9a310c3e74c4b983a02fc6258d851d29312e76595091f65307605f8e3895cb4d1c1f38eca955f2abcb2d8ae497930e7c13645538e96154a5ded18d11261d942f982b11895292e37683608843108499e436b85760daa46ec1591501220e0a68d2500e120c62da84ae881b11e4236941483b705841a680bc817f02fca4881da84234bc4a2c41dba68e20c205fc40d291e02fc9c7919f08da220c0ed92c6817f0844b5880bf1dc510362068211017e5ac49a38eaa84234d1c10893a9106310344184211a68e0842441d38f233e12140be4211817e3b2c173840d017e010404c847904224ce473742118082084404c84a3017e124430e8edb1d364ec47434831817e3a9a35fc479267110369a3840c8d3f463cb0c45e38946538a206d6b1017e10347714211842202fc77044a99dc2122e441918c881b084405f91a51dc108467278210862f1afc30142ed85ce4fe2114c02517910846108916e842b207446e85888423569405f82112c9e085413d8ea6842b0844b2780412b4a128c2458215054202fcb58820305da1a7418f80951d96061411488ad11463a6c7718edb1dca16ac3b48cb91d0d0bb6b27827704fe010423a802324e620c417696e70129084605f95a51d960c5c05f95a50946122c34e8229115e20741088e86862f0c5c13d821505424ee451386e90c06178c525431785ce02fcad284a32d620854150832f0d3a0cac20b8ecb091608a445788b5111e229c2278e9b1dc63b6c77285e90b561da4b7b873f0f3d08568b782150082593c13b840d05da0c5a206c21502625244020809505764fe41b58201177a1034a7496f6862f008c23a927304f609fc18b831f106108568b782152b4a02fc2518edb1cf23b4ca638e9a842b4e8cad280bf1d4e0b9c9fc8041012a0aec1b5800f03e645bc251840d037603c402e825d042a17a4b7b875310351196248848f1db908a625482292d6a16d476f42299d3e40d474c42119db639e4a5c8e9a824b053c74d40bf817e04940208d8d00463dd41f3916f05ce11d49398da32c8504967ba8041017e49bc1f38137024a0a841738a4b012a003c1a281a91b464f32092c125017e3dd4a1983e700820b9c04a81851839049605f8137008249bc09282a1149645bc173800f03fe11e404a805d053606a413f8210824b02fc2e58137291e3dd4020926f28665ac48b782e708da11dc23c8095125a43640d4846503e215a411481250d3e0cca114c041012a04dc937827f04ee590c9d5822888cb11e486c846d0b9610cc21c81dd1b6e35a426b84d10d7a1ccc40b81ff08c93dd605f8e4f826e010493782e70c5a0aec9fc809521b20a6c00781a910361af49e64db78b9610cc0ee91d10ada145c29984ec9b6304dc2e793569a1f172c5fc464d8fd6223c038844f089a0524326483188ea4ee451386e90c061afc2f1883107192eb62e487590f8d286e50d953094df1364aa340bf817e0f9c020916f05ce11b423c84a3012a4ce45d682a114960a6c00781ff04020ee42068d0f00b629bc5de8e4f1b62447c89d96b51b6e407a727c2e72672393a6d8d4e90cc929be173916f08f22eb4150829b07724ce46d88a6f1c9f0abc8194a6f894629bc7e196b51ee236de457814d103a0f926d8c2af2135343e150829b081a436499c832f065601741d680f1071a1a4c34e82af1a1d2eb68b784a30916332c5d64bbd8c061bc437795d8975b0f9c88f9057222e0aec1b5900907720534b0683e4949745bc17391dc817f02fc02082e7012a06a48b7847924de5b4c9b0800f04fe09dc14f8211902e206a05fc2e700820f9cb58921d017e292c13f828b04222eb2537c48b14de4962108c2a100820264251847929165ac41b590d91b624ef435986bf0e020d7c3018a5d150e2a3c5458a69150a092433886d1042218d25d6d6b114960a2c05f80410132128c23c96b105760dac86c8db1175a2ef49de8bbf0ce236aa525c0bf0082018400793f8817f010490e8099094611e4245809507ce02fc15082990536003c20695a9037502fe05f907102be01dc3f588af223e292c25540bf9f6a3e0405f8fc49b63010404a82bb06d65aec206800f2af90d9e2d883669b5f16cc88648178d7a205a6b4c47708da4c5496b8570983b44ec7e4901f2266148491744d589aa))) (q (ReplayFast.packedGroup 6 0x34240de812f183e315c13381bd025e070c19b8341196633ac43995f324821fc43f484c3000a000c019884722ba03641099565029205d41c988111806363c66295e107764e72651cc2506e20df41408ca31a56342422f826706820d345c74c1f86820d1c0138c1e99ef00bc1668d3499d732cc0394239868a0d0401582389993121c8da4c8ba4ca54549ac42299b3e332401182291916320a670c62709065562114c22918ae32cc03987eb115e338425292651b4d33860de9433258e06146518d9925163312664cd9f199230e41be83710506320c0de8041274d33266cf8c8b8452322c1508e4718ad311e05f809098770abc0394c3986860d4a351cd511b3d0136002804c839b0b3435141bd837a0c046238091039930361a283432819073660681bd068a0d0c0e682cd187230d416b92c918c130e664181cd059a311c0de834506860b5c61c82ad25924364675861b08e611fc61d95ad199130ee24980690fe21fac2ce88af0c8e5434257873f1b2e16842b8814900cd30e61a28343259236d20e6cce1037a0c0451e82a11872320c24981cd00e602343f887eb24c222bc18881c9095d07363fb87fd22be1fac93088ad00ee0c440e684ae987306f41808a3d0542303461d8c35092630e4663c4232cf130e661a8189187132fe30a8694996f514c03981492b69311e623848d037a338421183450c5a0d0c14f82cd196659dc2564c47837a338421183450c5a0d0c14f82cd1966303462381651ada01da659c2a1191532462d895bb09961184aca4c8b868a0d0cacd4c0d845206f418080911922322c606956118d932460de8c912ac2367a648c301012232446068cf699230c04048803d181a0d141a1955d059a0b5c9648d1098d31234add4c53884625724d5c4231355303615e8a3c94cf01fc522c473083128f61be837b068a0d0c14b829d0c660bfa407ca6714e20f3453e437fa9f21372114c345068656720e5c6c70d760d141a082c3005217f411d41bd9a56072c6708e4f1906023c1bf8c57037a203c1148cc7147a22bc447918d196508a61618228901f06f41bf8cbf06fe315c606880f18d128f665f9531196d06f662b837f037a324451d8c0d1b0a32da51dc48529910dfe629837b06fe06dc0c486c50d760d0c1a08a3d14761d8c5224e6f89260624a884c65a2be22b4a864a45879a2912629c37b06fe06dc6328c52837b009c0de4c6583120d0c1a08a3d14760f2c15c8a3898a70dec1bf81b703120edc6308c5329ae311a629d15f18a622b4b1243b7868a0d0c1db4c53a2be22b42da85ab18ca314c442926518c1393e6a88d2a9ad353dc3f44c698b6231a464896b32bca009c4578103111e52ec3944d578c721b1c35d834104060d3415885f30c0a2ed20dec179037935461a283430576566a114c27b0451072e0e58ce098531fac44787e72729072e7278d2b1aae315c05f853b07ce35a46a88c29198e0534a4481ca9ad30d141764d5798ae0d141a18d8f143654ac2488d691aad393e9a38d2a9c13009ca5a42ef85de129431386990d1d35a617792c8984b0df41bd837106fe3092692cf4509552cce26c8d24962f2ccc1e68b169a4b008c098872899cf0284a364c81a7b20242625c63f07ce3afa000c0012b81154e0b4855295030ad46d64939a22a169c88e48b9830a4ab231fd347015218fc45c8c4b056a0abc83893a3206522e605490568c7f3a6c054d3470151114e22988ac85bf109c3cf40a9815202fc16f84971b8e01a4b4c42df815202fc6e18d691a4909062518e0881d711dc2b940a9a68e090449c8241092e577407582410c7e0b7c0548497017e11342618ed32a1a22b4458889923fa2634af184e102060bb4aec968708be1462054c497017e3a9caee853b006e02cc24b844d089e1b7425688ad1162226445191fd2db22634af180530966558c0848207041a22e4a3885ab0152024c295818d2e8502a605980a90f9a117c15d89ac85bf0b7c49cca1b03961f3e3f58e2885bf125c18082df1c9e339ca8642df816614ec770848b05bd18fe01592652c8a22bc12e8c8085bf4994b2288af115a22c4447889923fa113422796d90c7e2632120c037092e02fc18082410f9e0b7c0b2892500e2514c3f487ed0dba22648fe961100a60144306860b02222a044264241a74603ac0158037017e3b2c16f824100e2514c3f685e923fa24e2727cea509163b523e7c7cf1d4538662a08c5e91b7236cab14e098a6216f495085310906136426996d70eb64c8a424c0730fd6072a10bc849042d36deade97009b0b00dc48f950b28a1349605f8a811c1d03ae9a380eb1a4a3b2a6bdc73f0f8135861d38d609ad30f9c9d18e3a9a4b03ac05f8d848d0311e42de84e90d0103ae05f80eb1b8e125c01b8e9b1cf251448fe955e8c7f578c36e860d0c7e558a254c8af115a22c441e888f2a7d03ae07580bf1ad212a46b48d2498871a746214d778d3a08226b4c0bf05be35a4a8493a31f9135a624b8f7f197212b2692c0bf05be4e8c7044cb9915e22c43f5888f23fa01c42268aad816e578a254c91f115e1fac92c8de681d702fc07584a91f0e40b470795091d4512a675380bf2066385450d950903961fac70c807081d72a040758aad095202fc24b8dc71cf200dcadd94511da61f7c8fe8483111e22c422688312d6a130c77295071db52ab60758e9a8413) (q (ReplayFast.packedGroup 6 0x6ce8e0817519d65a8c0d945d78a9a3a9c0748883215515362a685d7216115364398e15004203a4855852b132e234c81992bf1b3e4adc852807f1f1a41bc0a485a30542153446b88cf0e9616748ae904918be4e2479293d52165234e31c80e9215621cc70a8c471e4a5ad4456814f209121ce4398fe48e8305bc3a0487390e640d4456915f01d242ac4698ea71ce23c9450bd3470121234e43990b1206a22bc3f5943e90e740d445787eb0bae3f4475345d7a06a22b4457888f260203a485595b91a0e342c227844d0dba21cc29d84c520de3324819816910d2175c3a68fe490e740d4457888f089a130c40e80e92156429443988d32066172c2b78759216a16a451f86551531234e81a88af111e113422780e9215656e46838d0b0b56234c7f24911884e0762469c6dd115a228c457881d0a56161ca5c874d031a52f2439c0e9215605dc0bc903305263e32436c4a10d2a1a3c3ba86a6851b5b7432e4287903a457c14340e9851a3a9c7f280e902b201c2074c0e9213513c60348527107a1fa4abf40e98fd622bc07483ada4ca42ca146c28d234e42944cb8fe50a4e01b4013807f054203a485995b9058233b4858428d9f1a0a3485284f11e4a21b40058021075a547470a88931fca40cc3b293d090db265c03f828d09e23c9485280e9216656e49a382c1210242c430e8d8b0b3a3f94036852710d913c6278888f075913c607490b30fee13c4488885d2b72265c6838d0b10e645c401d80310072385401094c900fe420415082c121622504b38830f08025cea439c0e9216642947c68997059a0b5c84082b900fe003c1d68297111a0ee48ae929d1fc913c6adc8997011a022416b80312102532470a43ada0de1132146cf8d051a13c481980e92166265c7f28873030a0eb47928a1711a601fa50bc2a12b720ae484082d7198d234e01094b11c290eb614684f12066265c6868d090946178c469807f0016004401080991c2a042c9a394a11aba42048588423055629441d68a1691a74d1c160809090e73e3414684f10a62265c439807f11a63c94251809b2c6a005c6bf48d3851a13c4819818901d242cc847909b29ae22e68af88ad24c921ce8198f8d0016008470a963529623c92278c5310b8205dcb2e92bf2ae63c9470a84c31fca0284278818503d2040c8dd463b8eca224c22644f1806256e404487f7111e1132074c99701d2052431d8ea723663e34146c1551fc903a684d863b1d4e0a3484084a1132e343468480e92162189ca5a82c70d3200449d988732ab50fc62df8531271a1dd42748cd309e103a61469081094203a41f890b481d318e4250878901d242943a288d30ec225d2074d08f0c7218ec75384a10a621d1c87788b5115a22dc453915f106e03a481984270b6a1e7c0ea8767117103a6146908129fa03a45e18f2491a756e44cb87450b5e12bc45793012d5e153a31dc63b21620a341f390808c770a348408627132e1a64894828d21020aec31d828d2102189c25089971a1a34249d9895510e71ba424088730e62455c3af463b851a420434c899705424eccaad86e928350e5e2508396851b447485288d31d4e01a414690d9206656e452f8fe50a4e056cabf87e90fda1fbc3f5883d235a463c457863b098617140978a2d03e203642a296a3146518ee30d899708a215442f4873f0c7642c48ac865c94bf42949f18f8c91a70a3488e90a521b240ccadc8997236a01f495b8f8d0016003c70a951d20de3c94018844d111a457c8ae9171059a4b247f283b925390a368a0847f0a7245bc75390d9206646047f28997236a3e34050851f02924474852917d058242c43a5828d20de154446b88cf11a649848ae880b253a03041dc83c525ba4b22146c2c1132e46d40a481f3002a0a34a8e8f25214a42c43a58f8d014201b48378551119e45743e69389010e298c3038a5ea303265c150917d80fe003c65a516f860201bc8fb81492b7201dc3f588af095a426a8acd5b90d2e426caa490b4a2af14dc29c847f09421dd434b95c30cc21a2c3aa94dea283128486c9033223a42940a49141132e4b9a8a0c01708f6423ca8e8f2522821714b115141932e1fa44468071278e3a9c8da8f8ca23b436481984a1132e14c42e092e7002e004484792631e4a4ae4753911d029201c4b1187e8a23b265c00892b91d4e563c4a750d9a23a3c9486c90a50a621284adc909b095a22b484785bd2b41447686c90a5060212844cb8d0d1a124a040488873002e0044a8080971c9e528c2de948d129a01744b483ab039e2572877d0352135436686c8ea7213616c418095b923ee4924b3950d9a13614ec0e195b9132e300485882c1010201fc013817c980316c4a868c01115d175e2eb863b0e3e4eea81ac91f211d179602096f884ab09542f286149ff70624a6b4649a69219227e9c1fd2e693dd605f808e98f71eec90d434f872602e41a740f38dfa175463d40f181e203cc04b4e998f1629f22f3c6290bcd393e04c8411012d302e7278c0b1d35393e7278ed302be3ef2727c16302ce39e26dac4830eb2570a6cfc173256d364e2d98d929b3300a4aa54d97aa9e5b626c7c2cd1b0b0d141a182b7052d33ae0ba812f2859331640e81409947009c0b98341068e4852601c023230108a66cf8d5104510cde250932884530d0c6cf822906a60cda439c6272ab10cde6128ca31a56) (ReplayFast.packedGroup 6 0xd5e1e78aee85c71e2c5ae427985c607fcb28829e809309e460d804884f339dc4c88301159a03441d383412cb60d748ff82030d661b343738e93027a10bca918279047e0d5c56c927f16d52b6685e8ad89d270e9c1ae86f10c7a596a73bc1e1019605f40bd965b1adf12148cf4b53874e39da511c0bf1eea399a1abc20306020c641ab499193220524511812503ca04bc5744b4fa6325bca58dce8702ba3b4a574c1491ac239b2511d38f00f6033cb2d4991829226440f28ae9144604bc6b04ae9a71e04bcb2d4a239322287e0978e6c9323264415c8904932326440a4804901a214342b7499182920e9cb50938f02490d5e50f8a2b144628c41218bc9073e08f636995c8845b3a7431f8e92816305640b8901080930e9c11e80490dda02c41168acd0196033c193807b15d204bc482422d86420c9c56693192cb502c6378804906520c9c1d380b12cb64a4c6b08e0303ca459c09e40b181a21bb40248321064e2b34065829b08e635ba024c0d125221bb4024965b019602c48d3822d1679095e5758b1b079e2d32116c56f03ca04920fdc583023902c6024965b025e4a1c024965b019628a2024d2910de20e9c1ab929925220d5c35c80b106820e9c06892910d661bb4378835725362d3c0ef842f0ab6012413c929304ae0b8c0fd938f065e08b400f8b53132215244f64257874e2b3494886b30de20d5c5a7842f0ab6095c945529b874e4a4c6b0929983ca2d3a949c1e1027a09ec8b38e03058605ea948c3a7047b08f458cc12f06b908f658c83a7159a0d6c11e85c9279e1014945c2b7263108f6068925316320e9c566835b245608f2092d28b024a3a1a945c15902ca3f62944c7010e061f025a0c39f01da160c9054b3b966e2d042a28b3aa50f4a1c7ec815d20c12c669298a29074e0d6c9298b18a50f05a40a7901096334e3c4824ae996822c641e78ae8a507193c2fe52078e0610242ad4e7783c2032c09e4e6d9fe2481c736815d1ced481e0aa92069fe305ac7f84ad995b62b8c1e78ad8a4ff2bd41e78b22a4f30d7435c80b096c32c745918791164d2bc65b08b1f079e2bc293ac01d053d15262a5854913e12b361d38acd24ea0d6a60dc13108bd2d4e0478ed2969f18f409e4acd969e0e9c2018acd087607f415b82e3183655b25a7c3a70806205cab64acd825e49e2175c2eb159a2d3c2c18b5c959b15f42bd8b5285d72b3c566857915ad012602482eb012949ee076839f241549e61d3835d24eb1ad4ab6523b8e9605bc2658b4ca137033cb64424f849e48ea604c065181249fc84d516180d6457c41e80890a3e56da720c1951c8138568b0946293cf123401b87d31c2a22bc45688b1111e22648fe844d2b0a014c26280e7073a279c273526f8c5a0afc0fe926d9ae6198a934c4930312499e044915f115a5aca927c02100fd491e0ca8cc6a487124c44691ad22be226445894d71d6e15ec2555241a3ae1a3225dc2e9097548ee125801e94cf0af453352338e6a1dfa917c4830a621d64b02857109860524492522d849a0bfa8c3c6f3047534c625291868a37173413fc7590add09de09b936104fe09dc69881b103564eac28d89369a634d8409b933703de4a44217805f1a6224da915c4732a69391642e885f108247f472252278c5a0a6a90ec73b1969485e07490cf04ce390a324d301247a1922432d18d10ca224c23392e4a42b06540c49018876b067c1da520989260a1cb5951f7891a47a60348066a3bb535ca8a87d2a19b136486651d3835606c4ab751cb807a465a8e2d1df0a39048667584d902ea172c09084d509da534a8add41d22b639c2108c2112c4946fe01b8e14a377135cb6b51b38c5a5b6a8cec2430606472a8cdc3a52d4121ce126887297f70d041d2838c91af0894b4348d391ae2fec4698be2a32f518ca8a96b4a303099c07450b58be603a2847c18d211d42062e7908091af1d9c46b40a9838602a20f5c4d903d53de60ee970e991f16c46474941893e250263dc5c121691b7e1d78c7a839746c40e5434f8dbe0d3a11ec1fd1ef104062ee823c8087010c0804cd9837a33626bcc2291af1022e24c808aa2df01b49b3515989424d4a8a0c5ef2c29447601594e4882f1cd42404313882e0c4a877c0a102ae573286cd1e900e131962468c65229542d6298957299f7457c44c8cfaa167062424980312a2e12aa858c173004e4d6a855c03d0eea1284348868b059a1824a0050a5893a01ac41e509b80ca3024a11822501a9423ea5c85ab0296042c9275081886e4fda143c8af050e22b2837c26700a5414616086649093286c424503587fa0e741218107241140ce41481a49fcb12140bb8d4e9fa312b4a8594549f1b05cc9c74f25859a4c6a676c4a519d93a9e6b986649c2b1234a934d0d83e635ca685c61d2b7d342623c865c9a0f0ee41a94ceda4c618cc17c8015002e1204aa9809a99a707f46b94cc7893e5332604c00d26dd2ffe34184130f012f0e60490f894c71874a7a4a5f802a003c0304997880a10440f748d797f6235c469c79311a5235e3c58be091a71e645ff487388224eaa2ebc31d075639ea074c0e9213515360b1946a875b1d6482840e99fca03a485583ad214a153475397072afd0eb62a68ea702b2175c81988731c2a153475380e9215614ac03887e90fd6457482488af1e4a01040d98f8d27d6061404b84a50759)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ac1a2834303960ae414b82cd091614223decd2b068a0d0c49a82b90f7924d66958d511af20f9c62b4877a2be39c236cc77523cd1b263b482148bff0edc630458185ce36120e6c5ff039a160415086d90d4117fe65981cc8b0335442c081cd10ee35c435d86c70bfe35e415086c50d9206f451f90b51946137c3b182b1192634143a584cb17e521de2c080e9039a35e41598c568f7b595ca6447b7856a0ac461f45819aa2073415086c70d760d141a183410bfa160411a4727894617040d792e0839b07346b84711926a01ca2c0c31f052d07360e68711045216040e591ed01d116063888229037a096c62b41cd839a369a000c4910c3a240c4528673121a21848af82d7128245e404683112ce20fd400085812d1a1c9ca70473d86a602421a3c341068e300a388c1cd1ae208a431c86a0839b1c440e6873d007a352239ed55d1ae11cde4bb879312e51c466068c828db3303451e45098a12557463646b98a4e32ea333ca6d078a29ca320c031092612b4aae80f92c8e22b4121839d22be4674044884b0a270ff407291d489f31e5c38843efa46211421abc73d26410bae39b917a85c7124c6d44221804201ea0efc7bf0d4d03ee15280e881f3124c7e840cf833e25ba02bc71d0afa10046544049819e01241d38057070210ec0978049074e015c1c0843b03c20794b2d935d15d103462be84012d2d033e1d3804900ae0e0421d81e101a228ac1d3804900ae0e0421d81e103ca03e4067843d03be2b3407d87ad145d03ee5168a310e7e13e411040f9819e012402b8acd074e0e0421d81df087a07840f280d114661e9451682eb0db1033e1d3804900ae0e0421d86e71631032e23a965e80af012407c91ff05c603ec06580cf00ae0344175ca2b0da628c2171c7b110ed095e020809481f7012407c825701f6032c067805715b2101c9038acd145a088611086411449095e0f287b7088103ee02b80cb019e2d6402b8ad9080e032c0679207159a2c8c5698b6d0afa199a07cc0d1159a481c56c840700ae032c06783a701f208bc12b82eb01f62c7c5688b63168e2d7c5aa857d09f204f207dc2eb04ae032c067805715b2101c9038acd01a20d5c07d8b610a261ae41718b5881f7034402b80cb019e0bac07d83578da21b745a540fb81a22b34024920715b20fbc20380570196033c07c825715de0e9c117835705d603ec36cca250442199e5188641827a28d207dc3a7168a2c745ad86dd01f6089414140fb959e2d6456f80fb16b9144e5b787bd16b604f45b542eb84ae032c067805715b2101c90380d10ade144427f859905d62cec895435795fa2b0c57d8b0b16122c0c58086dd0afa1e34b4b813d128a2c1c406949b09fe2bfa12bc0cb019e015c0248513145d03ee391833b01f503e606580cf00ae2b642038aef240e012456686670bd224fc12b85130cbe2d9c5798641263203e212bc0d104ae1b742b783571322151450e8ac115f22b9c2be813d0db22bd250ec641244e43424c8cb2516de1ef409e86d916d524fe5668aef00ae032c067804901a2095c49f82ab05522644289856f06ae28742a28a32827b1e4409e4a1da44e3b524c8cb67079e2c8249fc0570196033c5104877825e110236cd3192d0d199e06580cf00ae2bbc56683a7169e2bc227cc6d30db22daa1fdc71907f5033e0f0969e8197033c24284f924a6032c5a986f12cb6009449f44f9819e199c0f284f88ccf033c02480d10882199c3da85130add199e06780570092110433385c916ad199e06785a109f3469c6b040cf80ae03441d380cf182e5a84a2587610f6e1ed45ab8b49019e1bb460b83a72d42512c3b1871b0d861d843da87b10f6e2b643c48057080e0fbc9038acd09f221dc5b286d30ccd21de2bb84ed05d5199e38589270e320fec5b444f9958e2c9c591857d0ede251449586672d522c7c1158ada819f015c56c8407240e0124067844103c20344515844103c207941d3812f2cb60d7401486e700fa39dc5168a330a8a13e435cc7970f1a2db227cc2212261033e50e8131019d03ee12186fb073e5ab449388770e3247541df819b2d2d033e1d38aef00922b340678281043a089414b40cf86822b641c29277143a033c068899100ae101c9038a4509f203ec4c88e7700f903ee1d380d1132203ec35c8c3d2d0d1ef65ad8ad50afa2dba35cca2909fa0bac895913b0e962dac56a8ae316a249ec5a640fba8960d6cb4386b901f513e628684f90f7a2cdc5a18b3f15ba2b2c5a08b38948b0e9c117807a86af2c741ab8b5a943b0d0456c838524ee2644566965b148a353cb2d4991819605f249fcc3d044a01fa397cef509963d4a289c1e51c0108865168a1d0afa28d209ec70b01d724fc1fd40578092015c0f284410b924a1a062c46d01d5015e0a48aef159a03441d38e9d00ae24142b7922b1835015e0a480d100ae15bc74e928680af015c1d396a12e4605241d396a128961bb456687630e5e106202bce9d15b2101c903965b074e04f401281491ac2015c73b807d1cd9015eb2d83a7027a00940a4835d0dce1ae40688ae900fa01ec2378221018a264402b85129d3b2b3409781491ac2596c7368a678052299a749c16f02ba3db273bc46d08e2166a60dd28f2d412b6602483a715b12bbe02483a7080a2b6621d855b0d662c624c8c3a72136007cb2d8025027903161d380c524f1) (ReplayFast.packedGroup 6 0x9b25b1c00704252d8624c91e896bf17a44634b5da1be11bc00894ac9607132cac040678022005c03395012432004400b93a70096070c02d850b09ea14044a6897312ca258cb5583a101ce47ca033c0672a0211bc77292bf256e367c89b902302922c0c7e6406780ce2d6e025950080cf004400d8017003a59fc034847b08de448c72b9105274e12344b0805b129a12b40339581115e05242a380b70986244c06b8fc0964b05545814b17931e271c1e889da8e1b039c1d092010e192b3658b83c507ae2c9252fd1812c8918c615f97028ae355d408a44d385d218c2228c4d31cf217a42288ed31d0e341c566445198b617e42fd8c5724fa15c42698e790bd23a1c05081551a0e297c361875308a222348ae813f030a2d745af4451890611442618b5a96bf457444c93050a563b6c2e087270b32399c2708eb71d7d2d6e2e5856a94bf17e42fd81fd22a2441a2b8c57109a639e474d81610bd21cfc7658a5f1da61d6477285b51a05297e2658a5f08c24dca2b8c4d31cf23a6c0b085f90bf617a476585711da6132c9a185b114be224c230949c8ae33b2c74d8c5b18ae24f476d85bd24fa120c0bd857094bf56ec7654773a8d23552394c56b01a615c2269cc5b18ae17a42698e9b1d96113c49e91ad1db622c452f92551da5134e2f484d30e523b9434b8ecb1dc6124446347298bd2113c2fd85f918b600ac3948ed31d0e149c58d87491126463c3b944d38bf617e462d802b0e52134c76947738a9e16bc7654729825e13640ba872889a7134c77285e91d9616bc68144d38056316c62b85e909a63b6c5ad9637015a13943b98ed296b7134c76d874f1fea2d6c7694b5da39e0d4a5adc5e90ee758ec76544d38b9e316c62b85f90bf617a426996370a721d3c3b99151144e3b2c946844f15b2399a45cc8b922951f463e8953096b3223c2274b43ae5a3a1a55cc19f1d0d297e26c848309a65a44b6b435d86ea0d7499749b784b2476434549b58a7258da4b7c2a921bd1ede0478f328e2b2f7c5ed879117c51b9615682d717ed1b7e70a92588d2719543d7876087630ec44b7436d8af21c648e3969706da57f2221c3ab065248e21f9c6e30bf90e9e4db87991369019613e802500ca297c1d38232869f0e84900834b8da61c3a191c0e507e647520f0c7b11449037606e86df17dd0386073956481bb1b8c5f686e717961b945f286e117e21ad4389871501ba2ae45ad8bd507be0f345df8bcf08060f0c21f8323170a070c5d08443041e0d3a06ec6e717961b845f88b590dca2f943738bcb0d262e143708bf10e26143c5f4854509fe2f9c366844301ba02ec5a1949b11961bfc19c80e103c22f141fe834b07be0dbc5df82430f6e2e825adc6e117e21b9c1eb8bca8d271c4c3738bcb0dc22fc43498b5987ae2f52221c0e501da2ae427f8be681c3477c5e58701080a0ebc51286bb0dca1b8c5f28b5917420c741268443071a0a0ca9181c301c2080c1a78ab896b32fb45e5825d041e03a411a83191cf52d562b287b323f1181e2b4860696a71244b054b5180463022191c3ab064610f25a7d47d01392d2637e82490a252d1e91b970e84b31a2c12c8690968b095430a8449003d0a1e2498287095d2d062d98fc6967f1d64241869d058a35dc33194050bf6509c2689546967742d452a43fb87f6239259cd57127e6024259bd6932c650a46293815d05620a442a74b278c4e120c25295ed264249f4698496f849a25ba591c49324952c7e9249440963b492409645098986142258cc61d10792b5634c955a837f0ddc1b981be8e531ca493e848309aa4fd42b94ac3857a07f45618c3c85e307fc17896ba85370b0431684a505f25aec14d8015003a02749c38ad496170b04243862d0cca470c1a982f529d12c26376835c960f099c3fa4b038142149c26593c7111a224c8ae8765231e567a580c73125ad2bfe1c083730511020e242808281eb03d42764afda37a45dc14c4afb884a0a8c1884af58926499a578d30110de55042a74aef8a424292574c25516e52b9e2d185212a252b8e2618c7a84ef171413b4adf855a516448688910259103615d840d23112b6e133966295b3124caee4ad58c5a121c24047a98f521e02569d5cb1ce12b46738819f0a56028466287f6959f22348d69623116216843e94acda6e24a72565c0ff00852b1e82488ce95874f1411d4a738b7e48ba536c49d05ae1da433c4a459c9e06ea51ac2c1171928ce16096ba94630b246a0453f8a7e342a515c5e927951fd601895eb0fea45e2000c2d7120624342ce8001114a218445a894106221e54b1248c389421a5c994456180563f4a02bc78d00ad155e2b0855683f71b4c0fd88c30e1928961d7921a8e771cecab64a1d8da612cc42a499188224e124b7c4112e710d3e1a791db2ac9251e29c85948cb31b8432c932d0bf92516073811a927f160c20081fb2d2e232c4a347a58f4a10f249ac6e72d110d7e37383a906bd03fe07f8df281df03bc02447b786461102351c0e5038e55922ffd233240a198a2c0c493092239aa284c5e907dd0ede16393b8852f0a5c3518d2a868b187424f88aa852f35c469581bd04b60a5c2ff81bd1a56072c65183b7057234446ab8caa852f34ac14b93471a5606f412d8345187e1edc8f643459a56160414bcd2b037a096c3de8297186a3014018848b2aba363c61f42978f7a)) (q (ReplayFast.packedGroup 6 0x14cc1f94409868e345a1abc40906ad0db63c6836c8a931b4cab1439f873e5a92175c70305d503463c680d086970e841a541e18dc20782294c4091fa9037639f80dc8a07003c9eb446188c2535227bc4992155110e30e9140887f11c48ab43f38d861a021efc16319210c9e24888308643070c625431b857e252a13cc2b51cf908f624d852883cb052c47641e392ea037603380dd03c600740088017003625cc3cb967e83c708f4286823d12e207940f18011002e09e4221831a84f30c9c4bb423d93d208f40f281e3088108f619081e481bb03740f283af03c60c9c21f84090a1627ba06ec1e303ca0ebc19380dd047a284206ec1e503c60c9c033847b08de004423a801b04f20d241ef8a0301ba1444282898909f615ac4fa80db017216542a28f7d0b5a3eea1efc44307a3258400880170a220c6e02e845e84f307941d78279064e477c4e2427983ca078c11ec409087d0796371831b07a2274413c823d08f611bc4e585050ad607921e8c31b0dc62f5218dc6e3047a26ec19389dd0636475c5b643a7833e3f6218dc6e300ce27643cb89d1047a26ec1ca8339064e27742bb858d0b1e273c4d08b6d01da1b8c4ec86f900ce0c6c19389dd0892111c39c91cf081e2ffc334867d074e269c1fe824910760dbc47e88cb243e23c44e986ef139908f619386e313ba019c224844723be27643cb89d1047a0f448e78b1687a31b8c0f191df13b21b3c033879713a208f44c7832713ba11ec23786b50de62f2c4e685731342152c4d584f50ba2273c2bb850d01da51c405b897e847b1b8c4ec8067064e27741e889cd135613d44e7823d0d6a1bc45e589d3134203b4286897f07420d2c90589270aee23dc5e7877e847b26ac2238449239e271c19d870306824c8438d84f5139e0c6c4ec86f913ae117c4d3850d009625fc1d0823d13a617541a58a1d125108f61d096dd040608ac4d28619047a09ba1e8c44701a6157c50442798a22272a0f2c9bb0022006c4bf81e5139a036c2a280b91f79079628289ca83c7078c371895c83c70f4423d846f04f2140c0f1857303c6006c00881e501ae11bc03e85a11cda0f7a13cc3d1064e09e41bd840908060d5c4e486e7079a271213cc27907a20ebc21e427987e60c9c1908a11085e0f441d78011002e006c27b87a90f0a152413c88168a9311ec23a850f8356165a27bc47d16ba0c6493a83f3864e0c8474b8a1087a31b8c4ae8973064e019c3cb83df12ee0f4474b895a87bf0f7c0f1894e87bf00740088017003659fa1c9c40323f50c9e193897500ce1e2c4b9435788fa11ec1c2840306ad0c9e03383270726142c4f44393941e1e344fe43278ece019c23d846f002211d400d832707be14442858505130e13ec50091df13e615ac4fc85951386036c2bc80e701720e4c4788fbb119a16cc81243df93da0c9e1f980670f1a0c9c4fd83f30a162792193c0670f1a276c1d7876708f611bc008847500360c9c288850b0a0a260c27d91df13e215ac4fb8595137e036c05c8fc31f7a1da42c185490e8a361c7e589a313321a647bc432780ce1e3419389e30a06277a193c0670f1a276c4f186d700ce143c8ef84f7130226f44f080b9064e23043a49562864f20641ef80e1135e070c19349db8ece1b8c03389db17ab142c4e54bcf863619a4341867d074e269c124921e8c330c6c1228243134e18641d346e392ea2f3c5ea8be487e70fcc3714be580ce1e6c8ef83d7137d2f565e786538a1625821f9c65307e52d261cc844906462d24121896d04a2254a5e7c0670f3225ca5e5c4152d79282637984de93b728244ee89db0f1a27425e2c6ed0bad27fe4ff8e8497431c0c39681cd2641284e4fa80bb13890fce22483f2941b1e7450649ff9426280c3c989fe94271e743ca8a12880b11f423a840519592d7600e9294864f0c9c2204321864e11f400e83210531275e22489d6942b004400b93a72a0118662248618941709141384a09941228543ca8a0094131e6c3c78a028dc759ec37149eb8e6647924ebc67d0c2526ce1ba91a88baf1c0c39693208197175c90780ca93531a0c8e143a7874e26ca4d2c9a51351275622f850d00b91b8e224801d002255dc3718602934f275450549a5934a1e644d349d594121e644ea49ab939627ac3cc89ec8637283c506879913ad019e5ae8ee50636019c4d5907486370c0414b8bc51742441418d806708fa11bc2248475224641d46d991471436198c79e9136978b2e848828067228e023c34c863f22912e865e283e717412f165ae8ee521be0ab418d8954977f588c45684ac935725bc86f831b00ce11044d54b6b985a51940e3938886d30944347431ba2460c6c150836916d6437c5ae8849811e3b921b4cb5d00ce3a7c7238f148637019c83a806722462e840b2831b0882314c86f431b854202fc18d80770fda46b422783e706d10c6e00b8475063602621b4c5e900ee1fac45787ef231e11f423788490b62286c1b493c32211212603381bd178a21246198bbe978b11f422484751abe44249f690f6977f11f422484751cb64fb47244ba196ba3b925c2c6f306c12dce4dd8b6d879a271a5aecb6d16b92dbe166955c96db019c83a8b6b80ce0c042208c5296cf591c5b2c26304d62b64226844f007a124c48f96df1b2e557445688b10dfa089c169915f113247f46778901268a48d2136c5131096) (q (ReplayFast.packedGroup 6 0x17c00880bb017225e45aa83d312f5004602f80b30bd225c400b8049003a004406689c1130a1bb405b899d16aa2c241b083a5046d03361b4801b00ce1e4c069801b00ce0da43c980cc81a725c40e6804912fa2f144c440cd8036005c02480b712ee253c4ac872d0aca479202fc971039a012402f8973019a073c2eb40cd8036019c1b4879312ed017e4b986dd06d225c400d8067002e012438789291262480c3eb83d3084e0f5402f899516aa26c202fc971003601242a480e10a7647e44bd405b92e2012422492828037005c02487b312e1005e02d895d003a004400b801b2cfe017c02483250f3a078202fc05f0092034c2b489630892111c03387570ea203344ac838f078a256c1a19435239e1b2c4a889770e0e1c044b281fb12e5034e02f804908f611bc4a7856d0dd608940338251019b012402f87510eae112422383410d960de458480cd09b208c2066c47b08de305c906407d81221cba02fc049002211bc066807f00fa016c23d801d088e005c23a801b12ba59fc4b886550d2647e44b987890f461be4069895900be0ce436a8733286a0a3c493860712a2166c4ab91c712c6526c5a48965129a13f449040d3819a25c4024846f002201f403f91f90f4625dc02d895d0d2625cc3c48655003a006c00b967f0dda305c0698763129a258c38d83292d5503364b8831900ce078c06e80490f5e1e8c1b48129027a016c024847b088e11d402f943503de166c06680f512e625dc4a8896306ae259202fc01d0022005c00d967f12e625dc4ad805f12b203ac36a413d80b6012460b919b03de08aca1a801d0022005c00d967f12e625dc4ad805f12d61b4409e4357873607ea094ca1503c5034e069812886530fd4493871900be1dba18cc05b0652257418c8968865301243708225864a25a20f1c17f01b9073e376895881bb016c0248011003608940e781f106521e240f186cd0dd61ba437086ed286e1d5460589791326266c4ce898b01723e042f980dc83c70ca402d8225039e07c466c804908f611d42eb8969129e25dc0f1805f254233720f1c449088e078c365432992d2019c02d822503e2073c024801100360da43ce836d01ae07843ca8cd900920ca42eb8935133e27d4509835686db019c02486eb06490da602d895c86af151c7be432980b601245068ba113fd0c9602d895d00921e544b88ba112ed0c663ce897284a30f544ac4225844a287c4a74225920a253a105c379070a10ea0f1c7511209033606686eb0253111c2b484de8197471c478405b80b601240658529025225c20f0c6e112e504a633480490e5a1c0c2248447039a19f4365896d0dd21b84376896b12e6256411383c12605032e4bb80cb025225a402d825d0022005c4ea89608253019c024879103c225ca065c0490f6a25c202fc05f0649016e4a9805b12e2012419487b50d49016e4a980490892016c12887b50195016e4a98319080a016c1d587a50091016e23e844908ea0ca418e83688093016ca808011002e018402e850712c6016ca808011002e017403081e3009217a4283847b08de520c4ba83570a8a443cb3e90f08093016c00880172a020174030850712c625d402d8011002e540402e8129044a01241ab854504150d5e02d95010022005c02e80610a1a25a2105c05b2a02004400b805d00c2078c09b850708f611bca41820b20c2314c867422592ea016c00880172a020174030813b026e144428381e30a1a25c40e6820b0dea08941ab843a844b112422387c5239e089202fc5770af2017c4b2435981223cda192c57d12a10c6623e8011002e11d400d8259168a1a2a112c53316e5016e4b8805b12e903f61bb960281bb0e5443386d480bf111c07e84ec80b703743c4801d0022005c00d82250ece017c4b0805b0386173c3e2850509f659fc4b189650af215141b688e50b71016e4b0805b00be08943b380dd08f611bc00e8011002e11d400d83190f8a59fc0e7850509f615ac4b189650b2a15142bc905e8633089402f895d07ea258402d894d08be012c06e8789041611f423787b909ea14044b9896512c61b3cb55870d124e02cc05c871912b255ac6a2968f0cd21994350427188160d4a02fc2250e3a1d9c06e8789089209440e6847b003a004400b847500360eac3dd87bf0632540402f896d12e659fc367870b124e1c64068827112a2255c43983b112ca16542bc8d9a863303743df87bb0756089438e8789089209440e6820b003a004400b801b08be016c025896d12e659fc4a683a109f2249c49887190fae0344138895112ae101c4398965128a070c21d42718ce21db211fc24d2ddd089606e823f01ba08944bb87ab039e016c4b041cf803a004400b801b039d016e02d845e844b25dc06e87a70f56258422f805b009600740088017003625cc4ae967f129a0e6c27c83db07ae24c44aa89590fae08941d28359016604520e7c95d2cfe073c4a6423f8f5a25da105c20b12e211f400e83248417082c1e88972841725d410580dd12a60c0438486cf04e21f0c2a5823e84e3254c18084490d36184ca80896d0096282a105c3d112e6037421a878912a60c0436796ad125e213c105831912ae090c11fcb5b04e1082e4a9801d0022255410580e9179208dc11f824523b225b2105c203041608344ac96f312d5152e2248243048a255c8a6896c8a670f5c1e489b887e7) (ReplayFast.packedGroup 6 0x463448e903688a7114c932456d807a4194831848b2aba40bc2a5c2cd19a253220ddd04b207e06ec32985790a9615b47ec41bb8ca606ec7ec4653a7b20de2322c62d091a247c46388af0bd2002468686648c330b5caae46139e16558478b46078b522bec95784ae8baf4c7c16695568b7f00f4818891f115a457c9ee8fd88b73500c45645b3823a0b3c8f0921e8b1f132c980888f10de15449a1861b29d91636456915f2d81160e9788d008afb526406045798a023c522b6c15d091a12b42b68633091a12b4456915f1132458c2ba82cd0c1221b4834456da09222b227bc62709ed15a63a485af25ee3aa22afc48d095a22bc4569301247a15442a78cfb0c95152e28090471e26418c01e95612aba599481744f78d2e13da06ec19f01b914ce35e8cb48a1b00448e181fd2e2a0bcc98e8991159506ee0dd9039208640f48208453123d06ee658806d0a0206ec8279047209a149c67c41bb80da1434293853319f206ec78b45339e3241dc01e9561123e557429988af059a30dc43745498022470c1a981fd2e2a102c40d82ff0d7a0e1c99780c704a514fe2808f15117241ca299c8b9206d1046208922505fd14a690e829c8a234dfc9a7450d9e2641940ddd14b2a2a12b2078c011094a5344020802127a64a048d88ce103760ddc078936a8a0f0044242924f094614c46bf8d528a030de427ed3d9188d0de61138e0686d318b49364227a09612341bc8369044e3a6c1598cca872b00dc29888850b7e0e549c644f9806e22b41a181a5915a069444c86fd2db10e560c284e10112488cac24369a0e2089c1bc83691d3611f478a4369872a0da483984a985de09541764495913630a444f447d9c6a1fac61d4417894214c42de9622844f0de48258417091a089c2564417882e3c5223dc8af115a22c444791fd089e113402982070ded0dbe0aa8ad0844f01ac01b848d115e22b4458888f22be22641a191fd22c6535cb6c958500a609241fe80ed0dfa09a41b7887511962404113866d107a12e42bf84e6844f089c22744758af6561221dc06b091a22bc456915f1132458ca6b96d92b0a591416c866d05b603b4134886f293e10ea237c06b091a22bc45688b1111e457c44c91fd22c65b64230866d107911261b49072834b01ac01b848d115e22b4458915f113247f48b194d72db25614029824907fa03b4134883910ea20a4480860f0bb621bcade85270349111e40896b6887720e42939032886b144c4084417a68e0e52136cd970492591407c839d04d9101e20381a486f30de41ca80e91d361036047836911c10fc629883f109424a821bcd04b06f203a2203c829101a139a202c48d118e560448f8d972c8a175436e88b1048a47f4426839d2bc50e561ca903e876314c4a994395a0960e5420296c30761101640f891f012259144568e5d22be452c5b243b18762024448f88ad22be452c78a43b1891a231cb2285e904ba30f41d84395872a40fa1fac6f707d708f46934395872a5b0c82543d5858236d21cac395207d0e6601b848d123e591446388af04ba17a4a904395a0960e641ca904b091a247c45688992b0a365c37e8639006e591413183d501d20b246a08fd900da0d0c7bf80cb118e560426684e322fe12521eac6390737231cac086dd0c690e568258395073640fc838891f115e1fac0968e9a8737412c1ca839a87a341c46809072873712341cd96c31b7a41021cdc39b207d0de624683792c890e8624692650c3a12a21cdc39b074219a41e0c037091a591448f8d9704d622bc45688b1111e22648fe958500a2039c8e688c6876302445b28f0a8743591448f825d115e22b4447915f074230f42f4844e874340dc048914b1e150e6e2469063207a5584b2288c70ed640ba1cad03f20960e541ccc48d180e3a6a1cad04b072a0e642468487123e591446395811b2e22bc45688b104ce09a410785e9041a17d42f684cb098a1bf443e888f113247f46678f772b0a1184af1802701ce5adc160862d28923f644088665029201b43ec873f07d61cac4374399ad8640f21cac639209641841c7c48d123e591446395811b2e22b445886dd0996175444c91fd0bee5614af188f501ce0e7481240cb891a247c46395811b2e22b445886dd0baa091444c91fd0bee18d44c695e311de039c065438382e245aa1bcc25d18ba231a1b6c61b1e490da631f904a86af18b414f4343867a0cfc3e6432980221032192c75909063394150892d196e0c8e23f8a2a8633067c24e815b28b50a463a5829085bb024479842518f1e1e4c554422daa2a491a115d505064d089642c82dc83f726ccb7741e38022104c12941e1802238fc20b8782839f0e64191891a827b01a429f95c082530a648de941881eb0afc33240eb85ae0dfc8a540018c3a000432240e1891a2efa06ec5a323b9034e24687d3113a1162066d10120e23d7c89d91cb223d02ee88d912f1eb641b4904901c81730934347406786ee0e0a02fc161029e3dba02dc37b06e20a5c180843a809308b476780a91d710076073834e80370b5ca144017a9b646bcb884011802e194c008896312e2073402486eb0bae0da400d873700cd00464b08369002e142c27a850d00220e641cd898480230124008801d0dd225aa00ec36912e2006c0338049089200743c99283140900764b881cd0092175c02d8a0680230da44b880170092)))) (q (q (ReplayFast.packedGroup 6 0x3ca3d2cf5f268e436a25cc0e9017644cc72187a51ea612e448f47a59c86297c9a390ce8f4742d4222845f15091dbe25382f8838b54c4456915f22c62264b6c82490dfa1234ac288b123fa22bc98096b9031e064c01e919700d616c4af59455068609a40e2946e8eaf0ac463147518e964b5222ac6fd0dfe1152357c4a12bde4a8225cc03d232e01ac24688ad1162457c44c834323fa458cb2696272db25614af586fd049209a443a8901119a139c35784b92676183a39bc10b1c811cc631f8e588e5f00dc8df96d900a633a4227472b807a4994456955d22be09b4a6b471f8c4a183a380c44d089e45d467d87dc82330244708907d16ce3c82088c1190e3e0444ad280bf1cce02ec28cd2091d0d044605d871f023214640748dc7006e54c445891fd00a6098445688992db218248af85b1237e04240888c5518b212343e887011dc6487c17789011cce589c43a470198aa316431f846f1ccd146624382c7017614649d985e90fa1146607480bb0b6206f4634953108be22bc45688b1111e47f4227844d09861cac28c86e79bae48246fd45198bd2226424382c7091a00dc8df80532b0a040c106820f040e13844d68bb30f9a1464373809f0e02477c34e88a88e5718fc7048fca8e3f046438f95a51da51c7e08c871f1da5184e25086130b651c7e05d93471ea603a4721871d807a1c3e8cb870d923e18de01b848d115e22b4458888f113247f4226844f2b0a578ca2885f50c6d1bbe243862d230516ce25095ed22f60be22a7c70f2a61062e151834d0e920fb208cc48d0176046433486270e1a03a49ec8eb51da631a42d89531115e22d445688b7111e229c4518837089e11342fa85ed0b66131473380410e3a062c3778eda83174c0473c8ed30b62316c0de812303163b942e18775066e241474394950a4e1c5c6bd854e83173b4c2d8848d03151c7634b8ee50856062c76d890529263a1a0c5c04b0cd215dc215881d2602315462c8ed3120a3a1c6c981d50a4e1c24b34818b0a9e1c7c1a7885512861e82386c70d1d6a03a46e3871b850a117c1338a468e1b02ec2f280e90e1a31a4a988de71f3a1c3e67a88b08e1b390c90b96448bcb009c9eb411982324f6475a8119017603a438695310e1e4f6445b8837116a49842d888b91cce3a1cb1e966f2e5a061416685e51db51c3e9ec8ee28b6754c4456889922be00f48cb8af522c615d42d98eb68e1b04649ec8ed287eb0a8c2118161069a599cb378d5507c607641f6826504860ff439194ca823302ec1fa9531115e223c226844f18d203a43868de7098a13246e385ed2a6222dc41b88b5122a4984457887d18d21234710870f0582009c24385e90b62496c0a482a30846599cb1e93ad03b2099410780e50e7e1d0c08c83e30cca206419d861b0ce61ac2387c5b1185e30ac0b484232cce59bcb1e81d904ca097c28980e510220462386c0bb2a6222bc447844f116247f4b2291751d6a02ec10685e90b62121c31682c10cc2199435287b308be2ee2384c06d29fd1c1e8bf886e8deb0a8c21181612e390fd6383891f116247f438488b524c222bc43e83f50e1a1bd470e8de3084659bc0b0834d059a0f8c1dc82c1244d1bd601b917528a23e621fac91f116247f438486f50582009c0598487123e22d493088af10fa123446385e924b605241fa8e1d0846599c6a393ac87eb123446385ed123e22c48fe88ad1132560436e803722ea5914ac295e31a4634848698fef040e039c03683f528e11c367088f890216578a384ceb11d4a45d46e24707891a231c37a820d2c8a0a8c70e46f5923e22dc41b86391c2241f4b2280cb0b565cb47f046f38942120205dc0bb20951bbe2908c108dc705547ec44078c3a00f4035848d24ca114caae8ae7115e22b416d930f22be226429194d708ae03b420346d7894219ea369c185059a4562008c0111601155e00885568da300449c146cf80222642129c01104a503be00880ee81ff004407f424f8022093a361c01121351a4e0088d308d03004457245618022158233ec0112e0919ee00892e68ca70044939461380221cc22dfc0112ab11646008911c89030044a59441580224622206c0110cf50be600884808437004410d401f8022007a0f0c0110c4e01042528d3105f2242c9c392c904aa1a3c34a8697082a16440f04379991e419a17dc2fb0c9a554205dc379017610342468c07207d1406008804103fa0afc8e197150ac10de628080bb1eea0de22b6c01119c114fea0985af115a1f4a05dc0bb1d35140605d85012052207c74745018a02075c74d4501855e0a8c748444b83fa532423982b92b4a14cc0dd4227ab32112a0ddc01100424d7415e8a6703fa01fcb8a8473237a32d420586b50d824b8c2fe911c817702ec0dd8227090a532470341bba096004405d848506f2008403f81bb0a7e140431982bd2ab215b4b9b90288adb55842df4501837618e405d848506f2008403f85011e1a0af4309453f8a7e40fa0ddc011017612141bc92b702923f6401091a70a0206ec2b6803d27ae3e0405086332ab241ac2bcd5cb27b915b601093d71e2d06ee05d848506f2008403f853f0582410205dc379037602ec15c936d05d218cca6484bb08da2ba21cbc69b072d02ee1bc81bb0af214048258021296a15b47ec80dd20e2114c05d8021296a15b47ec907108a653242368471159e) (q (ReplayFast.packedGroup 6 0x31040698eb70c1645b42a941bb817606f431c81bb007a0fc4934902118ca0e8448e8ff2874316c4b12861d091a22d448a867300d600f49348dfb19860e821f8c03d226a22e41c590cf1c86152caae41bb891a3d847a98c852e3231a4a988ef5115e22b44589301111e22648fe83f11bae18e463581ba87e316c463384610ea103360788111019a080c05d83f108a23b4c7718e6718ca472c75a80cb0c7a371a1f8ced51cd2482474440cd87e246c406643f18176161c1f885231ebe1526904901e8a4702ec0de85230be25694634854918ca48247f94549ab4a512c16480290a923bd22f8c6e70175148e7b0920920410fc62c38f53226644d472195a51172433a16fcf9911723bc2088c0f10176044416f83f10b62148c7719625115e4c04b0c8eda8a4702ec1f880f105be06f4094872501e20b7c05d83f1040612340259531115e22b444788992b0a1bfc77180cb0a42138c62a845f127a11344af86dd0e0d0fc60788ed305bf148c16f434b87e2024216fc34b01760b7c8d8870c85bf0b7ca9888ad11325b6410184b1891a5914122839a869712c48d89132822303c424680bb069617c43988ee306420442398c0f106963b4a2f8c0f10b0e02ec078834b1da606f42f8872598d2316c6e386498a0239e22c3c5770406032a1a5c34b0a4718e450b44b18c721c3489a434b8aee080c06582dfa36217c2079c4a50cf503c605d80f301e20b7c14a834a87e30c04397434b837a3b840748483069616842da85ab1dca3b6c34b83f08697120c62a8c590cd214ec24687d30e62148c45788ad1cce371c40e888f11461a4c1a5844f089a147c76d85f50bda3a1c0c694b919e6161c3928588869715b462342df81e20b7c1a5848b01d10d2eb9b8eaa85bf0d2c07880f301763b8401e91971db6120c01e848d037a14c477188b92cfa17a462d8eb50b7a35dc77285b50962034cac088b5115a130c453915f0ad6458c39f867105bd0d2e0788e6701e603c407487570f560d2c05f8eb4869703c4079853b01761e9431f8eb31b7e16ac324834a8f5702ec07980f10eae123425688b7106e3b6c2d58b428f5316d42d58ede8f4b372476e85ab0a451d5e73386811dc104a63868ee681e303cc07881288e3b189c9e440f1852a03c21ead3471de903c605d80f10cd20f5438e81b70e611c7601e9197215a14c425086f58b7a03821eac03d232e19a42b680e90e6216d41ea913e8c6f13b428a40f1817603a48d3863701e21bd42b695a50e3903c6078872b81223d7a078c56d0e3a03c47ab8ef52d6a22bc40e94b91e091c766f38e4b2d6a22bc6fd881d29711c3e31985be8c6f14ec33486370a45190e01394491ca5032e0659644871722e430e848d24ca22d448a867309165b7c395412982520a56b9b80e8825303cc094838b0176451424282950c86532429d871d123e22b48af8ffb1bf9190e1c591451172436a14ac8b9090a420c14a94c91c2d0a5645c8404836f1234ac0891f2cfa33ec456412981e60e2c38780bb007a12340de919702525694ac08e4b098606da094c0bb007a465c24681bd025222e4ac084c3036e190c70f4129807a465c242862d058244f4a0584eb2dba5ba4094829519691cc601e919723ba1f4c069818f115e22b4447915f1132113422791631d6e17b438fc24911e24784307470f871602ec074803d0a761c3a104c75925120822386c63f01210e2e1c586f48be3311c2f846f5942e3d7a2f8c73101210fd6211842721bd0e2e07482c10c5a1214246838b0eb22d7c332438b817617c41c583f50b6a16ac9ec8e5087eb0b046a0862d090a1f4c45788b5116e21f44479261114e20dc226844f0bd217d42f686650e7e190c1fa86f50e1a4d1c6eb470da1be387c3b482de8deb1c3417086f51bd91c366f28e51084e0d340b082a307d90fd66ed934707e9190e1608485249d0fd67128deb098e0fd21c5c48d037a38340dbc5bd090a13ac34082c10c5a5b5c3a98d730032080496686cb07160e140db93368be30b046a0870d0be24d1c3219347237e042c77a470d8a7615dc38646498096172424687d3237e22bc4568103111e22642269585098649aa321c5b50b563d721facc2f18560fd22f8c53b0be20d2c31bc48d0b5618dc256434b891a46fc3e9810b115e22d445688b10c6e223c453889923fa24f4226958522ea17d4ab190df2406109c3b48929069517c629185b50b56450a291c037091a46fc06987d3021622bc45688b10c6e223c44c91fd127a1134ac280530bea3332275c75b237511a601b848d0fa6034c8df88af115a042c4478899089a113c22b86dd28e903ce05d80f308d213aa106c745041a190a088cc011d6903ce08880f31da513ae08880f31dc10d2e1a587a081e703cc291848d017603a4158874b0b6254344579301247a29fa021c4eb008503ce0798523017617c4246950d115a457cb269163113200f48cb806b0b621f4406996e31d6e17b41a186fd049223c48b688c90a4a23f438f95128be348247f340f381e6311c7af454f988e3d92291c0e92e6e44ca25cc4a1090216ca0e2c0070cfd03ce05d80e9097203cc0e284691ca503ce05d80e9091a03cc7298dd7268e30047104469a16a1f42079c0bb006e54c42a788af115a22c491e889923fa5b6402987a50eae4c042d882b10e9605a43a8864908d2149429185f10686) (ReplayFast.packedGroup 6 0x1f40bb84851a9e0c041da809105c50e660aa8a2e85c70ed41cc807d257e12141ea96c31e4e22e417190b70e1e42b21eac0a11bb222e472c86330b7e39341e0c1550a8d0db603e891f249a512400782c10c5a0db21ccc07d02ee12146a78301073202441dad6cf00f90e6608c8ef500fa4afc08c83b5073237a47c78b071f9d0e663168398876b01f495f84850232123431985bf073237a47c78fc504ce0ed21ccc07d02ee5124160800f05320b348b187f7111e0db66b98d36867f1bcc36c4051806e0284036848d00a1091e25081078cf618cc2944101ac7e0d8402e86b5002a32d2028c91f115e22b44588d97001222648fe958500a2041c2ee824700da040440188c91202183c30e930f012614b427342df805207f465a86b50d8217f456141cb8b6202ea0ddcefb2d86372a03ec06f00fa033208ec021090e4bca03ec4f900fa04740dd82df0cc200a40e582c3023201b419f861d24ca22b4679836d1de242bc7dd433f80da072c161802902320cfc1b6c0a107320a5219fcc9f1de253ec7df42df823a06ec01e919f08e60b0c2af41bb823a01f427c863905be3fbc0dd88b9007a5574b32901485bf18e40488f5305be19a41f842df85be080c86780a7891a028401e806d014d0b7e01e86390122046416f843f1f7d0a567a980bf1c85047614a84f8814f247caae88c72b0222bc45682cf0bd633ec004915f1132477440193dd1d6e233408e407d891a2c0c08c8f7109f20f5401481c302321234036807d06da0b0c48f8d972c8a0e6446388af0dfa091419f80a708861c221b6c45307823e7203ec4f908a60f54014811900fa0b0c1b68569083639ca2b4c27b007a4e9c00a8e0304661bc48f58b6f0655157eb70955c86db55c46f5407d8a4e13e431c811906da247c45793010e96057403e855086db13e41ea803d091a247caae836d115d0f562468b030232157c7b8856902320f522b4c11901ba5cdc7c584531f22149c0ae8569072e3e4a2afc1190dce157c7b395611ed11b9e31c80911dd65584774455f8232157cb9b8f828abf114c293874b02ba0aac2af46db9bbe55846ee45799c064e9a27cc579226646c427c436d86da1c22330d3471e05175e007836889f315e480884f9006e15e42eb806d0cc217c4853466189f215e42eb80a100da00dc24382c10c8917c623d891e85c702842a39243033e113405b82e28baf04647de457989f212342bc8b0302323dc408c8fc90386046424382c707aa037456c89e7089e17a42d7848d2aa21c2430d86610d3a3f322bcc4f9091a2c0c0e185788b07117c5234579823209b47ce4547807a15e22a1c1191f3913e627c8dfb2022046424693d916063dca27cc4f90a864f648994543964a04649ec8fc889f3390c2468b031bce046608c848502f213e401392bb0231140eb9b8d4f1c1513e66a781ea88df00dc246891f2c8a560446388ad116209ac36e889923fa5614813805088c3353c79341eb80de03c20c8d0cd03d649440c84409858218b42818ea6880f0b04316850324d909b6b228267071d077e44693c6836f0ba425d8e970d1904660db811900de079c06641b78bae06dc08c806f019a44cc86781732ac2088415e80e8836f06dc08c85d7188e01bc0668f5f02e6077cb688f3283bf55840ef41e782e65b420dbc1190bae01bc0668173036e077e9ae80e8836f367c239846d025605cc0db81df0b4216bc0f88409087236ca0efc12b091a12ac8ee88af030a223c0f3918d1b4610220dbc6e7117255848a281b702e6123425591dd115a0614a0987f303be079a08cc06f019a09b42eb913302323e343d1411984da175c8998e43038602cc04890cf08c23d4c08c9134861b0c34a79426d82e6175c22f826d1f1a1e8c514815d203d09b60e185d7012209b47af8dd71e66101c1e0426d82e6070c2eb845f091a01ac2f8826d0d422cf448f96471b2e5b7c46395810a86091437e84c50a8e544c221846f0b0509b60e184f901d21b6c6968d2904d91b6e33481c3078113e6334806b09f21f4c36d86e7ae6e436a36dcad90e0117c601e8e211ca622e4ab0955d1caa599407445d780de3324066458d89ee1bcc3af458782e64dda2c1c06b09f20e3a2a9c0911b9d152eab08dcc8a470aac0ae8af684db19a4101826c823319a431c95610bae046228cc53905f109b601b848d095a5574463958104da22b467d91dc880f024403780cd038602cc2308453080e3bf4234c58324c911862469265115a2264ac288b123fa22bc447838b1e5e113422795e32c8a1b74ab180e704d622ea1d0cd972c8a099c258411188820fd453a40cd81760e8407880cd02222ce428c8e66874303c40668ed302230e8405d81110b1a54c2088d57101760e84088848d1802453c79943a18bae0e8221fd6652ab90e868a78f52837702447814111817604440dd91b10a9106ee899803d232e44ac27b9011226e06242da91dc8223453c05d81bd022200a433482031ebe321c1648c6903763bd428685f0837754c445891fd115a2264457888f0b6200dc397844d2db2113c02984c90db504467a99133090e0b249278203090e1a4c1648e431b2211a42da85ab226e10fc89540cd81e202ec08880cd037618e47338ed31dc60e841c5891d1b8d0e862d89625115a457c246964d0c3a22d448a867300d622bc987852511324c0401e919718ca))) (q (ReplayFast.packedGroup 6 0x14403e8639274609b475a413581760d640c88639045202fc0288eb518b601f40208135004a04dc2e5805d123e097413a88b524ae498412b81ef059a0c4a0c8c0510322065c1ac419186b206442d18639045201f40288c5b1dc65894457888f278e19220c8c0511da503ee6e480bf1cd5034e24186270d320ba415d8cc12d762b546da86e904aa080406940f189060642073c5cf2a3503762e4827e81a70ba425d8613248102d634c82e905764a5425d833104aa10bc21c8bbb0d1a128439c878280fb03ec1fb80f101ba03a405a82fd00a23b4c62a8301052e070c24690af1cce01f40d284ac80fb01441808297215e399c7698c5518b2070c03e40b581ba03a401b83f701e2070c07d80511db602d473382fd1da658cc2d18521115e22c4069888f23fa18248c680531dc2039c1778ee285fb0374025845f07ee03c402880e912be00dc0d985f11cf1083694b82fd2502129400a84d281cf097491e805118b60c0414b82e701ce3b8415d82ed05e20cac00a84332c81039e7ed80e712ce173c77241cf85ce0aec316916e834702840aa80c0816b01ac01b848d2486113c05a915f11320d0c0e7916329ae5844ac287d30346068437e82490afe22bc458886f23fa19b4029921f04d24eda05ad243089e113436e806b006e1f7445695e300a658cc13482072aa2002407180b5096e309a0e7d15f113211d4a6b40e7841a38c206ec0e907ee03c407d80511b8e288c06e8edb2e6e3b8424a8ed301ce3b8c34c862709ee128429f8ee481cf01446e38a23092a3b4c2e281372e6e3b840e180e7039e3b942d78a98839f316c18082971b6206ac0d889371b71039e24680511b8e288c01e8c5518b21a7448f95811dca22d445684cb0b5e229c8af889923ba034c50c91631d6e1834073834f039e19c43d0449580a25cdc77085310b82120c01e806b00a2123415d958109862f4473c8e870142191206ec0fb00a2288c1fb80f101ba288c0d98e79029e3a1a0e9c2bb03a50fde07495f91875074e1b582ed05ce005404c8095286a289a07dc05101f63ad407483f708fa074a1fbc3f701f6150a0e9c52d07ee00fc97c80fb091a34b43db845f1c421254ac284e109f2433c9f18f9d03a604bc2d08515098624940ad8ff289f313e492f90d48a5b11f41fb80fb0a5a150e05d8a1b219e123417d875921be0abc7f1452d87ee03ec3db943321aa13e48679633115e1facabf8ff289f3123417d875921be106e15790e087ef4be486d80fb81f603a206eced301ba3a1a1d0c0a10a8d03ee1fb956101f601441d08dc70546247c456889922be22d4930967d0bda0fdc27c806b007a458ca6b85751d6e0d0c16782d30dfa183c0768901083621d227cc3f701f60144771942f1ccd0fde151805101f65b0c6e3805101f622e424684ad116a4984ac088af01e20fdc7338ed32866132c76d8e791b1a3a1c12e8709061e0b3427c866e87ef014407d9561117214b424684ad115e2074ac084c30cd203c473394331db60fdc77286a50b52172c54c43f789061d642e683f70ade15ac7438e79029211dc28f80a129824b1a296c0911cd10e6e246891f115a457c44c91630aea0b3c1cd4503854a332a07dc48d01f6332a093c139024e400a1eec3dd062113e60c2825688f70144771446f85ea06b412b443f830a4b1a21dc7e9094200f48af889922e2535c16681850d1e4d44968441b84ca107c18a43f18b6a2c8a1eac62711850f0615285af16450ed61528b22872b00f48af889922e21b4ca6b436d891a591448f8ccb115a0c0cae7435980a2371a16ec2ad199507ae1608080837702447aa41b7803e011417f413f8efa1a4208cc5210b4622ca03ec43b24c9014608c807d090a467c028411983d60144976807c814f09540db405180a23fcc03e971b014e070c0f540a780fa121405d817725d6046403e80bb014e18e40368051091a04fc0dd852b05ba383463d41bb8c723f6c1ac413f823201f405d8051014e18e414b8485027e0b7463d965d0b7e1bcc637862f192d04fe09f805102aa046403e80bb257e029c31c855302ee121467681bb1a9e3c6a0ddc037014201b4246918d08f62234255915d113211d4a42414f81420f0208cc119029e01f405d8177014e0144242838b2e6e353c8424119829e04fc050807d017601440538639091a04640aa854721a9053e03e80bb02ee4afc02880a7090a140a09fc07d017605dc24292eb027d04660bb8485023104fe0288542823331ec2508395002238ca053c07d014e046424281c300de467c0784119814e070c03780f100a204648d882e28233014405381c300de03c408c90db1ff61fdc40e8189029e3e740508d07027d029e05d80a700fa05dc95f8051090a080c6cc944b080a388a053c07d017605dc24280a703764bac02883b505c7024479a41bb82aa028403e8177090a151c975807d00a20ed486b908318f60d34261863b0181029e05d807d02ee0144242811906da4bac7cf405180fa5c6c0f582e300fa05dc95f848500a2029c6a78037091a12b445891fd0c720c0404881bb00a618645b240a780a20b8c03e8177257e1214ab08d4f1bdd0146171807d038614ec053846f2d860142053c2e30c7201f40bb92bf0602121408c8d4f0db6029c048854a814f00f430c9561014d0b8e171807d257e0c041da8dfd01223c1c45c83a085c7) (q (ReplayFast.packedGroup 6 0x5b2088c01d218e044400e93e71c71075e22f81d6822300740888e0f08be0afc1548a5283af172c7fa8ceb025e13643ac91c4822305b400e81d708be415c804814d28a617a4177811083af0db40b686690b96098c18d845f0cd22a0c0eb8d1b003a1fa43f691ad089a113c67d8f4a84c7172c01b8639016613647fa8ceb025e2f443ad834104620aa493e807327ca4654af985d30fd2098c36e88990c6a17dc46d845a8703327464c86ca86db14ec0b643598362243a1a5c4c7099a215215ac5a51da105b600e816d221d075e00e8fb282db0ad404281d7011e05b20efc4a10d1e0954a0f416d82da075c15a801d1d96121c1638cc927662b5482b85e90dd216340ef4227833e14420efc1df16b21fda0efc03d003a518c7fd900682db077c0eb82b5007a00747d9958b09961fa43f7915f231e458c166816d016a415a0b6c16d0dbe445c1ea8b412245077e0eb8699056a189c00e8fb31d96132c0ef82c709420edc5139447222e17a439f81490a42089a0ebc1d7065f007486343198312144215ac1d7003a431c2548f4a83af0ad4334801d065e04d488781d701d20a94a2094290fd21fb4167915f113246b4a6b803d003a113c2268eb70aea487c26280ed11fe232c273831920110cbe8d88301003a4f6422f8285044a291a195c4252cd50ad631c82b5003a3d2c00e942f1c724f9c18dd3f301d10bf68eb835283bf504c0ef42b581c20ad400e911e85f7510c9c44225844a38e2171c3f507f240ea15ac29b026908968c090c6826b007476540e1803a3d2a065c38123b2484203ec487249d0076070807d003a0e2c112401d803a01f41f3813480fb0384065801d00fa080c1b6840481970384065830100fa080c20240cb803a55443f58073056a032c07042b585520b8a124c2a92589089600e807d0406123448f95812cfa22b436e915f1132458ca6b857507fa092431a921f05ba089207dc5e90635038600e80e101f605646fd41d7a3860b3415494288197007401f80cb003a01f41018a1b071d06f61298b4e819700dc00e806900fa080c24684ad2b0259f46cb88ad19721b7437e84b10baa226406583eb2bbd038600e80e107ce06f40eb80e10c7209d60488f3283af007407082ad03ad095e23f8394837b038400e82b51c8d04d62468134834b1d1c34341358c72024416e87b681c300747ba80cd81c2033486d88b90e550386070801d02520334334822900fa00942468ccb2cfa0a842f481fd23860d4c09a944d046d04d60fe862d0a661402094c0e102520334334801d05f61d64352801d091a332cb3e82a10bd2529a094c0fb1fe2007207dd1f70039033606680e19eea0072066c01d019a038472382a921b5038600e8b61045201f40708d2f21ba05ac13f8f9c819b03343958229003a01f424182fb0eb203ec6978f3321ba437c40084a50d26189c05d84410aae15741fa8165165903ee40f801c819b033400e8b6101c205c486740e180fa080c1cd40cd845203342a7801d00fa3d8489a8dab27c614047e540cd84521cac00e807d285e321c7a993e304fe3bd2028c4510c79007607d8135003a00f48cb80cd00fa014476d955d0a6216f407040fb85fa007404281a481c3038416686be803b095c0de801d0c7209d409a81c300fa080c028870d01223b7407d85ab065e5ad200ec27500a204d40e181bd003a18fc771401d84ea014409a81c3025209d4066813500fa01441958359069602cc26c8131003a1d643188a6e803b012c0e187a90d4a0fd42208bd717b62f4c55b84f50a162f6400e8bde86b309d4066813500a2117c54486a50b922a0c2d58eda869712340668275026a070c028834b0eb2172462795808697070c35283f50663110453c432b80fa014422842fd84ea11ea0dec275026a070c02881bd0c723b8c3868e66837b014413a80cd026a070c0de8e670b7a14c409484a3090613ac95082f9284e0fcc268960484eb0cac17e8274865f22bc45688b1111e22648fe834a865709d4250832a84eb01f4ab880511cce09d4048432b819a14c437a4275819a04d413a80510ada00f48cb8eda86271a148e1427580fa01449f98e66819b04d40e180cc81f718fc07d426d8df61bfc2c2413584da01f4ab8813484db02ec13a813504da247c456915f29ae061444c8eb709c24b4417ec0511db6247c456915f007a01449ee8e8685df120c34b871c84eb014476980511d6a09d41368051091a12b445688990aea182475b86ff115e48f401e955d059e0b3431c81350c6621b46c5933318aa3b6c271844284eb09b40288ee100fa12342dc84ac84db09b431c827484db0144770805104da399a13fc025057e1432136c07d27e604d60288ee3026a02ec028827f04da0bbc733807d04da0144770838b1b8e09ec01e955d059a0adc216832e85df014424680bf1b8e247c45788ad1162117c447889923fa1134ac292ab2bc509b6028809104da3ad213fc0511dc23b4c02884531d0d09d6048825780a2399a09ac13508f5065e17f922d06ea1fe209ac135017609d40cb825684eb04d431c80bb00fa080c0288257071e3b4a12bc35904ae06960d2826d80a222e47334257826e01f402882c504f64b4c2288e02834b014475a41918c56146209ac1350176014477181911da6065e025845f0b9612349329581115a22c4261889923fa561495495e28323) (ReplayFast.packedGroup 6 0x87c057956e80c3032c012806100ca4b8a09dc13b0d2e197c2f48db50106134a09dc02d057e04ec24186270cca0944241862705fa0be2128c02d0bf617e4041825085fb00b424183132ab509466a6927c827700b48d8813b09520d9c01682fd04a10e96012857884a300b4012825108660fe2128c083005a00948828251092a00b209dc083074a00b417e808306ce00b42fd84a902760d4c88284ed04fa0944201843c89db09441a9802509cf0e4c98b413b804a59ec90d95770276503a25fc425079903fe25f80fe89c7189c2368651136d12a6313802d09c612a401685fb0bf2138c22f84830106101c381927d081a2a22203c40723be28941eb44e388be138c8eb8438874b0a841d2910489c7138c0418407880e44121d2cebf21e242a487c40fd874a03f2271c45f005a138c1b382030c7219a427383af144a1b3435b91ab136639ec30a8a850b0629741218635150d139e8ef83d7951a29a41eb8a74880f101c54644e3810617a4269d0e721e258ec87c4335944a59ec19a40ff81fe13b2266c08f1d7d12a624180f4870b0e1435e881b06a512568ef83f884ab095424a84a91b5e415225bc32f1be23c42258c5371369095612a893920b912a62d685a520a512965468a830f3629d224ac5b5191e16a482f448da22e40247a58fb31c72456c76540fd95fe03f41449153049a1a5223dc025262d031e0638475801a5cc205ccaff075602e222dca7915461e4c55344539352094221cc35300590f565528aa30f3229e21e3c3c707a90f365e68bc7079a2f82219c39306a510be0398ed0885b0afc32f43c9959a2c3458a83c9161d094655582511d3229ea203ca8b0f162a3a1e9c289049a470a1e5c02b27fd0f1e1e983cb078d0f4e53283d314e110169d596a70b26096214dc29b1d950ff6407866707920f5c53243f983fa0afc11d40b181622c6a10ec21d003d02e607e828922a602e21f5c3f907d63b621fcc17102b2405a1fbc08f1d950ad676382b51d910fce3ba85c70f910fc65fc8bf50f262f6a1f5c15d1d190de61bc83db16522cac59a893f15910de65768af915d624fc5604367aae200b212ac36706f100b601680e881a7042c018854c805b034c041802d1c59034e069802d01060954142845f217e099c1518a34862f009c243807e81a7034c18b43d5949a293c1e28a5083c33d2c824911681a7034c07441df855241fa0ebc19502ca04d2069c1d703be020c0f0848f01a6140c85f41e183be020c0f040d38c7208a406941df81d2020c01681df09520f5438d90be87ab020c71641df8106077c75f90f1010600b471683eb1e7e51043f4915f09260f048f782cd21f20f5488243eb9e7e51043f588af0b46123caa482670fd2457c18096c501760a1488285cf1491077e04190f1005a020c75f83eb217e020c7168ffd21f23cfcabf87e922be124c8f782cd0c4e1a640ef43eb810643c40418ffd2afe056c3f490491e7d0ede5228096805b50bc01643a782a2062424e85a72e5a0e2e417882d103a457cad841bf837e5a2a1b6c169069a4e6c265857c863316d42d590fe805b00b418bc08321cd00b60418f3f01d2020c0168255062e42fc16080bb0546108c14390f10ada36d490a81b908822de2143c5b1050e3ff218bc255005a020c79f90bf01d202ec75f82a52882108c0b2831707e21fbc166910510660f5487c81950b56075212ac69905d20aec25d93f904aa08045dd868d0942289c9dc91d70eaa180a18bd4410fd2457cafb81891ff900b69ec802c85df0aa4854429ba21e448c854911684ff132c9b94263855e0aa478d41e582e25bf205ac2af055241e2016c08321ce02d40418ebf01d2020c2e582af1e7e00b48828b230b5207862b690f8805b189c34b8759005a0db205ac08321ce020c05a8ebf01d2020c79f90f1217e020c1e0910528821fb440587e90b9e1a5c6a686390452189c0b881e51f4e3ff482481e083cb05c4265834d018202847fe41e1a1f2128402183370eea096493b87c90e2e4c720ebc0831d7d010e0d5804282db1acc18b40afa5c602bc00f414789960d345b180c08287121c203408381060c0414b80d302d904d62d697088223126401e83188107020c8d8826302da044400e8ec9026a020c741852b1d2a06346268eaf2346341c0a1882122ba1fec4168ffb2e42398c1778ed0826b05b4088801d028e3b240eb8134828f044400e8ec9026a3134628827f010504d6088801d010639d40a38e63026a3a0a0a3d3f3010504d601e852b0142067c9ee87f7103a341c0a3408382da020c088801d026a3abc14d8f2c826b189c24181110106078409a85bf003a0b046da8d4105363d241c58dd31e223c047a88eef021610ac0f2438b82225b3c09a41e1810604449ec801d03c2398a041c4830c4e16fc00e83a7044a0a140428083037228dc19791168107007488b83a703ae007411282850222189c1c5813508be2b741db82a10106003c15083e11ae62e7a1dbc01d026a089414282c108be2e321d3c01d02224f6476543a1a57e3b2a1cdc4830582175ca24438b829205dc6e18e8315a239d2197c195074d0446131811107160cba1c7c16b07410e2e07082a900e600f43f4915f003a445c9ee900886db120c32e85090ad50446088816d03c3120c0f0431ba72650a2177c4830d2614d417786970bf217ec59342638ada))))) (q (q (q (ReplayFast.packedGroup 6 0x33240bb8fe907323e4211ad1b103f7007476141df8b52123c0e981df02863aaa0efd1b11dae1d2408c815d1d15074e38284ae83432c7c771411383a60292064c0a5005a074c86e40a58f1200b411a81df014a35ac88d8f49218a032416b9099084a0a8c15a8ec902264afc56d8e36822743143c48d6b019242641518425005a0b0414681fb176d02960a181df07520eac11f82ef0342398c212835d05aa0b441528c3b0fe21fa43f69261101659ac18a82651e0201a411e915d093605643a686230226066c05294848227374c63a8c79038647544028811074a3bbc089817502562aca1d2c34d01420d2c060435d874a398a0d0c1df07520eac177849b05ae068421282a32cf2067c74142ef8f120eb416b8425056a31340648ea2856b0aa41ae423f87560ea40ef82ef056a3d1c11f8e62856b1da43c481a11d8e0ad4b3a8949260213bc7fb41a185ae126c3b4803f054a51049a694290fe21fa4132825f24c224548af831114da19dc663841d0dfa176c30881a1276d0bbe1d581df0f120ebc0648ea305de425a1d7cd6305de31321d6cc7701923c7a1d5c1df046a1e2414b80c91d5e41ec1578f2d00e61fa4af48fec8753077c19942c5803a43f20efc14303bd0a3624382c10c5a1bbc33192270e6647d20efc28d1db608d43c4863904520324146802d227a0b147ab82d7074a0b5c0ef8379884a0d766b68072858b41fc798847d1d650a363c486390452032411a802d0b52123c14682c506ba2c7c1bc8e66874f2fe466a8bda86f3123c1bc435d805a08d43c4863904520324146835d1cbe123c2d484af115a228c6188e7e86bb0b14247841a858b08d43c4863904520324162801d1d410b1624785a9095e22bc3f5801d016a01ca146c48f0b520d7414682c486bb4214755835d1e510e96a2087f124c22bea1bcc2d70c0d0da600e8eac86bb0aa45914345803a41e2162cf37163e39aa146cee30b520ed400e90c0846b050c1628ecb058a00b411a878906020a5c06484830f120a3476d85a91dc61da46874333805a4482162c78906020a5c064835d01d10a36919877f240a0a3211ac2c50f120c0414b80c90f1208d2077c5a50e9203ba162c02d06660b1476d96811dc50cce3c48301052e032401682c5066644f4248834521460d761578d74868b16bc0f24333ad0244d400e823f21250b163c48cd50efe4814b4d86b507aa0ecc199429b9ce2238c618423f855e42a211ac29b01d20abc76540c98192121c93740cb87e21c543ce879517f9032611f802d019207f41a982bf2386102c91682ff06ea0d141a98733046a47d4065423586a61ccc15f91f5161208d2065c02b019508fe11f8483005a18b4aa6876e847f2124162802d019248141a991c30e660d7411f91e523ea08d21aec3530e661d7c370845a8193032424183358c5a0afc33140c9a36203241b489b3005a5bbc8e14253a246088e00e910481930e9415f8369005a03248e180fd84e248b2064c02d0cbe17ec06493bd2dd103261b480fd004a0cd4016865f0bf6234c1d3822306a6470c20582ff070e0e241ba835d04a6003406380c907d607041bc9123227e046489b43a788f603f21b4c4cd003a0fda19ac65f0bf60cd4016865f0bf6486c1b9837506d10e9624382c924410e8e2368d088727139c1a9436985fe470a1b3c5c31af9069615581a48223054408843598a4e0e9a1a2c48306d108262e4820881ff19f4280400d801a03fa18ec47f0a510c4e24183ac8613120c275423f863a08fa182c4831e790bf637f8d2685d701ac58c42738dfe45b2128c02d10d9087e37e8442827700b4a0540f580522b0a041c06b0689019636881c080c305c407a402d805a18e4041806500c2189c0fe82bf1ae503d60ae8e8081df05c49cb40cb86a627ac1fc40b9884a29e2032c2291a750186016862702761284065802d0c4e018407a82eb00c300b4032821f0172018409d842d0cae110423884a1005a17149518359074a474c2cb956e80cb00b405c80610276138c32d87030efa1de4b1b806508f601940128223074603bc9af421f8d320b1432f40b9805a02e4354813b00c2128404186270882171410f845f151a2a0c54587972209087e4d98a25248a0ebc35b8e7b197d02e601680610276128410f83ab01721a641e940b98c4e02e4162831d04e6502432f421f88be00b403080fd0d32094432b8235072610e207ec45f1511018609d84a1005a189c03080cb8d2e1dd44db842c80c303f4016808300c2032c0129105092a114a065c02d085a018617e80fd0276128401686272bda26dc06587792c6e019409d802d0bf217ec313821f005a04ec25086272bda26dc3bc963700c2020c18283d522090c168ef850508ea4b32030c06105fb1944175c02d02761284041862705f235342584061805a03f409d84a10c4e57b44db80cb0ef258dc03280fd005a04ec25086272bda12c4030865b05f1018625086272bda018213ec0bb208903f622f802d04fa2a2407e82bf14a503f609d8a8d14ea1a64250862707ae477c07e8a8b0d061e6452e830521bd0946328802d0bf617e409d808304a109f609d84a10106189c54486990b0629d4546827d0cae441417c84a50f1e162c547427d94a60c2485f4251880e0bac206421f8cb612e2031c935075204ac031413b805a0afc09d40af8b4643e2032c02504fa) (ReplayFast.packedGroup 6 0x194cb2785cf026e07bc0d681a9277e55bcb4387130e2e0a0c06d95d9049a02b42f380990d961d3c1d140f78046173c09b834703d207c4840843125c64d7c07b92772ade0704126809908da11e4765821d05422bf210ed30b2326130c2f480d92d42197207bc023070e03dc141821d01a90e662778f4b1d9601c43f4915f20923fb47fc914b20190e0e6b4807680cb10c4032408d893a169c2909619011a233c30e90a4811b0654290961902d2233c46c915f1146429441b94632c9a02342c4862103aa00ec3b683ff084108860b9812b16a20882032d42300320192117c35b218d0436086822f06b7007485f422f821a431a10bd261122a457c01c41dfabd21fa4a1f410d821a077c16841f58b56085a0efc1df03ea1214609822e8663558478e422f866208bc1ad822302190d6e0e981df012204341ad81f486d34c7c881435d865e02221adc5c9257e0d6c2d5819503722e1a1add2bf01750d062d580ba83eb07d4117c10d045b02440fbc01d1e7d07d608681d3055608fc00e80730fd257a47fe410da23e074c116822e820b02840a585f3069a19fc0ed83e303ea07dc0868105077a0eec1d28804802f187400b422f812212dc0dc8a42845b08b40ef81d322460d041178fe51d950d060488f4b00de0ab403987f10b3a1fa404895e9091a17340ba8ceb1fea136409791c121020d0439f87b1262a48ac0f484311a16145c202900c845b02447a581df03a64afc765812d0fd257a480440e181c23ce210bc22d2c49077e10b81df05a1086e09b85cf210207a40f8843125c64d7c10d80f72add085e88f81df83ae077c10b433d918e1dacb23433980520af40fe8a6726ba18cc03f817308da32d474b86b5136e03d2198c445216a2faa177c76115490b563a088d5278d08be1128285088a42d45d24217842e074c11f848f003a08bc58e42179d96443c0e982ad00e6024403487e911220b5487382ad0c3e188430e84630a42085c15680730a421fbc8c787e91132457c3f8888102e21d2ca2f8551099213147a59429007a535c167857b08ba1bf4aa242d58a425afc84888aa85a3007488042c5803a43c2146c0e9069a3ef2122c37505fd08fe00e8ebe845f168c878421782e246441c14215832a234206fc10301bd003600c800c83bf0aac15e8a5883b3124c60041d7a16a2a720e9c0c9222d07469bc918709bd00062f9800129560ce419e8216838b07140ed4001854e17cc0004039855a187416b849f15be1b948bc89412296331cb388675048a58ac01c8401276d06860c48b7a8227424c1a68faa817300b4881405f803a440a024c789014a012402f81a101724154862842b0882121c160926f176e0a8c84c40b98f1202940d0805f022602e42da81df090e18b416081d30735044e05287890ba202e42da81df00bf01240528113090606841638d4100be41547d8842720aa0584ad28e37021600b488d900703ae074482a81891e9218fc87241d7905e2024435919f2131017e0d08113009200b40eb82c71a825694213805f058a16d400e8327116e20dc0ec8e2b02163e920ebc0a50175068602481a1222d06fe24f94ae8343012405c81bf02ca06820dfc049017200b489e822b0343007475e4113814a1e242e88255153102e60529069009302e405281a1037e012408981d70f120fd42208769090600b45f192330efe481432e86b50d8245420ebc1130ed2120c3c4802d0bfe11041fa8be2822700b4865842b0f120cc2024c1bf034216b405c80a50f1200b421380492b4a0b1c6a081130ed2126c0eb863f1f4608547fc41d7858e3504016933f096e06e416a828c8227350471e8fb702c208fa024c2bb037e029405c81a1022600b4117804902ca120c3c4802d0bfe1da42d681d705a22da20ebc02d03ad044e05c81a102263b2a16ac4830bfe2b5c168c56524410a3625b81b9051a33545c1411382263d2a146c4b703722e2a117c4270b5a3b3c0b280710fde20ccb85818d201906fe0d085ad014a1e242e881df034202e421380a50f1217442d6802d051a121c16385ff045e444c3b48bdd268e3d1c0ca81bf171508be3c4802d084e16b411781692b4a00b471e823f847e4d1c7a7428d834202e4052910f051a126c3b485ad005a14840b48ff7119e236445188910b120654168804902d23fdc46c88912a510b460b480711cc50a362d6802d22263b3c29081690e924e5a11fc1952d8a51a409a422f8ed20e9a0d0c0a520ae02e605281a106021e2422080b883a7159433141a1814a1e2401681a103a6120c11f8369017608bc05d8483091e16a43c4802d051908be3b4844107ea2f8c3c293bd246648142ff83730cba08bc168423f814a074c11f80ba85a3109c1e6428d87ea0b046a0924f1f42389408581611a4908fe2418dff127908d62138f4483a702943c485d103a5077e22083f517b5075e2ff8bf883a716a454c41a1814a068424785a9005a41cc0b296fc8227075c0b290d8814b029488b80a50193007487c40a5819202943b48789005a2a9c3c293bd19aa1dfc902837306a61ad41ad84be814b044c86380c9014a1e2401681d30f0a4ef491992052d3606b424d88c70bd20e8c95241d3ad0203220d0c769093616a425796fd115e22d43f588a700e60f841ec879e81930ccc064802d03a600b40a1848f0b5206820e9c48f0b52074c0ef82351d56)) (q (ReplayFast.packedGroup 6 0x6c06585cf026e008431981cd236a05cc3f98043254642040d8931d28464d7c30b825081ef019488b852101c33ecc0b7911f216a1d2c13f40658b9e05cc3f9908100ca07c2065c6a7005a1a92057c7f1042e1fa204bcecb012e00b400d86a50b9e02bc00d82a9005a44848878caf00e61fc493087e9286600b447580691b1a097414595f3061e1aac41e866d152e295c2a28655154102be765809705523d2c01680630636439a04bc01b0d4250bc04b8ecb00361a9c27782a91e96056487340a5a16a4cca04bcecb221e0aa403987e902e202ba00dc01b06b6431c00dc01b005a025c05280cb01c250cc00e8f3f0906017c93782d70926007495f80f71d42540c57d40f785ae007405a83788197006c0168097014a050c07b80252866032a07bc0e1003a025c00d80a5286600b407b8e611e3a3cec7a185af025103de0708097047e007409080f7211504861528e4681ef124c00e85af07825bf40ad8fdc81c3006c0708097014a50cc00d802d004a025c065c78923860d4c0fe82bf0b8a03f420782330726477c06540e181c2050c00d40e18036025c0529433005a3b2c031c0e121ce03a407b91208037018c00d809702424afc3c4801d21e61d843a48aa480c7018c090c12106b6006a090c1211dc20484623801b003a3d04249813f803a29dc665412989222c7a090c2ab003608fc00d8c47003a3cfc723801a81df58249a1401ba18e447c00d8063812e4afc3c487611f35006e00d8c471e95006e03190e901de3b34154942900360b3489284a10359018e76580970f1203bc031842505561d1c177853b0aee070c0258e2f00ee1fc42ce92611102229c54086470c960c5418883ed0c42083c12182d3072209bc425885110a61c6447489330ee216dc98187a080c703bc01180970b8a1e2421282ab0e8e048459990cd1fea33ac23692a30dda1d74396894725c206c48fd80cb176e235c27d8062824304fc04b40ef81de0484766911921d23ed41c7900a824303bc04b812102523a0c764814f1d7104a60908425010a04b413c82b51c5e1fc43f48129059a22048d083b9034904867d88e7503be3db2077c0ef012e1e240909111012e1e240eb8121804604dc09041d781de3b1c871910d025a00f43f4915f27ba4012077c09703ae3b3488c852101dd075e04b87450a7604fe3c482ee812f025c111813e812f07940a18097286604fc0f292bf03c2075c00e8eff1e762c9477641d7812e079495f81e1027e075c00e90bb1fd62c947ca41d7827e025c0f281370b8e0084a1981d700be0b5c30c8a61005e265c91693a683af0ce40eb82d083cb04fc111813f003a42fc09f823f012e04fc0f2802d28660874123c01d1e863bfc53992651e765364457421d8e0a57d20f2c21d03c9088600e8fa6843b04fc168813f003a3afc411813e83cb0d6c09fd123027e4afc04b81e1221e3ecc592900883c304dc2e380210fe6307c8da804302e608840d8846d08e64a8c0f8908124ee4d7c126824b053e3a5ca1a956d10fe1f0209fd0c71d960aa409f41dd883e0994185413f812e04fc19994331e96006c87341598eea171c24c838300ee06143f48257123104fe8638ecb027e0aa404b9433224205647a6801b21d1056604b94332242171409b8577038601d47a5861d055205640a480770fe21fa4930891522be19cc8a58d390071056616b861d055205640b58073160a2bcc93887f1051e498454f8b2082b3012c0ee815903c2452c7fc41e185ae0aa43fb87fd247a49841ee8d0a83bb2d5c0ee8ab283031874278413f827e025c3198181027e025ca1990df224e44548768ed11ea20ab424c843b085d060631984a128661dd419b825905ee078444283b1030a13a40c086bb0d8a1b1c69d8d790f7a2ccc63b8c4d07020ab40b5838283c31dd42e291111d8e430c6b190e31e8e13bc0f282ad1cee06141c141c189320e520d5c36725d106060d585c50d5e128420292770e2e0fca09fc097027e50cc250853b091219ec29b8481016606040d682cd05e60bdc0f081e51da225bc0e041e58b8a1abc3ba833f086e3be41c641e1816614ec35d8d7909be1d8c91d413f812e1714a19813f1f6a39d47cb8fb91f463bbc156877509323db40ad863300ee0e543f4413f8a7604fa0eec5710b7504fe04b8489027e07f4250867b0c66010c2e286af28660c7415081ad059a0bcc0e08775067e1a2c93b86c70c2907068768ed128523d420d6c6330bbe468209fc6f30c66010c2e286af094204dca1982cb147a091c8c582010b66136caec8355071a4c7409f4097821a050c04b41299e9e4034af4911a815f07848044097815e088c04b40cd80ee466418540af821a025c05787591fea033475f8639025103362e7802d11d60c92057c0af1d7e18e406640af805a23ac31c80cd21e202bc0f241a9a1e243e42d180612df9025e0868097224503de152801a812f025c8638ecb0b9e1d647fa8e2f05521d64241892d0646464a04bc5cf026e025c0c081e9030a06a407b90c683533b1c7418b251ce903de1548df6812f173c09b80f7012e445a07bcc51197a359c68f823102b6130c056c2a92615025e01185cf026e00b427780f70732593cb6980410516194c04b81ef035a06a49df956f2d0e141405696dd0f0e0f0c3e38659078d025e21b81dd012e0254236824d24de0a0a056c0230082) (q (ReplayFast.packedGroup 6 0x3b0208ac01d07ce0c8475e8ec3025224f207dd6b50f9e22ba073c2d101ce02ec1f380fb022a083477141158c3a123c1f38ebf1cf23a1c036852b01422d4c98788ab11362094ac2857b02aa521207dc3e71db5039e05d845f02ea13642e5812f19d6147407391de80c3038c07d801d00c2440400e83e7064255c4761406181f60074880801d07ce06c41cb80610b6a3b1207dc0e3052e42bc07d90af20e103ee1f38e9a81c7002414b80e3090a04840f18115058e35040f281a9005236640a480fb021606ac49e96b50b56423c2f488b7188620dc4888f08835700b463f8f5b167e06ac7ae40fb9de603ec49e41a983ca0b1c6a08f572d6a22bc458880923fa3bd4a288003021606a20f2d5251e29045607182b90012038c09081e303ca350408a8ef5021600a40fe8f57127a5ad42f488b1046e47f435641159a82079408a81e503da215c49e41ed9eb22ef479141159dee3bcc08a8ee883cb0ae451f8f1483c70484071800903c60ae401891971a820794a58901883cb00c48cb8fc283c7038c15c800901c628fc05d41ab8b6a08d4193412183ee0024071812125da14c405d82c71a820ca40d5810b01f106ae00e8f6b1f5a16d4859412181c60ae400480e3024214c42428d410dae007497680bb1f5652c4800412182420ae46a0801d25da02ec7d494b11ffd004624281771c6631ec37585c10a6212842df92a103560042095c4830349048630e849124ca22d448a8673115a457c24580312c8e03e4b6f955d246a03941ce82db05b245a202ec70303c5002602e9347001104562f9893c801304540f28009005a19a4090812b2026215a095d63b1ead0486ab8802d10ae113c8d688b1152a048208ac1e50012017408a812b005a0812095c02d216204aa08ac115001107960048f53005a44cc08ac1e50229002600481f683c312ac45793010a4e4974384400980ba0b140f681e1001246c4095400980ba0b140f680e9003a0a1c2498ce319be00220f0c1e120e639bc81041ed83da07c48d88f8d040b2b649e38fc883e303a40f693990386124c6ce8da1001107b60f081e501d23e3456c93c71f95079656c918c83c3124c035861d24ca3f6cac088c72dbe22bc45a8541247a245462f86730c81077ea2884ce80bb0174016823f003a0f9c88041298be604a2030c01d2ae23a842f98d0280bb038c02e823f058a0b4402f84912a5602ec00e81df03c222bc3f5806100e1078600e963321f1077e0d78094836f007476040e3811e08fa004c03100d612b4463964701f222bc456826904c2081c447915f001248d430080e30a26111a02ec1b726120f9c02e81d78b0200747618c4518923984932806b118e56044578fdb0c8248f470c41b787ce06c600e8ec309163a820d6d31311e506a60ed80e8834b1d6434e813e82b34c9cb759316829f4c9c1729338823304e4548408d82d204640464143803a38b209fc62d225104ae2a4907082331d1408c409585ce0bb400a8094825355c47504121872e3d8a08ad57101d103de0c2972681eb42d42228a40818f340416b890d10c2137205ec74b0be6536c05e889508ce5c4a05ed59929b5018e0b485a700c502d6164944b004a470c0fe80fd04e205f406381b680c706543b9924680bb007475d4043804a55bc02e401b80360d6c863801b8036010c95f823f00860e8400dc043016a018c0488483003611bc31682bf06a604ec065864f0b9a4ff4154892c816b018c0128043003602f405a81f7008602d4249802d257e04fa05ec1fd039a032c35085cd017902d6031804303fa009400d81cd0196173405a86a1017b120c31682bf23861d6409d944f04e20bfc2fd85f9262e0e241ba927d0e52505a05ac2a91e9601cc3f4915f21ce535c0c28885222e067c804406380864afc0318097847e3b2a031c0632866010493188eb012e007405a8cca812f010c04b801b0196018c15484830b9a1d647fa9433125a11dc21f8df680eb0d340b580bc80c7010c031807501c34afc11f4075812e018c03a8043003600fc00e80cb0f121d6405a801d0a76070c07a8ff501c103d67238f1c81c301cc3f4915f0fe2498400e8f3f1a96440c7fe8fa71646331c16b934d287a06640ce967104be5b1a04bc07501ed018e021807500c60e8203ac02d00ea021e168911e80eb010c01692bf03da03d2032c0a100da03040a08205010e1f52021c0e100424f5c00d8a93012e0b14070802127ae0384021809700ea2c0c1104043a36a11c423681730256006c06580210086173c950935d00c9038604b82c50242006c06580e1286602440168097022a39e49e391ad116258cc76d41158b9e04dca1981c3009602cc6c6828b08ca3b8c76d9633115a168c290826d0f12315474380b100da024cac1823d0c4613142648855102624a408a870b15762af433587a7157d04860708091005a025ca19888b003a06a207bc6a10035038604b801d21e2038404b801b019600b411f82a900e61fac45796330192391c12340f58596111459d40e1812e01d409f823e812f025c640809700424f5c070407b94ce4c7c17b80f48087006c06586a1026e00840e6817300f6086c02140f581ea206a070c0970036032c09b85cf01c2299c9ae81732aaa03d635a86c10bfa03d2070c09701c2443a021c04300c9038609b802100361a8406580f70086038429390088087) (ReplayFast.packedGroup 6 0x79c01040bd8562132c0b780bc804303a415890b50012008495f94c9057211cc09b8101176a0a341a685a305223dc2066c009257e44ac0668f8d20322c947e140cd80124afc89580e90e9603ea044ca3b0011000600480890036000404880bb058a0d6c00e81d91e7d022601a8089047d02be3a582b102d22192044c445216a03a415882b914a900d60fe8106800314c400084a1006a08fa000c0e1022e02bc02f835b00020244155801d057a1a8479f80bb003a0b5c5d78ffd08220682000c091003a187405d80cd153602240008f1d18e231cc7768423021a241c484880b10863c3c0828efe8003000416b801d0922108cb3c81891fb9022600e861d092241e47958f950be604341088903120e457c40588430cfe071400281c7011102be08b81fb003a3ab46228c49012202bc7304117822e35bc11f4117801228ec0d8411589ae3052070c0e10011041e004827b004a18f415b85e102b103e69b68ae90975037e00d80ba819b0ac41559078816f3afc61d80e8812722d493090bf05ae59ba02bc01d0012569475f40558ed2039a01cc4a103fa0af4083403383fa470c07e8271005f0914a0b40098286002401980310926007425688ad22be02eca878ffc801300240198493019a0c04048801d005e12b4456915f178648d2017c0090066015456c844d098600c424980cd003a00bc01c8c7b00ae5584aae84ad059a22b48af9235030a3b0c7508633251e3a5c49d405795b211342618c7b036e01562498129199500e62e281c3001200cc56c844d0062124c06683010122007401782d12ac20b74aae96df2c8e03e425682cd059e09ac08188ad22be48d40c280390942015404987f300ad024e98f908a80af039426596b7192a10d202ac0cd003a122475081ef0c6619ec39d928e8073124c16e9561003a424c87a833d03ad00d6242867a806703340048301045900be01a8033022a0b5c0178bc10dfa308c0574035819a04541808091005e375a019c0cd1ca600be01c8009060203340198091006a00bc2428c1300120c040668091006a00746458330805f499445a89150922187433988c70bd65584ac086dd116247f42f48c8b08d23c4c63e8f211e0601b47ed84b50a5e228445f81df005e4d7415e81fd0b2205f201ac3010122322c7af4033892256042619265116247f445a9261115e0c0404888ad118e322c0199561006a05dc24291f10a3e3f6c0368d4f1df500d664584691ea500ce36e84c310822074180809100ae06ec0bb8c7b1eb23c1c2428c8d1912130c03680930a5608f4311846104ce41bc02a8003006a00cc06f8ef7098e02dc08786b1028258b40a240df9a820a8406f4057991a32240e186dd0986207426284cb1dee04bc013817301ae3c1c04f87090c36188c31288551026045c0ae8f272caa4e7201cc057003a00e46e040af85ae01ac00e849124ca18647ed8bc1116a00ec48a88c72b0225042f785eb2c5212d47094039819a04541808091003a015c01c8491027a0ab430e812d163a1fc43f49261122a457c3398dd105ae02bc66383110392303a09ec0cd00ae394a095c4230569015e24880cd0012322c1808091180e399a01cc0cd022a00e40958dc70a76070c248813d03020ab430e812d163a4a143f887e9122a457c4a08057198d04f606683010122375a095cc8b0602024441a8e6680730454066849106020244095815f1b8e0b5c2488181025a2c743f887e90b3a498448a915f027a0484610803883030334729415f9b7637646ea81811b9504ae93288af247a322c18080910922301c7328d011cd1044e0af822a819b0074716812b032e002406681cb03c202ec00e802d2362469c849811304ce0a8c72296668257065c0e58491118e17a409541e1ad9e08fa0e5c009032e078c0e581e5236207820e5c0bb003a00b40f690f5039607c48d8909283e3108c15192b083db124446385e91616078693288b524c202ec00e81ed03960f7c0f08ca71f09078693288b524c2124446385e9090e00741609591029207846538fdc83db0074653908a83cb065c00e802d1e8643d456c93c70bca3eaa0f1c197003a00b466481e321ea3eac592900083c7124446385e90357121c2044197803a033475f411784ce0a8c837831500aa00cc20f81168257120c20441238c5a414206fc26720de037c02a40cd8012007401680cd024604ac8814123807e00b4154801d19e201cc7a190f51ab22e6c9f195f0819b0024154802d210e1a0400482a9001220d4016801d21ea4f8c7d580730fd622bcb1990fd02461fbc8c791950bd2356c03781712056442c2e181972002149c0669093005606a615f835323864ffc1fc82f108162fea0cbc1cb02fe28b2066d3fb19ee0332095c301005a12449328c8b19e2231c45782a10bd219343ad82630c5a46f40fe8271032d04a624995f52c8e22b41818d1482431bec37e8678819b0aa403887e922ba1fc4423826727f60334002800304260f140a241158012050a086c2b1203503ee1588a6a81cf1a8408640e38eb2231204cc487058218b48be40618056470c1fc83510ac100261ad80e3268e038c0048061005a1a0404c801d11d604ac18c84ab115e1fac714823e813302ec17393a3057618b414c836b012a0054100809908ee172ca1a84830cca15ac26b860280c3038c004806101ce007408a90fb01f6)))) (q (q (ReplayFast.packedGroup 6 0x216c0ca8193247a457c45286471b5a51648bc84c1128217ac01d969711f6184216cc7f722f10b5616b82a90e210b4638487f72a1d033e0ec80cf027500be31682bf06a6470c0fe944f081600ba14ac52705290b2e24082b4859308cc07480bd010d0b160af8b25043504161588104828f05bc0a341dd854607720c5c42503150ade2d682e0822b172408a42b5857e46ca152c577009107fe0ff943a8247121c091429f893a089a0c5c16f03150a662658b6a852b127c1754291a2c609f2147c0af26b20232146c91311350a2e19781ec850f46043fa422584b6021a000c00104490a0e00082e284ff0004355427b80021ae213cc0011d2509de00095e684eb00046c1427180024492137c001224109b60008d7084d3000465e426380023132130c0011d9d097e0008ecc84b3000469e4257800234ea128c00120b509360008d88849700046c04247800233fa122c00119b508fe0008e94846f0004741423580023b42119c0011f6508c600085ba845b000471d422b80024272114c00121d1088e000911884430004893421d8002416210dc0011f69085e00090c884230004865420f8002430a103c0011a3908160008d188403000476341fb800244420fbc0011ac507d6000910e83e3000488a41ef80023b220f6c00120a9079e0008e3683cb000464d41e380023ec20f0c0011f6d077e0008fae83b300046f041d7800239d20e5c0011f7107160008f7a837700047cb41b78002446a0d8c0011c7906960009112834300048624197800240ea0c8c00120110606000905282db00047b6415f8002402a0acc001201905560008fde828b000465d41438002401a09fc001200904f6000900e827700046fa413780023fe2095c0011fd904a60008e38822f000482b4113800243aa086c00121c9041e0008fa28203000471340fd8002422207dc00121cd03c60008eb881c3000487140df800242e2066c0011a7d032600090ec8177000470240b98002386a05bc001213102be000907a81270004850408d8002383a044c0012059017e000909680af00047c3405180023a8a022c001213d010e0008cfc80670004757401d80023142007c0011ddd00267a58001800200b402f80330086003c00e80090602006c24890f12a5602ea019c043001e00740048301003602ec01990f911063ff2019c043001e00746a680090602006c05d8001090600cc31c8229094614c4120819105f2015c3148c972c09003e004800f017e0d6a007c00f1e66003c004804300de288a021c00100124f6411f4033803a3cfc007c051001e000415f80330012003c0128085000218e4114802d238607f407e827104660bfc1c38389008a1b0c02140338012003c0128085000200b40194051806a014202bcfa702264412028c00900025694028800f811a003c057808900ae007424980b7012612ba05bc5b1058902be044800f003a422c9048fdc8113015c007801d015e02dc04490be816f02bc02b800f068a0b5c09540af801e124c05782d701d202dc21182a3242a59e205bc23f001e03a40578a9b05ae00742498423054659bcb3c885d10b64984404915f116a45e42578003038e076c7d340af80ae0d6a044c3b528820a943f887e924c2457c0444057801e00740578057092654ac87840af80120004ad2800f003a124c05784af115e1fac00e80b6815f000424181a52271015e02b8000801f003c05d4059926a0ff2007c059001d023600e80b900010166004801b006b0214047400f806a003c04680af20d2032402c903f05ae418459b8fd8819341a4000862d05823504249800102763dfc074903f054617a401040af806a003c74d408d806a003c00480012b4a3a6a007c0090002006cad2802d1dc60024000801b2b4a003c75f80090002006cad2849300d600f476d8ed31b6e168c2909633115a226445184590cd62ae42c4400f800200b404284a70b96002400d81370002120c31682bb082a0c7400a800f274e02340b694110461023600084150012006c15d831d040214d431685cb026e120c31c8229060a04fcaaa831f244d0166000802d20e500d605d80090002006cad2802d1dc602340048023006a000400d95a518b63b4c0588e870a4e0aec02c96531dc9016600480010c7208a400d8277026e1a746d8951900b25a52046c0350012000400d95a51cf20024000801b2b4a3b4c5928e86806b00041848483010a03c400486390452006cad2862d0576316c0748e791d0e0d3404684c32dae00d43a98d7309d24612046c44d110e068a01ac0010906002400d81a5057618b42e281372dae145c6b99213002a003c9d34001803a440400e8009188e3cfc000849305ba00d2044c2d7198e0724188403586b600d4000801d01124be483c408987ce0002010cfd902aa028482488f3107e208433f87fb000a0d72000c0010012311c11f80210192023404482752d6a22dc41b85ab2e5a3c12044c08d000208fc01080c92d6a22b48af81952bee0b3400e808906b607d41b4408d800208fc004802101bd022600480210036311c0648089003a06e40668f3e8113037c00440218012311c0108089019200248cf848506021ef4057844b011902be16a82c481130024623802101920224074804b068206e405d80cd015e0a52066c19501e902367bf8fbd19423bd4652808c8043033401a84450012) (q (ReplayFast.packedGroup 6 0x1c2c7816c800f0a8c07c91790ffa49843fb884105ae5754ae6807b03b2001c1338213078a4a9a0abc02903320b04243815703c50206040815483330b9401482e70341060607c861d028206ec01481a115de068446787408283006c07c8d011206457c9ac814082bb11ac3a0415784fe03e424f806b05c6050c9ac8157029f163c3fb408180ae00a487780b6807b021c04782c10a7600f4040831702f9020616084870101040616b95d081df46c404740b5ab4a02d201ec035012e00a601e822f21620404014954302bd00a62e28101007a0a5c07c816d017a05548cf846d08e2143c23980290e96187413480ef029d043e1588cd6820342c45928232807b0c0400d8011021e06c4080803d02ba076416c813b103a202498084cb0a4e02840ab959e82bb0c0400d8011021e040401e81b100d605cc09d852705b24c3c321410f84de127c9ac82870fee46c40c880870c3a1c22047c035012d00be014802e806b00d4042808f045e043c07c4035806a04a20a8c5212dd905068a58100825b16b436441118dfa1bfc22e8258821f127c16a410d802209c416b9163220103e6008826e81eb006c0d840ed84e218fc11440d7847e097c1908260815307b40db80a9021902ae15496168073058c01c40a7a7ce0382052c82b1a6901860158061008e06a203dc49d02ba089a01cc15102d9004607d802d002219a401c8225045e021c01e849900d60ab409695f3232a50a43f486dd0bd60b3c44c834308aa3adc2ba84b3243e087c47c9285107a1c8442a403980220bb408b402187f608c2008c021005a029403d8097010e00e40088a9b02e6006c0168445050a000485a81f501da2b8201cc011025e307c0b980270b8a1284016863300720af498f81fd083211c495182f705e632d474b85950b360c3436093ab23720d4411d40a5804201ec04b801102e6009c00d802d025e02ac06b80870036004409781f503a60294053809f0322057456940a58022079c05c813b011a02940ae85f3013e06b499940d7803600b406b822303f608b40af803102ba53d49f7829e81af00440b9801b03ea1d2c31982bd263e07f466982cd05e60bdc65a86bd061a130c06b80f50286148c0d040f5806209fc3a5849d22e21fdc980855101db05740c840d78e9602e4291813a815704bc0b980270b96136427284d50156117c31b40d5805a021a053c01101ae03542618349014e03a42f994db054e3592053c0af02560baca6d40a5811a17cc05c82a701ae0354261834929b622544238001043101ee00880210b0e025a010c02d004201ec04b808701da004454d80a70b861dd411781f50c66029448181c101f503b60088a9b250e03d40af81fb045208740c48499007a03b428840f59536045c07a82ab03ea1d2c31982dc81eb04ac06f820f093200f408880eda7de0b42053c28305fd022e91b86ce80f7025c01084a10c660ba415c80f8804300b401040658dd24cb430240218042025c032807b044608740af821706b207ea03dc11703a64a1c03d82152c322b1c095407b893a02140dc828b041e108c1559679059a4c7c07a4065810a0a2c0dc80650d36174412a8761171207c411081fa80cb0ae4053936c804300448d38096802300b4043823300f6004401084a100ca171412d81c3011603ea032c5770cd2045c0a080fa802301ec010801101da171407d932b09420192076d32b022d0046076810f002203c2087c1f50b8a1284135809681db00c4076915f22ba07d420b827d28ce04da076c7dd0bb2045a045c0ed00ca4be41038205041e022c29887eb111e588c038844d0fba2ab2032d3c7111a226475b84e10932115444b87e711261d94018806b068645748af84cb0aee588ca6b91632bc657ac0c091610a3e06740cc8243021e02840ab861f00ca20ec0fc93ae8023095c00880e084d714c463d96231a250606a6b916328aa40d4af541418932042c2ec8da90fbe1f740c7888f22be2264227844d22c63adcb0885eb0e3d008611981d30042127408fc1f50a4206440508157033e4e849ba8140804308cc010807b023e03ec076c12d0fda47f43f4889922be0ab4018806b093250a4a6b8eb705a60b3c076834311320ab49f393e5232a57cc22a86f704d6455208fc11f022e096c117411f80620602010c07b004208cc07d809703a64d9439b811702ee0b2424c80a11ce2067c2a387f7023e36a2164c48505b50086119807b045e074c04b92ed093a1cdcab880890be60ac4010407b80f604a201ac035060501ee03d82c90607006c08b80fb05db51740c842c9806a01ea0c0c6df03a501ee164809700f6021c119801b05da0c0c04480bd03010c0e176830301c202f407e430385da126401e81f5017a339c0aa42ff8ec211040f88a7c85db006c176811685e3006c08b40ef8bd203ba176c0fb00360af498f82cd05ee0bcc11791630ffa498415584230616294412e820b00ce156c961407b812e121403d8229007a1c3c00d821d0436088ca3187f7103a52e40af407b812e006c08b84850e1e01ec00d8085242a06e407a42c985da55c416481f48517485414542ef82c21b8a176ca3b012d0bae43b888c85cf04ac1b781ba83e31d1c3a581f085cb006c05c42e38036079a170c80b28c90b7615e8cd314b50b6e6a7815484431d2411040eb8c3a0b5c24f8423055603ac26e967910ba) (ReplayFast.packedGroup 6 0x70c018403582b218fc09b4029806a00a40488129022e00e42f291b100ad00e601c8257020e03c406680fd02ce1a240304039812e00b4034803f02ce54a449294530fd21fb426284c90bd222648fe91732bc60974084803d0796079401c81e0807b226426484c5048e011401cd17f092e592c4c6883d2d7e182c2928272806b045c0148129045e108c15180fb04ce1f848ba40298052035407d80318c7e09ba014c03100521fbc0389347012d00c69a3817102d208fa014d18f00524d1c31c8489006203cc1cb851f04a6218c08b40318c720f9c06b402f864209ba014c1d30d3e045a00bc039027e052c0ef4011802a0d5a003c029011e03e40038485002200bc01892bf02ee31ec71984c30e7e005c1558011060200f2018c0f9022e0044075802e80230044003c00703a50046117808f005235bc01780350be600440188029011e2a6c07c802f00ae024c046874700aa241c62f82a1147e0224a58815480ab023c0148a9b00ae47f48d685d9089a2b8c0444035802203e4017803501261d1c84a4035805e469407c4031805228ec04740118052023c6b780e9006200a4298808f090a045454d8361002208ca018d0b5005d00461a6802f0562023c31c82b9088a2ed2003c00703ea00448d3808e8023001c0fa802f006208cc008803504a218740314035832a0154017808f046612740088161006a369413a8a3b0422108c1559679059a05649d89049186e201c41f887b020a011201ac233011e0154017849d0c3a4ec401a8a3b025500d601a802e80ab00bc0188233093a004402a81b1017618749d8813a80ab08cc018801100aa1cdc128405580aa00c408b4063893a15dc1458fd905de4e8202ac02f0c3a08cc24e93b1032100d616b80348063023c02a806300ca00c4017801100d60844531812a80d7023c976806280cb4afc97680b880c708cc24e811f005d0156180802f0c7215dc008806300aa00bc1808941122e1ffc03d406380220c0411980f506de056201ecd4f005e0044022828f247e317a01ac37f248d00be047802f010e00a4243803503d500ee2208b0e806b00d40bc9543002200ec0f081bb02da127c16b82a308460624b3c403b806a550c008803b02b204ac1518423020204da01dc34d040605e401d862d058200d40bb9543090e02140c4803d00ca2ddc0318b7f05060f6c3ac8b8080cb00440428411146607cc9bd80de80c711045a387590cca2e04b6e83cf2ada2df201ec2a308462ddc5a38bb0807750845258122806b05e40bb81492a86004412881c5032e3f641a682d705460284ae681ed0a6209f48a587f71012068c08084c32a8e0a0a017c0e901de021a014c00703e9009e29c873505f1001e01a8097004e550c0034027805200f411180630436132c013834d02be067c17d81a2804f00a40138007005e33247c6822a805f00a401791b1058900be00380292a8608aa014c027005200ec07c861d004e001c24f806b00ca42c43a581e300ae14840174063800e42c4013403b800e009c7c6919f08e60b0c31c82de804f045c01380f9032200ec01e4027804e001c07c849f00d609fc04081c503c605b401c85a7010607640df803b05361fdc03f81cb090e0b1c0314083804e02040e2816d03c6001c07c849f2b4a086c30e93412e3d0206145827f01f2127c0408fd92712208441287fb010648d405d4083800e03e4ad2808304390206145827f000e03e404081432712208441287fb037e079cad280830445020601380070a7602040be96d08103034c2d38027019d01fe10d822d01a6088a032c0bd016e148430e815c804f009c0b48116804f009c08b402fa9ba043a013c0b5004e001c180829701f214ec042802f04d2057c15c861d0e9601fc0408473028607fc03281fd2672022c063406582be055415885f314b6019452a40c7804e0ae403f847308e211b45338cd31d2e166c2cf84f5151900be05a800701f2127c0428527007606241c5803d0572088c0dc85a7209228e40ea88cf005d02d6704800680c71a74578402f87b621a2003c02f01f2001c6808141018e240c14a8fd8800f00f403180070bca088a031c02f01f201ec3fb923d00c602d4680815e816b0044031857701f200bc03d87fb11be127c0cf815101cd01ee16b9359198e50e409d801b065d018e2f28006805f001c01380f9093e01ac9eb82170c3a00bc0b9812b032e00ee293861d093e0b440418003104a37e2017c02727ae085c3a5935d015e043c481883d0a4e04aa003c02f007602bc0038197037601ec31c803d0342121c07c849f00d60b04031946300060db2031c52102de053a01dc02f000e065c0dd807b0c7200f40d080d30172004429d8085016900be03d8639000e0044042803b005e03e40448063007a02da01dc07b000e045c07c863900c6043407c82d70076210c42f966e80770d342118169054603e416b849f2cde59e442e885b0312064c0c7887d22be22941f683e322f204843a1833b077e001401d88790426099441c410d807a078a03dc00700f608ba040d61915de233a03dc07b1206457c086915f01f20b5c063829080f703e40088d0107a2018c01e8222800f060404380f903320b5c00d80070062076401482e32baa04ea003c0f903320b5c0088085000e00bc040400783320b0413c80f922f21fdc243801b093e01ac014827f02ae))) (q (ReplayFast.packedGroup 6 0xd4c019404180021d9c0109433025201a403987ed235a1fc445389150fd2010424b93e5089a20f433b83070a7a1e7a020c1af0002001c7eb8021286604a4846809100e61fc493085c50e06006c25180390b2e00ec3bd803d1a6a0b34124403d8fde463c3f892610026002c0de813702b6149c2a884c30996041c099832b01f900ee20787811a86104c00840399fae001c000840f08fe14e43c08d430826158a010c021007208048468023012100e684680388043008401d908d041d00ee01d8fd70a62170492f84e1211a084406f803d012100ee00d90af05c90086a198129004200ec0534021800e3f5c000840f0076008201ec483051a263201dc30100731a04048402186021cf402f4001800e4234065908d286600e400080208073423404885c5274a06bc73b801b08fe4cdc25893da80431c9c0d785c5274a14e48469433000e070c2bb828516ea2e8c5d58039175247945c8803b046200844738b93125653a436a837323a22e9a01dc791225a2e9a01cc78d01a257ec118401b800e3f5ca1981af06e20dec1be86c5039a0a5c3c083010e4e309412681f70b8a09ec73b80390502010c1338ba317561e5421e8b94800f09b4003803b0079001e846801b0b8e1e24a1981af038615dc0208001050a117c5ce8b7117322e5c11888e711ca24ac413888906c60d940034041a11a00f400d81af0b8e1e24a1981c30aee13ec27f8001050a2dc455a8b99172e039411888e711ca205441386a3000e2e3c1b191e306bd00f60d785c7266e128cb0781af0b8e16643bb84a3266e049a01dc4f3035e171c99b84a32c1d006e84680912a3a06bc2e393371872011c8e1801b1ab900e67eb84a3049605140fb806d2a3a00e412b82632afe1fa499d82cb1af100e60058b2e8067032411a809327ce437a00cc781036a0062012c61d012e01a48b2401b86ee0dd408c4017802e006a011d1b103565b7404c401fa68e002200cc4130135005e05f8008801f00dc21187e100a500160948017000a003c00c806308520aa404b40198852008c261809702ca4c2a007c009017e02bc01184c3001e01440b280ac801f002405f91a7285e141c9ec805702aa011401c80b6800b002400b800500be003c27e8050801f002405f80af0046130c15492292ce500160028009188e0e1407f4005802e003c0fe8025001201040118005057e311a007c00f00bd005e00c801709b2008c09440178252002462393d9002e05940b081d6802f070c00c817b0012070c623820300462e1402080bf0d02007c00b84770ab215545898033161e0f240e49387158900ce0e18067076d00660fa81290046130c0b4801905424c2c02a40198012311c03e8097001202fc0118c4700fa00640b484c32615003e0e1800e803f0d341194019855e0a8c019401786260a0c01d400f801e002429d801703c200b46238028802f064400c84cb032214ec00b8c47005a047401e826080334724094400f832208cc29d800f0252005c33480190986007c01ec52700e2248cad787ed038e0b8200fc53b001e04a40048c47023a025a007c04b0a764724014800e800b007c25e81d080070d340b082a304ce042c00180c304261d9400287e3009d000e0858845108e1d943f281db0006013a003c007034d003e003800e80470064a1780088033002401e8019017e006c011817e809301241294023801202fc00d8117032209bc01e80190292008c3f48071012d008e02a801900ca01ac0a480710fde20cc0e9889922ba00f400480bf003600640bd802300c6108c0a4948707ca0fa4b96809f00060ee408185a101b60d4cb438517065a03ea035cc47001101960048681188d015601e8096803300f404b80550406018c1548019001202fc00d8d9500ee1fb48d6880b0fe222044238c47007e01940fa806b069a062c0a384cb2686030458885f50bda028c5259687169a2d2c3a186f92e8a0e7a035c019046501960048c4700c60aa400c80bf0036365403b87ef10661fc4453868100ca07140f081e300d61cfc3ac82b7039501ae2b785a12e5a05b2032c0630032002462382a9017e006c6ca80770fe222043f4805509061fbc41987ed10164984020834d00ca03142b785730b42147c0358d55030a1f6c04e406b869a45740048c47007e01a405f801b0082012c122825103da126c11e8fd9107a4fac05081a30c4606140cd80750696027440982cd03ba046a032c009017e006c39f875905060fb202ac0630552006400480bf0036365403b87ef231e1fb440587e922ba311c02a808900ae01940fa829902a901963408293016d01560048c4700c60aa400c80bf0036365415f8a20803300f404b8191009601940fa80630552002405f805500ee04c406c94610032027c3f4915d00d6108c62380b3003656240c382a9069230641dc835306ae5a1c17a856715622ca41a78b3080d7002405f82f080cb002405f801b022e002462380bf003600f4a30809f0d0201940f7823700d645744168125031a00f409a80dd046901ae092948680cb002462380bf28c2027c340806b1a660374032813c80d7002462380090d02074a032c0cb0091018e00480bf045d015600480bf003609da01ec4fd001100e624d812d01cd00260038008806302fc29d8129268e070c01493a3057602cc08581630062060c07880fd069a0abc5574031805a) (q (ReplayFast.packedGroup 5 0x1c119400d83ae001e00380fa8013001408b4007802a001c08b8009000a099c151800e8013007c009801d2362001c08b8005001a012c05980090401007600f800d1462007413184510049004e006802300a100360038117000a012c059800d002a004c9f3800900bd004e00a800d000e045c059853b000a01a400f803f27ce00b4022849701561fa43f6889923fa46b4b0895852bc6113422785d502121b74a38823d05f900360068007022e00540558015000e007c01f8117000a004c29d806f01661fc43f487ed110222648fe91ad22e6578c226844f04ba040c26185e90dba08e48db8021024a0d2421182a911d60fb460c95852c221c8c2ea82fc8027001c08b8005009602cc00481f4801b00b400f4007803e00a4097801f000200b447580170252009c01580370b9e00bc22f851d0a2a1c5c270800d0026115c44d888f000e113a017c02f0986007c66480b1124a025a017c175003e00bc26c851a805f007c014c00100360122013c0170252005400f8cc901d24f9c04b4013849e004a004c0290011009603080088023004410540218482002200fc0090022024200dc011019500660088440802b00441174013851200460048011041a00640098009017e04a407d80370012080c00a8191002200040e9852b003608cc05081ce8037080c00a80110322007c0d981f500361fa446e401b801206448ae836b01ee025200ac1910022007c0b580148033004c1018011000223ac00f806f04de021c0c881d30c3a0acc295802502a600560ad8233036607d2009c0e926120022008c117002600b4008826e8027006400a4011801219a400f806f06420c0414b80210022053400980a929861fa48ae8c1d07c9004e004801f003202fc0948449003603ec31f950903c209040094019805a006400f4021806a002200fc01f012d006e1f3801080330f9c0434015803e021c0178008802700c400481a50c7e0382008c0ed0011002e3408008800f17a41e540018012006c0038fd7035e128c000840f0b8a0044a8e85e32df60064009800b002a01740138735053a04e403c81e88023025c7eb8007286604a484680910002103c008821102264f9c1a980448023423411782a9004250cc09480730fe224549308007211a02440198039286604a40038fd70002103c3b3835300760b340088d34807719dc1878497264900e601f80410e920322019c033004250cc09480731fae001c84680910b8a00042078703003606bc251803f0082032401c859700760d4c3bd80fd007a099c052404188c61fb48d687e9113200dc22793e7089a04444384033a86604a47eb8007211a0244000840f0082) (ReplayFast.packedGroup 3 0x7c0118001012e4f8c007400183ea007c0008535056a005401180970552000c007801701d1000e00980088003005401180970552008c04b80010986000c45e831280030004aa3801a8007006c000c01d0386002c0088019002a001400380230002120c2e480e30986134426b805b0412509c2f4866305420fbc0068003066a0142005c0190002001c005802d175a17249de80590f95006600e81c3002a108c00c8a78803b000424180150046045c04b800f05520cd40748017002500063ac800104a5005e0b580770fda202c8fe87f1108e0d34026906e800300542128a79054a1d6400c800103a5004e00b8128801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39461 : (runProg 6 (evenMask 217) (s39461,get4 s39461 0) p39461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h30 h34 h36 h38 h52 h56 h72 h77 h85 h94 h98 h99 h104 h108 h116
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39461 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3401,(R (R Z7368 u77 77) u99 99),(R u1 Z8 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4668,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1572 27),Z5878,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6781,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3603,(R (R Z7508 u52 52) u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨Z1036,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1036,Z1036⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6153 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2840,(R (R Z6923 u77 77) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z560,Z3792,(R (R (R Z7791 u52 52) u99 99) u116 116),Z560⟩,⟨Z1201,Z5108,Z1201,Z1201⟩,⟨(R u108 Z2260 108),(R Z6372 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7060 u77 77) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z4084 u36 36),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u91 Z1387 91),Z5245,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R Z6622 u104 104),Z2398,Z2398⟩,⟨Z3259,Z7199,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R (R (R Z7393 u52 52) u77 77) u116 116),(R u65 Z62 65)⟩,⟨Z914,(R (R Z4753 u8 8) u72 72),Z914,Z914⟩,⟨(R u30 Z1618 30),Z6005,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u37 Z2708 37),(R (R Z6825 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R Z7545 u104 104),(R u1 Z411 1)⟩,⟨Z1095,(R (R Z4896 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1998 101),(R (R Z6217 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6950 u99 99),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z593,Z3840,(R (R (R Z7813 u52 52) u104 104) u116 116),Z593⟩,⟨Z1236,(R Z5134 u56 56),Z1236,Z1236⟩,⟨(R u37 Z2278 37),Z6469,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),Z7089,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z742,Z4212,Z742,Z742⟩,⟨(R u27 Z1404 27),(R Z5381 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,(R (R Z6691 u52 52) u116 116),Z2435,Z2435⟩,⟨(R Z3289 u56 56),Z7236,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7431,(R u65 Z115 65)⟩,⟨(R u27 Z938 27),(R (R Z4778 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1656 u94 94),Z6053,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2771,Z6869,Z2771,Z2771⟩⟩,⟨⟨(R Z484 u2 2),Z3715,(R Z7658 u99 99),(R Z484 u2 2)⟩,⟨(R u85 Z1131 85),Z5058,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2112,(R Z6273 u77 77),Z2112,Z2112⟩,⟨(R u121 Z2939 121),(R Z7006 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z3881,Z7846,Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,(R Z6577 u99 99),Z2335,Z2335⟩,⟨(R u30 Z3167 30),(R Z7142 u99 99),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R Z776 u77 77),Z4460,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u85 Z1488 85),Z5508,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2465,(R Z6722 u99 99),Z2465,Z2465⟩,⟨Z3311,Z7282,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3550,(R (R Z7475 u52 52) u116 116),(R Z190 u72 72)⟩,⟨Z992,(R (R (R Z4822 u8 8) u56 56) u72 72),Z992,Z992⟩,⟨(R u37 Z1879 37),Z6094,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,(R Z6892 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z512,Z3756,Z7687,Z512⟩,⟨(R Z1174 u21 21),Z5082,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2170,(R (R Z6334 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z683 30),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R Z1358 u94 94),Z5181,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2369,(R Z6605 u104 104),Z2369,Z2369⟩,⟨(R Z3208 u94 94),(R (R Z7168 u52 52) u116 116),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z815,(R Z4560 u36 36),Z815,Z815⟩,⟨(R u30 Z1520 30),(R Z5748 u56 56),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 Z2519 121),(R Z6756 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3353,(R Z7314 u77 77),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3413,(R (R (R (R Z7373 u52 52) u77 77) u104 104) u116 116),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨Z890,Z4700,Z890,Z890⟩,⟨(R u91 Z1586 91),Z5958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z6790,Z2594,Z2594⟩⟩,⟨⟨(R Z322 u8 8),Z3617,(R (R Z7531 u99 99) u104 104),(R Z322 u8 8)⟩,⟨(R Z1040 u116 116),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6157,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2850,(R Z6929 u77 77),Z2850,Z2850⟩⟩,⟨⟨Z570,Z3814,(R Z7795 u99 99),Z570⟩,⟨Z1212,Z5113,Z1212,Z1212⟩,⟨(R u108 Z2265 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3052,(R Z7067 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z726,Z4120,Z726,Z726⟩,⟨(R u91 Z1391 91),Z5296,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R Z6626 u104 104),Z2406,Z2406⟩,⟨Z3264,Z7209,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,Z7399,(R u65 Z67 65)⟩,⟨Z922,(R (R (R Z4758 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨Z1623,Z6018,Z1623,Z1623⟩,⟨(R u101 Z2732 101),(R Z6850 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z429,Z3668,Z7555,Z429⟩,⟨(R u30 Z1109 30),(R (R Z4901 u8 8) u72 72),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6223,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2914 57),Z6956,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u108 Z600 108),Z3859,(R Z7817 u104 104),(R u108 Z600 108)⟩,⟨Z1245,Z5139,Z1245,Z1245⟩,⟨(R u37 Z2290 37),(R (R Z6477 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),Z7093,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z755,Z4308,Z755,Z755⟩,⟨(R u91 Z1424 91),(R Z5413 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R (R Z6695 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3297,(R Z7262 u99 99),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7456 u99 99),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),(R (R Z4792 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6067 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2778 u38 38),Z6873,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z495,Z3721,(R Z7664 u104 104),Z495⟩,⟨Z1140,Z5062,Z1140,Z1140⟩,⟨(R u34 Z2134 34),(R Z6286 u77 77),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2944 121),(R Z7011 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z3888,(R (R Z7851 u52 52) u116 116),Z671⟩,⟨Z1307,(R Z5161 u56 56),Z1307,Z1307⟩,⟨Z2345,(R (R (R Z6586 u52 52) u99 99) u116 116),Z2345,Z2345⟩,⟨(R u30 Z3174 30),(R Z7147 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z787,Z4512,Z787,Z787⟩,⟨(R u30 Z1504 30),(R Z5611 u36 36),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u108 Z2473 108),Z6729,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3315,(R (R Z7287 u52 52) u116 116),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3566,(R (R Z7479 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1003,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1003,Z1003⟩,⟨(R u37 Z1886 37),(R Z6106 u77 77),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2806,Z6898,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z524 27),Z3762,(R (R Z7773 u99 99) u104 104),(R u27 Z524 27)⟩,⟨(R u85 Z1178 85),(R Z5092 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2197 108),Z6341,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),Z7039,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4024 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1368 27),(R Z5189 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2374,(R Z6609 u104 104),Z2374,Z2374⟩,⟨Z3219,(R Z7176 u77 77),Z3219,Z3219⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4576 u36 36) u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1524 30),(R Z5773 u36 36),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2541,Z6761,Z2541,Z2541⟩,⟨Z3372,(R Z7318 u77 77),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R (R Z7384 u52 52) u77 77) u116 116),(R u65 Z23 65)⟩,⟨Z901,(R Z4720 u56 56),Z901,Z901⟩,⟨(R u91 Z1596 91),Z5973,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),Z6800,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z343,Z3635,(R Z7536 u99 99),Z343⟩,⟨(R u85 Z1072 85),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1961 37),(R Z6170 u77 77),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2856,Z6934,Z2856,Z2856⟩⟩,⟨⟨Z582,Z3820,(R Z7805 u104 104),Z582⟩,⟨(R (R Z1225 u8 8) u56 56),Z5118,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2269 108),Z6394,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7074 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z731,(R Z4152 u36 36),Z731,Z731⟩,⟨(R u27 Z1396 27),(R Z5348 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2424,(R (R Z6660 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3270,Z7213,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3471,Z7406,(R u1 Z89 1)⟩,⟨Z928,(R (R Z4765 u8 8) u72 72),Z928,Z928⟩,⟨Z1642,Z6024,Z1642,Z1642⟩,⟨(R u101 Z2740 101),(R Z6854 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z455 u77 77),Z3691,(R (R Z7561 u52 52) u116 116),(R Z455 u77 77)⟩,⟨(R u30 Z1113 30),Z4910,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6237 u77 77),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z606 108),Z3863,Z7836,(R u108 Z606 108)⟩,⟨(R Z1251 u72 72),Z5145,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2304 101),Z6482,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),Z7113,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z760,Z4340,Z760,Z760⟩,⟨(R u91 Z1428 91),Z5432,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,(R (R Z6699 u52 52) u116 116),Z2450,Z2450⟩,⟨Z3303,(R Z7267 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3514,(R Z7460 u99 99),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z971 91),(R (R Z4802 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z6072 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2791,Z6877,Z2791,Z2791⟩⟩,⟨⟨Z501,Z3743,Z7675,Z501⟩,⟨Z1155,Z5067,Z1155,Z1155⟩,⟨(R u108 Z2144 108),Z6304,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2948 57),(R Z7015 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z675,(R (R Z3984 u8 8) u72 72),Z675,Z675⟩,⟨Z1347,Z5170,Z1347,Z1347⟩,⟨(R Z2354 u38 38),(R Z6590 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,(R Z7151 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z798 u8 8),Z4528,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1510 30),(R Z5711 u36 36),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2485 u104 104),(R Z6739 u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3321,Z7292,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3577,(R (R Z7483 u52 52) u116 116),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1014 u52 52),(R (R Z4838 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1891 101),(R Z6133 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,Z6905,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z544 91),Z3776,(R (R (R Z7783 u52 52) u99 99) u116 116),(R u91 Z544 91)⟩,⟨(R u85 Z1186 85),Z5096,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2252 108),Z6354,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2981 121),Z7047,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u30 Z691 30),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1378 91),(R Z5198 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2379,Z2379⟩,⟨Z3237,(R (R (R Z7184 u52 52) u77 77) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R Z829 u72 72),Z4596,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),(R Z5788 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2559,(R Z6767 u77 77),Z2559,Z2559⟩,⟨Z3378,(R Z7338 u77 77),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R (R (R Z7388 u52 52) u77 77) u116 116),(R u65 Z31 65)⟩,⟨(R Z909 u2 2),(R (R Z4744 u8 8) u72 72),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u30 Z1608 30),(R Z5997 u104 104),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2646 u99 99),Z6804,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3642,(R Z7541 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z6202 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2889,Z6941,Z2889,Z2889⟩⟩,⟨⟨(R Z589 u44 44),Z3830,(R Z7809 u104 104),(R Z589 u44 44)⟩,⟨Z1229,(R Z5128 u36 36),Z1229,Z1229⟩,⟨(R u108 Z2273 108),(R Z6461 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3100 u116 116),Z7080,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z735,Z4164,Z735,Z735⟩,⟨(R u27 Z1400 27),(R Z5375 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,(R (R Z6674 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3277,Z7232,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3479,(R Z7425 u99 99),(R u1 Z99 1)⟩,⟨Z933,(R (R Z4769 u8 8) u72 72),Z933,Z933⟩,⟨Z1652,(R Z6038 u77 77),Z1652,Z1652⟩,⟨Z2753,(R (R (R Z6859 u52 52) u104 104) u116 116),Z2753,Z2753⟩⟩,⟨⟨Z475,Z3707,(R (R Z7652 u99 99) u104 104),Z475⟩,⟨(R u85 Z1124 85),(R Z5020 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2076 57),(R (R Z6261 u77 77) u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),(R (R Z7001 u99 99) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z610 108),Z3873,Z7840,(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5149 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z6569 u99 99) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R (R Z7137 u99 99) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z772 u77 77),Z4424,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1447,(R Z5466 u36 36),Z1447,Z1447⟩,⟨(R Z2458 u44 44),Z6712,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3307,(R Z7271 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z177,Z3543,(R Z7465 u104 104),Z177⟩,⟨(R u91 Z980 91),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6087 u52 52) u116 116),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2797,Z6881,Z2797,Z2797⟩⟩,⟨⟨Z508,Z3749,Z7680,Z508⟩,⟨Z1167,Z5073,Z1167,Z1167⟩,⟨(R u108 Z2156 108),(R Z6318 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2952 57),Z7026,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4000 u8 8) u72 72),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1354 u94 94),Z5175,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2361,(R Z6595 u99 99),Z2361,Z2361⟩,⟨Z3198,Z7164,Z3198,Z3198⟩⟩,⟨⟨(R Z803 u8 8),Z4544,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1514 30),(R Z5728 u56 56),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u57 Z2497 57),Z6745,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3341,(R (R (R Z7303 u52 52) u77 77) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z293,Z3593,(R Z7503 u99 99),Z293⟩,⟨Z1026,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1896 101),(R Z6139 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2831 u56 56),(R (R Z6913 u52 52) u116 116),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R (R (R Z7787 u52 52) u99 99) u116 116),(R u91 Z554 91)⟩,⟨(R u85 Z1190 85),Z5101,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2256 108),(R Z6367 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7051,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z715,Z4052,Z715,Z715⟩,⟨(R u91 Z1382 91),Z5211,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z6618 u104 104),Z2388,Z2388⟩,⟨Z3251,(R Z7193 u99 99),Z3251,Z3251⟩⟩,⟨⟨(R Z852 u21 21),Z4644,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1565 27),(R Z5849 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R Z6774 u77 77),Z2574,Z2574⟩,⟨Z3385,(R (R (R Z7362 u77 77) u99 99) u104 104),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3408,(R (R Z7369 u77 77) u99 99),(R u1 Z9 1)⟩,⟨Z883,Z4672,Z883,Z883⟩,⟨(R u91 Z1580 91),(R (R Z5939 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6784 u99 99),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3604,Z7509,(R Z298 u69 69)⟩,⟨(R Z1037 u116 116),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1939 101),(R (R Z6154 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,(R (R Z6924 u77 77) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z565,Z3810,(R (R (R Z7792 u52 52) u99 99) u116 116),Z565⟩,⟨Z1202,Z5109,Z1202,Z1202⟩,⟨(R u108 Z2261 108),Z6377,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7062 u77 77),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4096,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1388 91),Z5261,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z6623 u104 104),Z2401,Z2401⟩,⟨Z3260,Z7203,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,(R (R (R Z7394 u52 52) u77 77) u116 116),(R u65 Z63 65)⟩,⟨Z918,(R (R Z4754 u8 8) u72 72),Z918,Z918⟩,⟨(R u30 Z1620 30),(R (R Z6013 u52 52) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u37 Z2712 37),Z6826,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3663,Z7552,(R u1 Z415 1)⟩,⟨(R u30 Z1106 30),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1999 101),(R (R Z6218 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2909 u104 104),(R Z6951 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u108 Z595 108),Z3841,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u108 Z595 108)⟩,⟨Z1238,Z5135,Z1238,Z1238⟩,⟨(R u37 Z2281 37),Z6471,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z7090,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z744,Z4228,Z744,Z744⟩,⟨(R u91 Z1421 91),(R Z5399 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R (R Z6692 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3292,(R (R Z7257 u99 99) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,Z7432,(R u65 Z116 65)⟩,⟨(R u27 Z941 27),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,Z6056,Z1657,Z1657⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6870 u52 52) u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z485 u2 2),Z3716,(R Z7661 u104 104),(R Z485 u2 2)⟩,⟨Z1133,Z5059,Z1133,Z1133⟩,⟨Z2117,(R (R (R Z6277 u52 52) u77 77) u116 116),Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R Z7007 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,Z3882,Z7848,Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5156 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2336,(R Z6581 u99 99),Z2336,Z2336⟩,⟨(R u30 Z3168 30),(R Z7143 u99 99),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z777,Z4464,Z777,Z777⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5545 u36 36),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u108 Z2467 108),(R Z6723 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3312,(R (R Z7283 u52 52) u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z191,Z3551,Z7476,Z191⟩,⟨Z995,(R (R Z4824 u8 8) u72 72),Z995,Z995⟩,⟨(R u37 Z1880 37),Z6095,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,(R Z6893 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z515 27),Z3757,(R (R Z7770 u99 99) u104 104),(R u27 Z515 27)⟩,⟨(R u85 Z1175 85),Z5086,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2181,(R (R Z6335 u52 52) u116 116),Z2181,Z2181⟩,⟨(R u121 Z2974 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z684,(R (R Z4016 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1363 27),Z5182,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2370,(R Z6606 u104 104),Z2370,Z2370⟩,⟨(R Z3209 u94 94),(R (R Z7169 u52 52) u116 116),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z819,(R Z4564 u36 36),Z819,Z819⟩,⟨(R u30 Z1521 30),(R Z5749 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2523 121),Z6758,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3355,(R Z7315 u77 77),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R (R Z7374 u77 77) u104 104),(R u65 Z19 65)⟩,⟨Z894,Z4704,Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z5965 u77 77),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z6794,Z2606,Z2606⟩⟩,⟨⟨(R Z323 u8 8),Z3620,(R Z7533 u99 99),(R Z323 u8 8)⟩,⟨(R Z1041 u116 116),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1958,Z6158,Z1958,Z1958⟩,⟨Z2853,(R Z6930 u77 77),Z2853,Z2853⟩⟩,⟨⟨Z576,Z3816,(R Z7796 u99 99),Z576⟩,⟨(R Z1222 u8 8),Z5114,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2266 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7068,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z727,Z4140,Z727,Z727⟩,⟨(R u91 Z1392 91),Z5297,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,(R Z6627 u104 104),Z2411,Z2411⟩,⟨Z3265,Z7210,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R Z7402 u99 99),(R u65 Z69 65)⟩,⟨Z924,(R (R Z4759 u8 8) u72 72),Z924,Z924⟩,⟨Z1626,Z6021,Z1626,Z1626⟩,⟨(R u101 Z2734 101),(R Z6851 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3670,(R (R Z7557 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R u30 Z1110 30),(R (R Z4902 u8 8) u72 72),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6226,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2918 57),Z6957,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z602,Z3860,(R (R Z7833 u52 52) u116 116),Z602⟩,⟨(R Z1248 u72 72),Z5140,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z6478 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3123 57),(R Z7109 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z757,Z4328,Z757,Z757⟩,⟨(R u91 Z1425 91),(R Z5414 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R (R Z6696 u52 52) u116 116),Z2444,Z2444⟩,⟨Z3298,(R Z7263 u99 99),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z141,Z3508,(R (R (R Z7457 u52 52) u99 99) u116 116),Z141⟩,⟨(R u91 Z964 91),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z6068 u99 99),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6874 u52 52) u116 116),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z497,Z3722,(R Z7665 u104 104),Z497⟩,⟨(R Z1147 u94 94),(R Z5063 u36 36),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u34 Z2135 34),(R Z6289 u77 77),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2945 121),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z672,Z3891,Z672,Z672⟩,⟨(R u30 Z1319 30),Z5162,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2348,(R (R (R Z6587 u52 52) u99 99) u116 116),Z2348,Z2348⟩,⟨(R u30 Z3178 30),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z790,(R Z4516 u36 36),Z790,Z790⟩,⟨(R u30 Z1505 30),(R Z5616 u36 36),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u108 Z2474 108),(R Z6732 u77 77),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3316,(R (R Z7288 u52 52) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3572,Z7480,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1006,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1006,Z1006⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6108 u77 77),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2817,Z6899,Z2817,Z2817⟩⟩,⟨⟨(R u27 Z528 27),Z3763,(R (R Z7774 u99 99) u104 104),(R u27 Z528 27)⟩,⟨Z1180,Z5093,Z1180,Z1180⟩,⟨(R u108 Z2203 108),Z6342,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z7041,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4028 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1369 27),Z5190,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2376,(R Z6610 u104 104),Z2376,Z2376⟩,⟨Z3225,(R (R Z7179 u77 77) u99 99),Z3225,Z3225⟩⟩,⟨⟨Z826,(R Z4580 u36 36),Z826,Z826⟩,⟨(R u30 Z1525 30),(R (R Z5775 u36 36) u56 56),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u34 Z2547 34),Z6762,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3373,(R (R Z7334 u77 77) u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7385 u77 77),(R u65 Z25 65)⟩,⟨(R Z904 u2 2),Z4728,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1597 91),Z5974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6801,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨Z344,Z3637,(R Z7537 u99 99),Z344⟩,⟨(R u85 Z1073 85),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1962 37),Z6178,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2857,(R Z6937 u99 99),Z2857,Z2857⟩⟩,⟨⟨Z586,Z3823,(R Z7806 u104 104),Z586⟩,⟨(R (R Z1226 u8 8) u56 56),Z5120,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),Z6396,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3090 108),Z7076,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z732,Z4156,Z732,Z732⟩,⟨(R u27 Z1397 27),(R Z5359 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,Z6661,Z2427,Z2427⟩,⟨Z3271,Z7214,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3472,(R (R Z7407 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z930,(R (R Z4766 u8 8) u72 72),Z930,Z930⟩,⟨Z1649,Z6028,Z1649,Z1649⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6855 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z459,Z3692,(R (R Z7562 u52 52) u116 116),Z459⟩,⟨Z1114,(R Z4917 u56 56),Z1114,Z1114⟩,⟨(R u57 Z2067 57),(R Z6238 u77 77),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z6977,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z607 108),Z3864,(R (R Z7837 u52 52) u116 116),(R u108 Z607 108)⟩,⟨(R Z1252 u72 72),Z5146,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2307 101),Z6484,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),(R (R Z7114 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,Z4380,Z768,Z768⟩,⟨(R u91 Z1429 91),(R Z5433 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,(R (R Z6700 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3304,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3515,(R Z7462 u104 104),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z973 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1785,Z6082,Z1785,Z1785⟩,⟨Z2792,(R (R Z6878 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨Z504,Z3745,Z7676,Z504⟩,⟨Z1156,Z5070,Z1156,Z1156⟩,⟨(R u108 Z2147 108),(R Z6313 u99 99),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2949 57),(R (R Z7023 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z676,(R (R Z3988 u8 8) u72 72),Z676,Z676⟩,⟨Z1348,Z5171,Z1348,Z1348⟩,⟨(R Z2355 u38 38),(R Z6591 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,(R (R Z7159 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R Z799 u8 8),Z4532,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1511 30),(R (R Z5713 u36 36) u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2488,(R Z6740 u104 104),Z2488,Z2488⟩,⟨Z3322,(R (R Z7298 u77 77) u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3578,(R (R Z7484 u52 52) u116 116),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1016,(R (R Z4847 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1892 101),(R Z6135 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2827 u56 56),(R Z6908 u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R Z7784 u99 99),(R u91 Z546 91)⟩,⟨(R u85 Z1187 85),(R Z5098 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2253 108),Z6356,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2982 121),Z7048,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z708,(R (R Z4040 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1379 91),Z5202,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2380,Z2380⟩,⟨Z3240,(R Z7185 u77 77),Z3240,Z3240⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨(R u27 Z1559 27),Z5805,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2560 34),(R (R Z6770 u77 77) u99 99),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3380,(R (R (R Z7339 u52 52) u77 77) u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3441,(R Z7389 u77 77),(R u65 Z32 65)⟩,⟨Z910,(R (R (R Z4747 u8 8) u56 56) u72 72),Z910,Z910⟩,⟨Z1614,(R Z5998 u104 104),Z1614,Z1614⟩,⟨Z2700,(R Z6821 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3644,(R (R (R Z7542 u52 52) u104 104) u116 116),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4887 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R Z6203 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2894,(R (R Z6942 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R Z590 u44 44),Z3833,(R Z7810 u104 104),(R Z590 u44 44)⟩,⟨Z1231,Z5129,Z1231,Z1231⟩,⟨(R u108 Z2274 108),(R Z6462 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,Z7083,Z3105,Z3105⟩⟩,⟨⟨Z737,Z4168,Z737,Z737⟩,⟨(R u27 Z1401 27),(R Z5376 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R (R Z6676 u52 52) u116 116),Z2432,Z2432⟩,⟨Z3280,Z7233,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3483,(R Z7426 u104 104),(R u1 Z100 1)⟩,⟨Z934,(R (R Z4771 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1653 u94 94),Z6042,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2758,(R Z6860 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z478,Z3708,(R Z7654 u99 99),Z478⟩,⟨(R u85 Z1125 85),Z5037,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2093 121),(R (R Z6262 u77 77) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R Z7003 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z611 108),Z3875,(R (R Z7843 u52 52) u116 116),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5150 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,(R (R Z6570 u99 99) u104 104),Z2329,Z2329⟩,⟨(R u121 Z3150 121),(R Z7139 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4428,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1450 30),(R Z5467 u36 36),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2460 u44 44),Z6713,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3308,Z7278,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z187,Z3545,(R Z7466 u104 104),Z187⟩,⟨Z985,(R (R Z4811 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6088 u52 52) u116 116),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2798,Z6882,Z2798,Z2798⟩⟩,⟨⟨Z509,Z3750,(R (R Z7682 u52 52) u116 116),Z509⟩,⟨Z1168,Z5076,Z1168,Z1168⟩,⟨(R u108 Z2159 108),(R Z6319 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2953 57),(R (R Z7027 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,(R (R Z4004 u8 8) u72 72),Z680,Z680⟩,⟨(R Z1355 u94 94),Z5176,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2362,(R Z6596 u99 99),Z2362,Z2362⟩,⟨Z3201,Z7165,Z3201,Z3201⟩⟩,⟨⟨Z804,Z4548,Z804,Z804⟩,⟨(R u30 Z1515 30),(R Z5734 u56 56),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2499 57),Z6746,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3343,(R Z7308 u77 77),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3598,(R Z7504 u104 104),(R (R Z294 u69 69) u72 72)⟩,⟨Z1027,(R (R Z4856 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1898 101),(R Z6140 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2834,Z6915,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z555 91),Z3787,(R Z7788 u99 99),(R u91 Z555 91)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨(R u108 Z2257 108),(R Z6369 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7054 u77 77),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z4064,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u91 Z1383 91),(R Z5218 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z6619 u104 104),Z2389,Z2389⟩,⟨Z3253,(R Z7194 u104 104),Z3253,Z3253⟩⟩,⟨⟨(R u65 Z859 65),Z4652,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R Z5869 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,(R (R (R Z6775 u52 52) u77 77) u116 116),Z2585,Z2585⟩,⟨Z3386,(R (R Z7365 u77 77) u99 99),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3410,(R (R Z7371 u77 77) u104 104),(R u1 Z10 1)⟩,⟨Z885,Z4684,Z885,Z885⟩,⟨(R u91 Z1584 91),Z5954,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u98 98),(R Z6785 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z300,Z3613,Z7510,Z300⟩,⟨(R Z1038 u116 116),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1940 101),(R (R Z6155 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2842,(R Z6926 u77 77),Z2842,Z2842⟩⟩,⟨⟨Z566,Z3811,(R (R (R Z7793 u52 52) u99 99) u116 116),Z566⟩,⟨Z1203,(R Z5111 u56 56),Z1203,Z1203⟩,⟨(R u108 Z2263 108),Z6378,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7064 u52 52) u77 77) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,⟨(R u91 Z1389 91),(R Z5276 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,(R Z6624 u104 104),Z2403,Z2403⟩,⟨Z3262,(R Z7206 u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R Z7395 u77 77),(R u65 Z64 65)⟩,⟨Z920,(R (R Z4756 u8 8) u72 72),Z920,Z920⟩,⟨(R u30 Z1621 30),(R (R Z6014 u52 52) u116 116),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u37 Z2714 37),Z6827,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3665,(R (R Z7553 u52 52) u116 116),(R u1 Z417 1)⟩,⟨Z1107,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1107,Z1107⟩,⟨(R u101 Z2000 101),(R (R Z6219 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6953,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z596,Z3854,(R Z7815 u104 104),Z596⟩,⟨Z1240,Z5136,Z1240,Z1240⟩,⟨(R u37 Z2284 37),Z6473,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3116 57),(R (R Z7091 u52 52) u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z747,Z4272,Z747,Z747⟩,⟨(R u91 Z1422 91),(R Z5404 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,(R (R Z6693 u52 52) u116 116),Z2438,Z2438⟩,⟨Z3294,(R Z7260 u99 99),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R (R Z7453 u99 99) u104 104),(R u65 Z117 65)⟩,⟨(R u27 Z945 27),(R (R Z4782 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1658 u94 94),(R Z6065 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6871,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z488,Z3718,(R Z7662 u104 104),Z488⟩,⟨Z1134,Z5060,Z1134,Z1134⟩,⟨(R u34 Z2122 34),(R (R (R Z6278 u52 52) u77 77) u116 116),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2941 121),(R Z7008 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z3883,(R (R Z7849 u52 52) u116 116),Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5158,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R Z6582 u99 99),Z2341,Z2341⟩,⟨Z3172,(R Z7144 u99 99),Z3172,Z3172⟩⟩,⟨⟨Z778,Z4468,Z778,Z778⟩,⟨(R u30 Z1501 30),(R Z5550 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u108 Z2468 108),Z6725,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3313,Z7284,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3563,Z7477,(R Z192 u72 72)⟩,⟨Z1000,(R (R Z4826 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u37 Z1881 37),Z6098,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2804,Z6895,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z518 27),Z3758,(R (R Z7771 u99 99) u104 104),(R u27 Z518 27)⟩,⟨(R u85 Z1176 85),Z5089,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2188,(R (R Z6336 u52 52) u116 116),Z2188,Z2188⟩,⟨(R u121 Z2975 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4020 u8 8) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1365 27),(R Z5187 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2371,(R Z6607 u104 104),Z2371,Z2371⟩,⟨(R Z3210 u94 94),Z7170,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z822,(R Z4568 u36 36),Z822,Z822⟩,⟨(R u30 Z1522 30),(R Z5760 u36 36),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u121 Z2529 121),Z6759,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3357,(R (R (R Z7316 u52 52) u77 77) u116 116),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z7375 u77 77) u104 104),(R u65 Z21 65)⟩,⟨Z896,(R Z4712 u56 56),Z896,Z896⟩,⟨(R u91 Z1591 91),(R Z5966 u77 77),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,(R Z6797 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R Z324 u8 8),Z3632,(R Z7534 u99 99),(R Z324 u8 8)⟩,⟨(R u85 Z1069 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1959 37),Z6159,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2854,(R Z6931 u77 77),Z2854,Z2854⟩⟩,⟨⟨Z577,Z3817,(R Z7803 u104 104),Z577⟩,⟨(R Z1223 u56 56),Z5115,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2267 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3074 u52 52),Z7070,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z728,Z4144,Z728,Z728⟩,⟨(R u91 Z1393 91),(R Z5317 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R (R Z6657 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3267,(R (R Z7211 u52 52) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3469,(R Z7403 u104 104),(R Z87 u98 98)⟩,⟨Z926,(R (R Z4761 u8 8) u72 72),Z926,Z926⟩,⟨Z1631,Z6022,Z1631,Z1631⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3689,Z7558,(R u65 Z441 65)⟩,⟨Z1111,(R (R Z4903 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6228,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),(R Z6973 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z603,Z3861,Z7834,Z603⟩,⟨Z1249,Z5141,Z1249,Z1249⟩,⟨(R u37 Z2294 37),(R (R Z6479 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),(R Z7110 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z758,(R Z4329 u36 36),Z758,Z758⟩,⟨(R u91 Z1426 91),(R Z5421 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,(R (R Z6697 u52 52) u116 116),Z2445,Z2445⟩,⟨Z3299,(R Z7264 u99 99),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z149,Z3509,(R Z7458 u99 99),Z149⟩,⟨(R u91 Z967 91),(R (R Z4800 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z6070 u104 104),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2781,Z6875,Z2781,Z2781⟩⟩,⟨⟨Z498,Z3724,Z7673,Z498⟩,⟨Z1148,Z5065,Z1148,Z1148⟩,⟨(R u34 Z2137 34),Z6296,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2946,(R Z7013 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z673,(R (R Z3976 u8 8) u72 72),Z673,Z673⟩,⟨(R u30 Z1324 30),Z5163,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2351 u38 38),(R (R (R Z6588 u52 52) u99 99) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3179,(R Z7149 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z793,Z4520,Z793,Z793⟩,⟨(R u30 Z1507 30),(R Z5659 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,Z6734,Z2477,Z2477⟩,⟨Z3317,(R (R Z7289 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3574,Z7481,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1011 u52 52),(R (R Z4836 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1889 101),Z6114,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2819,(R Z6901 u77 77),Z2819,Z2819⟩⟩,⟨⟨(R u27 Z531 27),Z3764,(R (R Z7775 u99 99) u104 104),(R u27 Z531 27)⟩,⟨Z1182,Z5094,Z1182,Z1182⟩,⟨(R Z2222 u99 99),Z6343,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),(R Z7044 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z689,(R (R Z4032 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1372 27),Z5191,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2377,(R Z6611 u104 104),Z2377,Z2377⟩,⟨Z3233,(R (R Z7180 u77 77) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z827 u72 72),(R Z4584 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1526 30),(R Z5778 u36 36),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u34 Z2551 34),Z6763,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3375,(R (R Z7335 u77 77) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R Z7386 u77 77),(R u65 Z26 65)⟩,⟨(R Z906 u2 2),Z4732,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1598 91),Z5975,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6802 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3639,(R Z7538 u99 99),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1079 85),(R (R Z4883 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1969 37),(R Z6199 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,(R Z6938 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z587 u44 44),Z3824,(R Z7807 u104 104),(R Z587 u44 44)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5125,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),Z6400,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3094 108),(R (R Z7078 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z733,Z4160,Z733,Z733⟩,⟨(R u27 Z1398 27),(R Z5369 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,Z6663,Z2429,Z2429⟩,⟨Z3274,(R Z7229 u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3473,Z7408,(R u1 Z91 1)⟩,⟨Z931,(R (R Z4767 u8 8) u72 72),Z931,Z931⟩,⟨Z1650,Z6030,Z1650,Z1650⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6857 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z463,Z3694,(R (R Z7563 u52 52) u116 116),Z463⟩,⟨(R u30 Z1115 30),(R Z4942 u36 36),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u57 Z2070 57),(R Z6245 u77 77),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,Z3866,(R (R Z7838 u52 52) u116 116),Z608⟩,⟨(R Z1253 u72 72),Z5147,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2310 101),Z6486,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),Z7115,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,Z4412,Z770,Z770⟩,⟨(R u91 Z1430 91),Z5437,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,Z6702,Z2455,Z2455⟩,⟨Z3305,(R Z7269 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3539,(R Z7463 u104 104),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z977 91),(R (R Z4807 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6085 u52 52) u116 116),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2794,(R (R Z6879 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z506,Z3746,(R (R Z7678 u52 52) u116 116),Z506⟩,⟨Z1157,Z5071,Z1157,Z1157⟩,⟨Z2150,(R Z6315 u99 99),Z2150,Z2150⟩,⟨(R u57 Z2950 57),Z7024,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z3992 u8 8) u72 72),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1349,Z5172,Z1349,Z1349⟩,⟨Z2356,(R Z6593 u99 99),Z2356,Z2356⟩,⟨Z3195,Z7160,Z3195,Z3195⟩⟩,⟨⟨(R Z801 u8 8),Z4536,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1512 30),(R Z5716 u36 36),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u57 Z2490 57),Z6742,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3327,(R (R Z7299 u77 77) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3579,(R (R Z7485 u52 52) u116 116),(R (R Z271 u8 8) u38 38)⟩,⟨Z1018,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1894 101),(R Z6137 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2829 u56 56),(R Z6909 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3783,(R Z7785 u99 99),(R u91 Z548 91)⟩,⟨(R u85 Z1188 85),Z5099,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2254 108),(R Z6365 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2998,(R (R Z7049 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z710,(R (R Z4044 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1380 91),(R Z5204 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2381,Z2381⟩,⟨Z3245,Z7188,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z833 1),Z4620,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1560 27),(R Z5847 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 Z2561 34),(R (R Z6771 u77 77) u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3382,(R Z7340 u77 77),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3443,(R Z7390 u77 77),(R u65 Z33 65)⟩,⟨Z911,(R (R Z4751 u8 8) u72 72),Z911,Z911⟩,⟨Z1615,(R Z5999 u104 104),Z1615,Z1615⟩,⟨(R u37 Z2703 37),Z6823,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3645,(R Z7543 u104 104),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1973 37),(R Z6204 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2900,Z6944,Z2900,Z2900⟩⟩,⟨⟨(R Z591 u44 44),Z3835,(R Z7811 u104 104),(R Z591 u44 44)⟩,⟨Z1232,Z5131,Z1232,Z1232⟩,⟨(R u108 Z2275 108),(R Z6463 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),(R Z7086 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z738,Z4180,Z738,Z738⟩,⟨(R u27 Z1402 27),(R Z5379 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,(R (R Z6689 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3283,(R (R Z7234 u52 52) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3486,Z7428,(R u1 Z101 1)⟩,⟨Z935,(R (R Z4772 u8 8) u72 72),Z935,Z935⟩,⟨(R Z1654 u94 94),Z6044,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2760,(R Z6861 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R Z480 u2 2),Z3712,(R Z7655 u99 99),(R Z480 u2 2)⟩,⟨(R u85 Z1127 85),Z5039,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2100 121),(R (R Z6264 u77 77) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),(R Z7004 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z612,Z3876,(R (R Z7844 u52 52) u116 116),Z612⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5153 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2330,(R (R Z6571 u99 99) u104 104),Z2330,Z2330⟩,⟨Z3155,(R Z7140 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R Z774 u77 77),(R Z4432 u36 36),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1457 30),(R Z5468 u36 36),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u108 Z2462 108),(R Z6715 u77 77),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3309,(R (R Z7279 u52 52) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3546,(R Z7467 u104 104),(R Z188 u72 72)⟩,⟨Z989,(R (R (R Z4816 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R Z1791 u33 33),Z6092,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2800,Z6886,Z2800,Z2800⟩⟩,⟨⟨Z510,Z3752,(R (R Z7683 u52 52) u116 116),Z510⟩,⟨(R Z1170 u21 21),(R Z5078 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2162,Z6332,Z2162,Z2162⟩,⟨(R u57 Z2954 57),Z7029,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z4008 u8 8) u72 72),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R Z1356 u94 94),Z5177,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2365,(R Z6598 u99 99),Z2365,Z2365⟩,⟨(R Z3206 u94 94),Z7166,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z806,Z4552,Z806,Z806⟩,⟨(R u30 Z1516 30),Z5737,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u57 Z2503 57),Z6750,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3351,(R (R Z7311 u77 77) u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3599,Z7506,(R (R Z295 u69 69) u72 72)⟩,⟨Z1029,(R (R Z4857 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z6145,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2837,(R Z6917 u77 77),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z557 91),Z3789,(R Z7789 u99 99),(R u91 Z557 91)⟩,⟨Z1194,Z5106,Z1194,Z1194⟩,⟨(R u108 Z2258 108),(R Z6370 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7056 u77 77),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4072,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u91 Z1384 91),Z5235,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R Z6620 u104 104),Z2392,Z2392⟩,⟨Z3257,Z7196,Z3257,Z3257⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4660 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1570 27),(R Z5870 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6776 u77 77),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3388,(R (R (R (R Z7366 u52 52) u77 77) u99 99) u116 116),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R (R Z7372 u77 77) u104 104),(R u1 Z15 1)⟩,⟨Z887,Z4692,Z887,Z887⟩,⟨(R u91 Z1585 91),Z5956,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6789 u52 52) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨Z317,Z3614,Z7511,Z317⟩,⟨(R Z1039 u116 116),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1941 101),(R (R Z6156 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2847,(R (R (R Z6928 u52 52) u77 77) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z567,Z3813,(R Z7794 u99 99),Z567⟩,⟨Z1206,Z5112,Z1206,Z1206⟩,⟨(R u108 Z2264 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7065 u77 77),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z725,Z4116,Z725,Z725⟩,⟨(R u91 Z1390 91),(R Z5294 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R Z6625 u104 104),Z2404,Z2404⟩,⟨Z3263,(R Z7207 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R Z7397 u77 77),(R u65 Z66 65)⟩,⟨Z921,(R (R Z4757 u8 8) u72 72),Z921,Z921⟩,⟨(R u30 Z1622 30),(R (R Z6016 u52 52) u116 116),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2729 101),(R (R Z6848 u99 99) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3666,Z7554,(R u1 Z424 1)⟩,⟨Z1108,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1108,Z1108⟩,⟨(R (R Z2009 u99 99) u104 104),Z6221,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z6955 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3858,(R Z7816 u104 104),(R u108 Z598 108)⟩,⟨Z1242,Z5137,Z1242,Z1242⟩,⟨(R u37 Z2285 37),Z6476,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3117 57),Z7092,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z749,Z4304,Z749,Z749⟩,⟨(R u91 Z1423 91),(R Z5412 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R (R Z6694 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3295,(R (R (R Z7261 u52 52) u99 99) u116 116),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R Z7455 u99 99),(R u65 Z125 65)⟩,⟨(R u27 Z951 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6066 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6872,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z491,Z3719,(R (R (R Z7663 u52 52) u104 104) u116 116),Z491⟩,⟨Z1137,Z5061,Z1137,Z1137⟩,⟨(R u34 Z2126 34),(R Z6282 u77 77),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2943 121),(R Z7010 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z644,Z3885,(R (R Z7850 u52 52) u116 116),Z644⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5159,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R (R Z6585 u52 52) u99 99) u116 116),Z2342,Z2342⟩,⟨(R u30 Z3173 30),(R Z7146 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z784,Z4472,Z784,Z784⟩,⟨(R u30 Z1502 30),(R Z5604 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2471,(R (R Z6727 u52 52) u116 116),Z2471,Z2471⟩,⟨Z3314,Z7285,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3564,Z7478,(R Z193 u72 72)⟩,⟨Z1001,(R (R Z4827 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R Z6105 u77 77),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,(R (R Z6897 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z522 27),Z3760,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u27 Z522 27)⟩,⟨(R u85 Z1177 85),Z5090,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2193 u44 44),Z6340,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),Z7034,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z686,(R (R Z4021 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1367 27),(R Z5188 u56 56),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2373,(R Z6608 u104 104),Z2373,Z2373⟩,⟨Z3211,(R Z7174 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4573 u36 36) u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1523 30),(R Z5767 u36 36),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2537,(R (R Z6760 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3359,(R Z7317 u77 77),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R (R Z7376 u77 77) u104 104),(R u65 Z22 65)⟩,⟨Z898,(R Z4716 u56 56),Z898,Z898⟩,⟨(R u91 Z1592 91),Z5969,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),(R Z6798 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z326,Z3633,(R (R (R Z7535 u52 52) u99 99) u116 116),Z326⟩,⟨(R u85 Z1070 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1960 37),(R Z6169 u77 77),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2855,Z6932,Z2855,Z2855⟩⟩,⟨⟨Z579,Z3818,(R (R (R Z7804 u52 52) u104 104) u116 116),Z579⟩,⟨(R (R Z1224 u8 8) u56 56),Z5116,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2268 108),Z6392,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7073 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z729,Z4148,Z729,Z729⟩,⟨(R u27 Z1395 27),(R Z5342 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R (R Z6658 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3268,Z7212,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7405,Z88⟩,⟨Z927,(R (R (R Z4764 u8 8) u56 56) u72 72),Z927,Z927⟩,⟨Z1640,Z6023,Z1640,Z1640⟩,⟨(R u101 Z2738 101),(R Z6853 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,Z7559,(R u65 Z447 65)⟩,⟨(R u30 Z1112 30),Z4906,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6233 u77 77),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2926 57),(R Z6974 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z604 108),Z3862,Z7835,(R u108 Z604 108)⟩,⟨(R Z1250 u72 72),(R Z5144 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2296 37),(R (R Z6480 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3136 121),Z7112,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z759,(R Z4332 u36 36),Z759,Z759⟩,⟨(R u91 Z1427 91),(R Z5427 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,(R (R Z6698 u52 52) u116 116),Z2449,Z2449⟩,⟨Z3301,(R Z7266 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3512,(R Z7459 u99 99),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z970 91),(R (R Z4801 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z6071 u104 104),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2790,Z6876,Z2790,Z2790⟩⟩,⟨⟨Z499,Z3742,(R (R Z7674 u52 52) u116 116),Z499⟩,⟨Z1154,Z5066,Z1154,Z1154⟩,⟨(R Z2140 u44 44),Z6301,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7014 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u30 Z674 30),(R (R Z3980 u8 8) u72 72),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1331,Z5165,Z1331,Z1331⟩,⟨(R Z2353 u38 38),(R Z6589 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,(R Z7150 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z796,Z4524,Z796,Z796⟩,⟨(R u30 Z1509 30),(R Z5671 u36 36),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u108 Z2480 108),Z6736,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3319,Z7290,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z247,Z3575,Z7482,Z247⟩,⟨(R Z1013 u52 52),(R (R Z4837 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1890 101),Z6124,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2821,Z6903,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z541 91),Z3775,(R Z7782 u99 99),(R u91 Z541 91)⟩,⟨Z1184,Z5095,Z1184,Z1184⟩,⟨(R u108 Z2251 108),Z6344,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2980 121),(R Z7045 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u30 Z690 30),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1377 27),Z5192,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2378,Z2378⟩,⟨Z3234,(R Z7183 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R Z828 u72 72),(R Z4588 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1553,(R (R Z5785 u36 36) u56 56),Z1553,Z1553⟩,⟨(R u34 Z2558 34),(R Z6765 u77 77),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3376,(R Z7337 u77 77),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R Z7387 u77 77),(R u65 Z27 65)⟩,⟨(R Z908 u2 2),(R (R Z4736 u8 8) u72 72),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1606,(R Z5993 u99 99),Z1606,Z1606⟩,⟨(R (R Z2645 u99 99) u116 116),Z6803,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3641,(R Z7540 u104 104),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4884 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R Z6201 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2887,Z6940,Z2887,Z2887⟩⟩,⟨⟨(R Z588 u44 44),Z3825,(R (R (R Z7808 u52 52) u104 104) u116 116),(R Z588 u44 44)⟩,⟨Z1228,Z5127,Z1228,Z1228⟩,⟨(R u108 Z2272 108),(R Z6460 u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3097 108),Z7079,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z734,Z4161,Z734,Z734⟩,⟨(R u27 Z1399 27),(R Z5373 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,Z6666,Z2430,Z2430⟩,⟨Z3276,(R Z7230 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3475,Z7409,(R u1 Z92 1)⟩,⟨Z932,(R (R Z4768 u8 8) u72 72),Z932,Z932⟩,⟨Z1651,Z6033,Z1651,Z1651⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6858 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z472,Z3696,Z7564,Z472⟩,⟨(R u85 Z1122 85),(R Z5008 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u57 Z2074 57),(R (R Z6258 u77 77) u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z609 108),Z3868,(R (R Z7839 u52 52) u116 116),(R u108 Z609 108)⟩,⟨Z1254,(R Z5148 u36 36),Z1254,Z1254⟩,⟨(R u101 Z2313 101),Z6488,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),Z7116,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z771 u77 77),Z4416,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1446,(R Z5460 u56 56),Z1446,Z1446⟩,⟨(R Z2457 u44 44),Z6710,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3306,(R Z7270 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z176,Z3540,(R (R (R Z7464 u52 52) u104 104) u116 116),Z176⟩,⟨(R u91 Z979 91),(R (R Z4808 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6086 u52 52) u116 116),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2795,(R (R Z6880 u52 52) u116 116),Z2795,Z2795⟩⟩,⟨⟨Z507,Z3747,Z7679,Z507⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨(R u108 Z2155 108),(R Z6317 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z678,(R (R Z3996 u8 8) u72 72),Z678,Z678⟩,⟨Z1353,(R Z5174 u56 56),Z1353,Z1353⟩,⟨Z2358,(R Z6594 u99 99),Z2358,Z2358⟩,⟨Z3196,(R (R Z7163 u52 52) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R Z802 u8 8),(R Z4540 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1513 30),(R Z5721 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u57 Z2493 57),(R (R Z6744 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3337,(R Z7301 u77 77),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3589,Z7486,(R (R Z272 u2 2) u38 38)⟩,⟨Z1021,(R (R Z4852 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1895 101),(R Z6138 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2830 u56 56),Z6911,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R Z7786 u99 99),(R u91 Z550 91)⟩,⟨(R u85 Z1189 85),Z5100,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2255 108),(R Z6366 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2999,Z7050,Z2999,Z2999⟩⟩,⟨⟨Z712,(R (R Z4048 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1381 91),Z5209,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z6617 u104 104),Z2382,Z2382⟩,⟨Z3247,Z7190,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z840 1),Z4624,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1564 27),(R Z5848 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),(R Z6773 u77 77),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3384,(R Z7341 u77 77),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3445,(R (R (R Z7392 u52 52) u77 77) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,(R (R Z4752 u8 8) u72 72),Z913,Z913⟩,⟨(R u30 Z1617 30),(R Z6000 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u37 Z2706 37),Z6824,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z406,Z3651,(R Z7544 u104 104),Z406⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6212,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6945,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z592,Z3839,(R (R (R Z7812 u52 52) u104 104) u116 116),Z592⟩,⟨Z1234,Z5132,Z1234,Z1234⟩,⟨Z2276,(R Z6464 u104 104),Z2276,Z2276⟩,⟨(R u57 Z3110 57),(R Z7087 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z739,Z4188,Z739,Z739⟩,⟨(R u27 Z1403 27),(R Z5380 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R (R Z6690 u52 52) u116 116),Z2434,Z2434⟩,⟨(R Z3288 u56 56),Z7235,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z113,Z3488,(R (R Z7430 u52 52) u116 116),Z113⟩,⟨Z936,(R (R (R Z4774 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨(R Z1655 u94 94),Z6046,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2762,(R Z6862 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z481 u2 2),Z3713,(R (R (R Z7656 u52 52) u99 99) u116 116),(R Z481 u2 2)⟩,⟨(R u85 Z1128 85),Z5041,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2106 121),(R Z6270 u77 77),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,Z3880,(R (R Z7845 u52 52) u116 116),Z639⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2332,(R (R Z6572 u99 99) u104 104),Z2332,Z2332⟩,⟨Z3158,(R (R (R Z7141 u52 52) u99 99) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z775,Z4444,Z775,Z775⟩,⟨(R Z1473 u21 21),(R Z5472 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2464,Z6719,Z2464,Z2464⟩,⟨Z3310,Z7281,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3547,Z7474,(R Z189 u72 72)⟩,⟨Z990,(R (R Z4817 u8 8) u72 72),Z990,Z990⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z6093,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2801,Z6889,Z2801,Z2801⟩⟩,⟨⟨Z511,Z3754,(R (R Z7684 u52 52) u116 116),Z511⟩,⟨Z1173,Z5081,Z1173,Z1173⟩,⟨(R Z2168 u98 98),(R (R Z6333 u52 52) u116 116),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2956 57),Z7030,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z682,(R (R (R Z4009 u8 8) u36 36) u72 72),Z682,Z682⟩,⟨Z1357,Z5180,Z1357,Z1357⟩,⟨Z2368,(R Z6600 u99 99),Z2368,Z2368⟩,⟨(R Z3207 u94 94),(R (R Z7167 u52 52) u116 116),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z809,(R Z4556 u36 36),Z809,Z809⟩,⟨(R u30 Z1518 30),(R Z5747 u56 56),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 Z2516 121),Z6752,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3352,(R (R Z7312 u77 77) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3602,Z7507,(R (R Z296 u69 69) u72 72)⟩,⟨Z1032,(R (R Z4858 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6152,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2839,(R Z6920 u77 77),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z558 91),Z3791,(R Z7790 u99 99),(R u91 Z558 91)⟩,⟨Z1199,Z5107,Z1199,Z1199⟩,⟨(R u108 Z2259 108),(R Z6371 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7059 u77 77) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4080,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u91 Z1385 91),Z5236,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2395,(R Z6621 u104 104),Z2395,Z2395⟩,⟨Z3258,(R (R Z7198 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4664,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1571 27),(R Z5871 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),(R Z6777 u77 77),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3390,(R (R Z7367 u77 77) u99 99),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39461 ok39461)
