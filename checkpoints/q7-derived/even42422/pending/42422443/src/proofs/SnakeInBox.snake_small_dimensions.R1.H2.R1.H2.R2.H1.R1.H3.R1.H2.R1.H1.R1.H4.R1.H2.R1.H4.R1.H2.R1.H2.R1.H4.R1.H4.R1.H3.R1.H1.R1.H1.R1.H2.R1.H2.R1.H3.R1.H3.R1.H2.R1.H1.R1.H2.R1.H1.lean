import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213927612460) (lf 57349) (lf 57349)) (node (lf 1342130966965354530) (lf 810742500590780460) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698569875) (lf 7231763265011608305676) (lf 14698569875) (lf 14698569875)) (lf 16712114405)) (node (node (lf 83572548485252) (lf 126456924700774) (lf 83572548485252) (lf 83572548485252)) (node (lf 417815) (lf 954858788983832622) (lf 417815) (lf 417815)) (node (lf 53332690001951) (lf 7231817312605183361044) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711701987074490430)) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472891) (lf 8265006135112823734324) (lf 139101174472891) (lf 139101174472891)) (node (lf 9003074083391570215076) (lf 8781713118765142343716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244315)) (node (node (lf 4362330137) (lf 1026937276360065108) (lf 4362330137) (lf 4362330137)) (node (lf 11953868501719538221060) (lf 12013748250) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9298226494919463764140) (lf 3424599))) (node (node (node (lf 1138823) (lf 136349106659448) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 1008908580776837178) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416725) (lf 107761535320076) (lf 16443416725) (lf 16443416725)) (lf 2023655)) (node (node (lf 6346382602072256233604) (lf 1080950781316562974) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361316282518) (lf 1144016570403504186) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 8707745989688981749780) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808577)) (node (node (lf 1253527) (lf 1144021519816441908) (lf 1253527) (lf 1253527)) (node (lf 9298023808194401697964) (lf 1144030862041055304) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16175128745) (lf 122059079008326) (lf 16175128745) (lf 16175128745)) (lf 3162411)) (node (node (lf 1017911383462019235) (lf 1144031962425442390) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1035945575865442498) (lf 12617932860) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507192090799) (lf 3309923))) (node (node (node (lf 4630814725) (lf 1035911486507892760) (lf 4630814725) (lf 4630814725)) (node (lf 130853629116558) (lf 1135043455203901560) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101255833) (lf 76974404534284) (lf 15101255833) (lf 15101255833)) (lf 17114833147)) (node (node (lf 9731956877) (lf 1080971124227833896) (lf 9731956877) (lf 9731956877)) (node (lf 12953526441) (lf 1135030261869674592) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 122056126218266) (lf 8657838161) (lf 8657838161)) (lf 3162371)) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 9372081019704308629600) (lf 12953575583) (lf 12953575583)) (node (lf 893035) (lf 8191246189211708604484) (lf 893035) (lf 893035)) (lf 3359035)) (node (node (lf 8412490009117514285188) (lf 1117018061242564708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 16577708126) (lf 1695939) (lf 1695939)) (lf 70926084202577) (lf 3408241))) (node (node (node (lf 9666409167489918418951) (lf 107214464581684) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 93091568007182266614972436) (lf 783718704608559144) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 745499) (lf 9530114062) (lf 745499) (lf 745499)) (lf 114852675792889672658419772)) (node (node (lf 10182981059645083369476) (lf 1116987274916986924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126003273486450842) (lf 8855301941074556616748) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328208785445) (lf 122056797306916) (lf 64328208785445) (lf 64328208785445)) (lf 3293453)) (node (node (lf 6375596047) (lf 1144021520621748288) (lf 6375596047) (lf 6375596047)) (node (lf 106115624304824) (lf 9530433550) (lf 106115624304824) (lf 106115624304824)) (lf 62129722662957) (lf 3162443)) (node (node (lf 1333096278779019300) (lf 1135043458626453624) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 13893165199) (lf 1112518863486812228) (lf 13893165199) (lf 13893165199)) (lf 1859795) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 105562781081664) (lf 155655) (lf 155655)) (node (lf 3020201997) (lf 1026915282704957484) (lf 3020201997) (lf 3020201997)) (node (lf 5704933397) (lf 666609716033650700) (lf 5704933397) (lf 5704933397)) (lf 16980549845)) (node (node (lf 92369178460292) (lf 136352529350776) (lf 92369178460292) (lf 92369178460292)) (node (lf 1515687) (lf 1144009973333737518) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 8191093040436098662420) (lf 69825364418591) (lf 69825364418591)) (lf 140203773386943)) (node (node (lf 10268893319) (lf 107214463893556) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 8265006138411358617658) (lf 139100906021021) (lf 139100906021021)) (node (lf 13208400238163494748198) (lf 12617121852) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440927)) (node (node (lf 158333969612824) (lf 1080980471888609364) (lf 158333969612824) (lf 158333969612824)) (node (lf 1026937276964839618) (lf 891797393312735258) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856929839) (lf 3178845))) (node (node (node (lf 1204363) (lf 139647641542782) (lf 1204363) (lf 1204363)) (node (lf 129754989961356) (lf 1144019868133081152) (lf 129754989961356) (lf 129754989961356)) (node (lf 52232641470535) (lf 129751768203276) (lf 52232641470535) (lf 52232641470535)) (lf 13872528070710259515448)) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 136349911810120) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 1062930883168305172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590897)) (node (node (lf 1515673) (lf 954870335869190202) (lf 1515673) (lf 1515673)) (node (lf 1564735) (lf 1144040757645852744) (lf 1564735) (lf 1564735)) (node (lf 16711983273) (lf 14898937936) (lf 16711983273) (lf 16711983273)) (lf 3440943)) (node (node (lf 55528894308389) (lf 1035951072684589152) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 13154803780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735759) (lf 3359079))) (node (node (node (lf 1613957) (lf 1135014318682636312) (lf 1613957) (lf 1613957)) (node (lf 434227) (lf 9371720692151699734552) (lf 434227) (lf 434227)) (node (lf 16711852185) (lf 6051198666989325418510) (lf 16711852185) (lf 16711852185)) (lf 17114816747)) (node (node (lf 5570207763) (lf 878297596391964716) (lf 5570207763) (lf 5570207763)) (node (lf 16711622825) (lf 1135033560404557926) (lf 16711622825) (lf 16711622825)) (node (lf 1843422) (lf 8781532969282489057306) (lf 1843422) (lf 1843422)) (lf 3260675)) (node (node (lf 846763051944411276) (lf 1008911878976176192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325179) (lf 1112479277309526028) (lf 17114325179) (lf 17114325179)) (node (lf 876643) (lf 999906878006476868) (lf 876643) (lf 876643)) (lf 3375425)) (node (node (lf 1368103) (lf 1144039662764933220) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 16577822828) (lf 1794243) (lf 1794243)) (lf 16175186156) (lf 3424627))) (node (node (node (lf 1630343) (lf 107215269888064) (lf 1630343) (lf 1630343)) (node (lf 103915996881045) (lf 783720903631814700) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 9530507278) (lf 14967070875) (lf 14967070875)) (lf 1139548161054703804)) (node (node (lf 99516339658901) (lf 1144021519279570988) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026797) (lf 1144008871808401452) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676963) (lf 7231970443788607258660) (lf 15906676963) (lf 15906676963)) (lf 3260687)) (node (node (lf 87421577519247) (lf 125357412614216) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 738671706172063764) (lf 1597507) (lf 1597507)) (lf 13429788193594314407980) (lf 3342667)) (node (node (lf 11342766245) (lf 774702708455473176) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 108859637760070) (lf 62128917192777) (lf 62128917192777)) (lf 2007157) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 116561319952468) (lf 548883) (lf 548883)) (node (lf 7315234829) (lf 1144008873016803372) (lf 7315234829) (lf 7315234829)) (node (lf 7852433429) (lf 7231817308207136849932) (lf 7852433429) (lf 7852433429)) (lf 16443416757)) (node (node (lf 1155085) (lf 878294296917508126) (lf 1155085) (lf 1155085)) (node (lf 1466535) (lf 102265050955834) (lf 1466535) (lf 1466535)) (node (lf 12913288357932668993566) (lf 107762072190996) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 1148553160883421374)) (node (node (lf 14429642887) (lf 1026927929504596020) (lf 14429642887) (lf 14429642887)) (node (lf 106115557073053) (lf 1135012667535720512) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040911015) (lf 12617515068) (lf 16040911015) (lf 16040911015)) (lf 3277089)) (node (node (lf 158336117375000) (lf 1144030862913814612) (lf 158336117375000) (lf 158336117375000)) (node (lf 8412670172895966150788) (lf 12013830180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61030076833839) (lf 3293533))) (node (node (node (lf 1597587) (lf 878300893584719896) (lf 1597587) (lf 1597587)) (node (lf 4228243471) (lf 136349106503752) (lf 4228243471) (lf 4228243471)) (node (lf 14967038163) (lf 8191237151226128269324) (lf 14967038163) (lf 14967038163)) (lf 2056315)) (node (node (lf 1215997190170861574) (lf 878304193193394216) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8120705081) (lf 1026937273742819412) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 90170288537626) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889525313)) (node (node (lf 1270064576834265106) (lf 1080966174479351866) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523358271) (lf 8855446079352376918102) (lf 8523358271) (lf 8523358271)) (node (lf 131956832239784) (lf 129757271130206) (lf 131956832239784) (lf 131956832239784)) (lf 3473717)) (node (node (lf 88255274414894044026257412) (lf 1117015862219309152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876611) (lf 13289021510) (lf 876611) (lf 876611)) (lf 9372026984762366017710) (lf 3539303))) (node (node (node (lf 11074183301) (lf 107213659275304) (lf 11074183301) (lf 11074183301)) (node (lf 1482931) (lf 1143997876692123672) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227672) (lf 6051225688587089690638) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2072701)) (node (node (lf 10403111059) (lf 878307491996762156) (lf 10403111059) (lf 10403111059)) (node (lf 4094124059) (lf 8264916051025648255006) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 1071941381092147226) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 846763051944411276) (lf 1035933476740448320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 16577036300) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 1062958370958999622) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 16577839214) (lf 1925259) (lf 1925259)) (lf 2056437) (lf 3375481))) (node (node (node (lf 13356032135) (lf 116561320050772) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 954857689472204844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402709) (lf 891790800135438350) (lf 8389402709) (lf 8389402709)) (lf 139104597409980)) (node (node (lf 6641530511650192507012) (lf 107214061240366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860077) (lf 9150593961442522431532) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 882795692287361060) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 122608365592731) (lf 136348770959432) (lf 122608365592731) (lf 122608365592731)) (node (lf 811075) (lf 12013699092) (lf 811075) (lf 811075)) (lf 132507057823917) (lf 3260753)) (node (node (lf 1384613) (lf 123155772473440) (lf 1384613) (lf 1384613)) (node (lf 184725470445649) (lf 122053777408080) (lf 184725470445649) (lf 184725470445649)) (lf 8121131061) (lf 83572548526104)))) (node (node (node (node (lf 1138821) (lf 123158389719136) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 98965710766132) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916693) (lf 7231862344203410636812) (lf 14295916693) (lf 14295916693)) (lf 974951)) (node (node (lf 147337511018500) (lf 954849991749959710) (lf 147337511018500) (lf 147337511018500)) (node (lf 2023615) (lf 1026922980091658298) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 129752305074196) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377)) (node (node (lf 3825410069) (lf 1116991672963498036) (lf 3825410069) (lf 3825410069)) (node (lf 139100905971885) (lf 9371954901322555981888) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175128805) (lf 129755526299716) (lf 16175128805) (lf 16175128805)) (lf 3309861)) (node (node (lf 811043) (lf 1080981571400237142) (lf 811043) (lf 811043)) (node (lf 12027736550504451858498) (lf 135800692539428) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 13503521126143666995246) (lf 3277151))) (node (node (node (lf 2483134469) (lf 107212584845336) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 1035951069262037088) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255893) (lf 8191246158425383026700) (lf 15101255893) (lf 15101255893)) (lf 8523833451)) (node (node (lf 7600770206283894702214) (lf 963877533915988008) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953526453) (lf 1135024764311535702) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 103364428267546) (lf 794719) (lf 794719)) (lf 70926620958785)) (node (node (lf 8043492070650799079562) (lf 1144016569262653498) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228243487) (lf 9298240000213807661152) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 15838740588) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 125906229469349) (lf 1144037463741677664) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 1466448) (lf 1679555) (lf 1679555)) (lf 9372022478413690945710) (lf 3309933))) (node (node (node (lf 1543626759) (lf 95667981738030) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1008893188419354654) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 90169483231246) (lf 1794139) (lf 1794139)) (lf 70926889492541)) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 8855446048566051340318) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 103365099356196) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 2080595983) (lf 1116998270033264704) (lf 2080595983) (lf 2080595983)) (node (lf 8657575993) (lf 738668407637180430) (lf 8657575993) (lf 8657575993)) (node (lf 68727060930667) (lf 8781713150650979549278) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 15503581351) (lf 1117024662070427760) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 2023552) (lf 15906480269) (lf 15906480269)) (lf 2023635) (lf 3506553))) (node (node (node (lf 11342585989) (lf 123155772080195) (lf 11342585989) (lf 11342585989)) (node (lf 466995) (lf 1116987276057837612) (lf 466995) (lf 466995)) (node (lf 191323345469524) (lf 999877191192526862) (lf 191323345469524) (lf 191323345469524)) (lf 69827243663455)) (node (node (lf 7822230220957683957892) (lf 1035923581135798318) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570810925) (lf 1144009971320029230) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547813) (lf 1062939679261327396) (lf 16443547813) (lf 16443547813)) (lf 3408153)) (node (node (lf 999886538786652302) (lf 139651063988296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1859779) (lf 98416223453204) (lf 1859779) (lf 1859779)) (lf 9298240007368016167116) (lf 3391829)) (node (node (lf 7181131823) (lf 1008893187614048286) (lf 7181131823) (lf 7181131823)) (node (lf 14430150867) (lf 130850474614894) (lf 14430150867) (lf 14430150867)) (lf 7852564565) (lf 86871083409438))))) (node (node (node (node (node (lf 155653) (lf 95667176431662) (lf 155653) (lf 155653)) (node (lf 1342130966965370914) (lf 864785696119324716) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8043744303020015894674) (lf 8707502790911056789516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114389)) (node (node (lf 92368641507460) (lf 131951865454704) (lf 92368641507460) (lf 92368641507460)) (node (lf 93696104730989123072213014) (lf 1026916383021891630) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 90169885884436) (lf 69825498701855) (lf 69825498701855)) (lf 115457101795695841518534718)) (node (node (lf 84023517438318590189256710) (lf 1144021519413788718) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399665325) (lf 9298023803242437673012) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 1071946879858491428) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 6509813785) (lf 1035944471856726100) (lf 6509813785) (lf 6509813785)) (node (lf 11953940559313576148996) (lf 10335739930) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9298240007367613317292) (lf 3473751))) (node (node (node (lf 1204359) (lf 136352529252472) (lf 1204359) (lf 1204359)) (node (lf 103365704188044) (lf 1008911879311720512) (lf 103365704188044) (lf 103365704188044)) (node (lf 134704470204565) (lf 108861046964236) (lf 134704470204565) (lf 134704470204565)) (lf 2023639)) (node (node (lf 7526974222789667537028) (lf 1080971123556745246) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515577) (lf 1135012669683630144) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 8781532965983954173972) (lf 140202699579551) (lf 140202699579551)) (lf 70927023743073)) (node (node (lf 12416393365) (lf 864793392365174842) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401632412) (lf 1144031961552699464) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16711999657) (lf 129755660517446) (lf 16711999657) (lf 16711999657)) (lf 3195179)) (node (node (lf 1351717) (lf 1144031966183538774) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 12617441340) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203907735783) (lf 3375461))) (node (node (node (lf 1155205) (lf 1080947482781679640) (lf 1155205) (lf 1155205)) (node (lf 130854635823246) (lf 1144050654458658936) (lf 130854635823246) (lf 130854635823246)) (node (lf 16711868569) (lf 8707863078881247084556) (lf 16711868569) (lf 16711868569)) (lf 16980599019)) (node (node (lf 9731948684) (lf 1116999921246863400) (lf 9731948684) (lf 9731948684)) (node (lf 12953526425) (lf 1144037461124431968) (lf 12953526425) (lf 12953526425)) (node (lf 794705) (lf 129752707727386) (lf 794705) (lf 794705)) (lf 3195139)) (node (node (lf 103914386186389) (lf 954870336271843392) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114341567) (lf 9372063014101892137072) (lf 17114341567) (lf 17114341567)) (node (lf 7449960547) (lf 8781541999571487998020) (lf 7449960547) (lf 7449960547)) (lf 3391803)) (node (node (lf 8412526037914533249156) (lf 1117018065000661092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 15838576691) (lf 1794255) (lf 1794255)) (lf 70926084186193) (lf 3482023))) (node (node (node (lf 1171591) (lf 102265051504698) (lf 1171591) (lf 1171591)) (node (lf 103916265447589) (lf 837761900137103400) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 122055320911886) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 10182981059645284720644) (lf 1116999921515298860) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126004372998078618) (lf 9150449846254446313516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426180) (lf 129753378816036) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3326221)) (node (node (lf 6375858207) (lf 116561319460936) (lf 6375858207) (lf 6375858207)) (node (lf 12953567420) (lf 16577052686) (lf 12953567420) (lf 12953567420)) (lf 68726792429613) (lf 3195211)) (node (node (lf 1333096278779019300) (lf 1144050654123114616) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 16040845519) (lf 1112519962998456388) (lf 16040845519) (lf 16040845519)) (lf 1859763) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 107215269789760) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 1035922481959714860) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 8707529812508821061644) (lf 46734814781461) (lf 46734814781461)) (lf 16980549813)) (node (node (lf 1155211) (lf 138551552606332) (lf 1155211) (lf 1155211)) (node (lf 1515671) (lf 837768497206870068) (lf 1515671) (lf 1515671)) (node (lf 12913288357932669026390) (lf 8707601874500905631764) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 1148555360443678942)) (node (node (lf 10671546515) (lf 954870335466537012) (lf 10671546515) (lf 10671546515)) (node (lf 106115557138605) (lf 1144016568389795898) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400242012120989734) (lf 122058407919676) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178785)) (node (node (lf 158336117096472) (lf 1117009265149542484) (lf 158336117096472) (lf 158336117096472)) (node (lf 954875284410613892) (lf 135800021450778) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826572574823) (lf 3195229))) (node (node (node (lf 1335435) (lf 139651064135806) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 116557896908872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248672278) (lf 130851279847436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1693419988264583224)) (node (node (lf 148436083138566) (lf 878296496611885096) (lf 148436083138566) (lf 148436083138566)) (node (lf 8120639541) (lf 138548935098440) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 1071938082557263892) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590881)) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 1144046255204073544) (lf 4362592315) (lf 4362592315)) (node (lf 16712081577) (lf 15838576720) (lf 16712081577) (lf 16712081577)) (lf 3375413)) (node (node (lf 55528894341157) (lf 1080987065200279648) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 13154312260) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727) (lf 3408231))) (node (node (node (lf 10000375941) (lf 1143997877564981272) (lf 10000375941) (lf 10000375941)) (node (lf 483379) (lf 6862999526919656341528) (lf 483379) (lf 483379)) (node (lf 16711950489) (lf 81373390077966) (lf 16711950489) (lf 16711950489)) (lf 17114816731)) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1135043456009207928) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 891797393983979546) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 86321998758028) (lf 1008913531800387648) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819226783) (lf 9395658764) (lf 12819226783) (lf 12819226783)) (node (lf 1007723) (lf 8781713136357328388164) (lf 1007723) (lf 1007723)) (lf 3440961)) (node (node (lf 3154452519) (lf 1080990367493259366) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 15972810803) (lf 1925315) (lf 1925315)) (lf 958563) (lf 3473779))) (node (node (node (lf 10134610055) (lf 10470121544) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460773) (lf 810742501396086828) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 882783597659455502) (lf 16846119067) (lf 16846119067)) (lf 139105000128700)) (node (node (lf 117108525703317) (lf 878300895061114926) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723839311931) (lf 8265105209906579554348) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789637) (lf 7305757420083579682852) (lf 15369789637) (lf 15369789637)) (lf 3326223)) (node (node (lf 122606218076311) (lf 126456924258376) (lf 122606218076311) (lf 122606218076311)) (node (lf 565315) (lf 738671710735466516) (lf 565315) (lf 565315)) (lf 13429788191944845590572) (lf 3178833)) (node (node (lf 1384615) (lf 94568470151212) (lf 1384615) (lf 1384615)) (node (lf 1513271053890756680) (lf 135802974240838) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389599349) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 117657408987222) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 864786795630952494) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 693631313797922828) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040562678857908)) (node (node (lf 17985282052) (lf 810734803673841694) (lf 17985282052) (lf 17985282052)) (node (lf 1466519) (lf 954865386053599290) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 108861583835156) (lf 123710025195735) (lf 123710025195735)) (lf 9408965512754617893054)) (node (node (lf 7895918115861830975622) (lf 1035926879670681652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472877) (lf 8855446067257749012544) (lf 139101174472877) (lf 139101174472877)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959)) (lf 3326241)) (node (node (lf 1335331) (lf 1144030866671910996) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 16577232932) (lf 1630279) (lf 1630279)) (lf 69826438324271) (lf 3342685))) (node (node (node (lf 1597603) (lf 878304192119652376) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 1008922874427998292) (lf 7449468943) (lf 7449468943)) (node (lf 14967038151) (lf 8707745985290935238668) (lf 14967038151) (lf 14967038151)) (lf 8523849851)) (node (node (lf 87420906365063) (lf 878307491728326696) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825541145) (lf 1117009266290393172) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 7231862351899992031258) (lf 1843297) (lf 1843297)) (lf 70926889394241)) (node (node (lf 102815008792731) (lf 1080971125435793466) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 9150621006130030886998) (lf 4228341807) (lf 4228341807)) (node (lf 136354878750888) (lf 130856782774366) (lf 136354878750888) (lf 136354878750888)) (lf 3506485)) (node (node (lf 125906229436579) (lf 1117015865977405536) (lf 125906229436579) (lf 125906229436579)) (node (lf 876635) (lf 13288529990) (lf 876635) (lf 876635)) (lf 8855513644349823500462) (lf 3195245))) (node (node (node (lf 13221666949) (lf 94568470110252) (lf 13221666949) (lf 13221666949)) (node (lf 1532083) (lf 8855446045267516456984) (lf 1532083) (lf 1532083)) (node (lf 136353804877976) (lf 84671925010446) (lf 136353804877976) (lf 136353804877976)) (lf 8389615725)) (node (node (lf 14161240211) (lf 107213927022636) (lf 14161240211) (lf 14161240211)) (node (lf 8254890043) (lf 9371720695450234617886) (lf 8254890043) (lf 8254890043)) (node (lf 15504007331) (lf 84670985928730) (lf 15504007331) (lf 15504007331)) (lf 3358983)) (node (node (lf 103364630315148) (lf 1035935129564659776) (lf 103364630315148) (lf 103364630315148)) (node (lf 8657575999) (lf 1112496869495832588) (lf 8657575999) (lf 8657575999)) (node (lf 16040943843) (lf 1062971565098647632) (lf 16040943843) (lf 16040943843)) (lf 3227973)) (node (node (lf 15503532199) (lf 1144040758518464614) (lf 15503532199) (lf 15503532199)) (node (lf 8634058124478226382986) (lf 1048627) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2007267) (lf 3408249))) (node (node (node (lf 10268844167) (lf 117658214293590) (lf 10268844167) (lf 10268844167)) (node (lf 9002857885867424759956) (lf 1008900885000749100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846489043028) (lf 999877188910710798) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738221977645) (lf 9371954890327439704108) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 8191237164420267802660) (lf 15906676933) (lf 15906676933)) (lf 3326229)) (node (node (lf 122606218043535) (lf 136352529055816) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 9933086740) (lf 1614019) (lf 1614019)) (lf 139104396091565) (lf 3293521)) (node (node (lf 1515689) (lf 125354795728996) (lf 1515689) (lf 1515689)) (node (lf 1728595) (lf 129754385449040) (lf 1728595) (lf 1728595)) (lf 8389566565) (lf 107212585435160)))) (node (node (node (node (lf 1204357) (lf 125357412974692) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 954862086713409588) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 8191093036038052151308) (lf 117112149942421) (lf 117112149942421)) (lf 974935)) (node (node (lf 95117487743109) (lf 954870333990141982) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368215) (lf 1035930179346415674) (lf 1368215) (lf 1368215)) (node (lf 140202833862863) (lf 130851816718356) (lf 140202833862863) (lf 140202833862863)) (lf 70927023841345)) (node (node (lf 1261038683667218452) (lf 1116999922052169780) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100905971869) (lf 9150666030031676768320) (lf 139100905971869) (lf 139100905971869)) (node (lf 16711999717) (lf 130855037943876) (lf 16711999717) (lf 16711999717)) (lf 3375401)) (node (node (lf 11208532131) (lf 1117010364661170262) (lf 11208532131) (lf 11208532131)) (node (lf 12027664485213765386246) (lf 1071946878650048548) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13503584177088541573166) (lf 3318163))) (node (node (node (lf 4630618117) (lf 954870333587488792) (lf 4630618117) (lf 4630618117)) (node (lf 131404458745999) (lf 1080987065535823968) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868629) (lf 999876089399083020) (lf 16711868629) (lf 16711868629)) (lf 8523833435)) (node (node (lf 7600842263877932630150) (lf 1008913530189774888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622761) (lf 1144031963566293078) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 107762474844186) (lf 70925010329681) (lf 70925010329681)) (lf 70926084087873)) (node (node (lf 8043618172539944263818) (lf 1144021520219095098) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 9372026976508780085344) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 15972958318) (lf 7449976939) (lf 7449976939)) (lf 3473719)) (node (node (lf 125906229436549) (lf 1035953271707844708) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 2023504) (lf 1794253) (lf 1794253)) (lf 1974385) (lf 3285391))) (node (node (node (lf 2617368583) (lf 95667981148206) (lf 2617368583) (lf 2617368583)) (node (lf 33538661720085) (lf 1134993977985957918) (lf 33538661720085) (lf 33538661720085)) (node (lf 778331) (lf 103363622961166) (lf 778331) (lf 778331)) (lf 8658067517)) (node (node (lf 10182836929063844724740) (lf 1026927928967725100) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001394393243) (lf 1144006672785145896) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520133) (lf 107763145932836) (lf 59930162520133) (lf 59930162520133)) (lf 3195149)) (node (node (lf 6375596059) (lf 1116999922857476160) (lf 6375596059) (lf 6375596059)) (node (lf 11806492703664705601592) (lf 738668412200583182) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792478821) (lf 1071978765695696990) (lf 68726792478821) (lf 68726792478821)) (lf 3162439)) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 129756131000460) (lf 1112497972765573188) (lf 129756131000460) (lf 129756131000460)) (lf 2056419) (lf 3539321))) (node (node (node (lf 11342651525) (lf 123158389817440) (lf 11342651525) (lf 11342651525)) (node (lf 466983) (lf 1135001674567352364) (lf 466983) (lf 466983)) (node (lf 191323345518676) (lf 8781713106670514438158) (lf 191323345518676) (lf 191323345518676)) (lf 115457138711704186634747998)) (node (node (lf 7822230220957885309060) (lf 1035935128356700206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115557187765) (lf 8855446057362144362542) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369543845) (lf 90168544067620) (lf 15369543845) (lf 15369543845)) (lf 3490073)) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 135799618797588) (lf 1613893) (lf 1613893)) (lf 9298240007368016167084) (lf 3490133)) (node (node (lf 1342104577880981538) (lf 864783497096069160) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698586323) (lf 5460875833932270125068) (lf 14698586323) (lf 14698586323)) (lf 7852564533) (lf 107212988088350))))) (node (node (node (node (node (lf 286725) (lf 98965711314996) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 94567664255020) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 6051198665889813790732) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 92369178378372) (lf 131954482839664) (lf 92369178378372) (lf 92369178378372)) (node (lf 1515699) (lf 1116988375569465390) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 7231862348601457147924) (lf 69825364451415) (lf 69825364451415)) (lf 140204578824415)) (node (node (lf 10268893331) (lf 864790093830291508) (lf 10268893331) (lf 10268893331)) (node (lf 103916399665309) (lf 1144013269854912564) (lf 103916399665309) (lf 103916399665309)) (node (lf 13208400242012121219142) (lf 107764756545596) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293467)) (node (node (lf 6510092319) (lf 1035944475614822484) (lf 6510092319) (lf 6510092319)) (node (lf 11953940565910645915652) (lf 16577151002) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 3490135))) (node (node (node (lf 1335431) (lf 138548129915004) (lf 1335431) (lf 1335431)) (node (lf 129754989961380) (lf 1116998270368809024) (lf 129754989961380) (lf 129754989961380)) (node (lf 1098995421161226388) (lf 9395896332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2039929)) (node (node (lf 7527046280383705464964) (lf 1116999920575774750) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362543157) (lf 116558702215240) (lf 4362543157) (lf 4362543157)) (node (lf 140202699514015) (lf 891794095449096212) (lf 140202699514015) (lf 140202699514015)) (lf 70927023743041)) (node (node (lf 1253525) (lf 878307492936286266) (lf 1253525) (lf 1253525)) (node (lf 9298010295745849426076) (lf 1144037459110920264) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16712081637) (lf 130855172161606) (lf 16712081637) (lf 16712081637)) (lf 3309867)) (node (node (lf 29140078370853) (lf 1026943869671735392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 16577429564) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192058063) (lf 3391845))) (node (node (node (lf 1220741) (lf 1080971123154092056) (lf 1220741) (lf 1220741)) (node (lf 1071961176664227982) (lf 1144052853481914492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950549) (lf 8781713105571002810380) (lf 16711950549) (lf 16711950549)) (lf 16980599003)) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 1117018062383415396) (lf 16711688377) (lf 16711688377)) (node (lf 1056865) (lf 130852219371546) (lf 1056865) (lf 1056865)) (lf 3227907)) (node (node (lf 103914386186381) (lf 963875882702389312) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 738667308125552652) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 891820486949388356) (lf 8255299691) (lf 8255299691)) (lf 3440955)) (node (node (lf 8412526040113556504708) (lf 1135032463510175844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 15839158380) (lf 1925327) (lf 1925327)) (lf 1657395039200723052) (lf 3359091))) (node (node (node (lf 1237127) (lf 107214867234874) (lf 1237127) (lf 1237127)) (node (lf 103916265447573) (lf 1026913084487008296) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 129751902421006) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 86321931657363) (lf 1135014320024813612) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 13134604257418382426148) (lf 130852890460196) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162383)) (node (node (lf 52228882915343) (lf 117660831105096) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953567416) (lf 98415820800014) (lf 12953567416) (lf 12953567416)) (lf 13429788193594314408036) (lf 3260747)) (node (node (lf 162731479343142) (lf 1144050657881211000) (lf 162731479343142) (lf 162731479343142)) (node (lf 14966972559) (lf 108857020432435) (lf 14966972559) (lf 14966972559)) (lf 1728691) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 13087408200) (lf 548871) (lf 548871)) (node (lf 4094009357) (lf 1080958478233501740) (lf 4094009357) (lf 4094009357)) (node (lf 7852433477) (lf 8781316788803793485836) (lf 7852433477) (lf 7852433477)) (lf 16443547861)) (node (node (lf 1171595) (lf 139648446849150) (lf 1171595) (lf 1171595)) (node (lf 2023609) (lf 864790094971142196) (lf 2023609) (lf 2023609)) (node (lf 12913153249393756520478) (lf 8781388850795878055956) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 1148555360443678910)) (node (node (lf 14429642899) (lf 1008905281906409524) (lf 14429642899) (lf 14429642899)) (node (lf 106115557138589) (lf 8855446063959214129210) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040911075) (lf 129754989428796) (lf 16040911075) (lf 16040911075)) (lf 3211553)) (node (node (lf 1297089473536049176) (lf 1117009268907638868) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1026932878448541828) (lf 999883785980239898) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856897071) (lf 3244381))) (node (node (node (lf 1597579) (lf 107212853936152) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 123154966773832) (lf 1433647) (lf 1433647)) (node (lf 12618104419007622332438) (lf 9396289548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2040053)) (node (node (lf 148437156880390) (lf 878297596123529256) (lf 148437156880390) (lf 148437156880390)) (node (lf 4362543145) (lf 139648446742600) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 8707863083279293595668) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590849)) (node (node (lf 1270064574955216914) (lf 1008913531397734458) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 4362592303) (lf 1144052852273938504) (lf 4362592303) (lf 4362592303)) (node (lf 136355549855972) (lf 15972810832) (lf 136355549855972) (lf 136355549855972)) (lf 3391797)) (node (node (lf 88253503491431971867082756) (lf 1080987063388209219) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 180324806475844) (lf 16577495108) (lf 180324806475844) (lf 180324806475844)) (lf 140203773452463) (lf 3457383))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 810731500642664472) (lf 417827) (lf 417827)) (node (lf 136354475983060) (lf 666610815545278478) (lf 136354475983060) (lf 136354475983060)) (lf 17114816699)) (node (node (lf 10403094675) (lf 878304193461829676) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1144052854287220860) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 999883785980477466) (lf 7181475939) (lf 7181475939)) (lf 3326211)) (node (node (lf 103364630364308) (lf 1026926277485690944) (lf 103364630364308) (lf 103364630364308)) (node (lf 17114325167) (lf 12013633548) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 1071964472044535876) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 6912548903) (lf 1117019160754192486) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 15973376110) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586) (lf 3539315))) (node (node (node (lf 11208351879) (lf 13087506504) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 837764099160358956) (lf 134702859460757) (lf 134702859460757)) (node (lf 1126021967331868826) (lf 8707745986390446866446) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 139105000063164)) (node (node (lf 117110136316053) (lf 864786795295408174) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504365) (lf 9371909854331165917228) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789605) (lf 8707709969688055742500) (lf 15369789605) (lf 15369789605)) (lf 3195157)) (node (node (lf 105014032031887) (lf 131950724382792) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 1112479277846396948) (lf 581699) (lf 581699)) (lf 13429788193594314358828) (lf 3211601)) (node (node (lf 12416524453) (lf 98966516662324) (lf 12416524453) (lf 12416524453)) (node (lf 184724396580936) (lf 1062958375723958342) (lf 184724396580936) (lf 184724396580936)) (lf 8121131109) (lf 3211649)))) (node (node (node (node (lf 9518817198302440767492) (lf 123154967126112) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59927477723173) (lf 837768496401563700) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308434414017740820) (lf 8707556834106585333772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 991351)) (node (node (lf 147337511018500) (lf 864777999202385950) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564839) (lf 963872585308356666) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 9932767252) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841401)) (node (node (lf 1253401) (lf 1080962875944468532) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 9150593972437638709312) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143297191) (lf 13153992772) (lf 131407143297191) (lf 131407143297191)) (lf 3178789)) (node (node (lf 303139) (lf 1008923977362178134) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 891811143516471332) (lf 56630687899719) (lf 56630687899719)) (lf 69826438291503) (lf 3162463))) (node (node (node (lf 7158066364012550996100) (lf 864774700667502616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 1008923973939626070) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967038103) (lf 8781532961585907662860) (lf 14967038103) (lf 14967038103)) (lf 8389615723)) (node (node (lf 96217938927759) (lf 107213658587176) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 1135023664799907924) (lf 8120639529) (lf 8120639529)) (node (lf 6510338129) (lf 8707601877799440515098) (lf 6510338129) (lf 6510338129)) (lf 70926621089889)) (node (node (lf 120407194837147) (lf 1116999922454822970) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 8855473106447699329120) (lf 4228341791) (lf 4228341791)) (node (lf 136355549855912) (lf 14899216478) (lf 136355549855912) (lf 136355549855912)) (lf 3359031)) (node (node (lf 99517413531813) (lf 1135030264486920288) (lf 99517413531813) (lf 99517413531813)) (node (lf 181426532859970) (lf 16577511494) (lf 181426532859970) (lf 181426532859970)) (lf 9372026984762365821102) (lf 3244397))) (node (node (node (lf 13221798021) (lf 94568469520428) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 837756402578964510) (lf 1466531) (lf 1466531)) (node (lf 136354475983000) (lf 693632413309550606) (lf 136354475983000) (lf 136354475983000)) (lf 8658067573)) (node (node (lf 7748434236364146507923) (lf 954870334929666092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8254873627) (lf 1008893184392626206) (lf 8254873627) (lf 8254873627)) (node (lf 15772442787) (lf 8707863086577828479002) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 1302559) (lf 1080969473014235200) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 891811141905858572) (lf 4362575929) (lf 4362575929)) (node (lf 16846282987) (lf 122054381387856) (lf 16846282987) (lf 16846282987)) (lf 3260741)) (node (node (lf 11745419427) (lf 1144040762276560998) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 1466496) (lf 15906480325) (lf 15906480325)) (lf 2007251) (lf 3449251))) (node (node (node (lf 11342651527) (lf 117660831678550) (lf 11342651527) (lf 11342651527)) (node (lf 9002839869819446395028) (lf 1026915283510263852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 191321466421332) (lf 78073916162062) (lf 191321466421332) (lf 191321466421332)) (lf 70927023726687)) (node (node (lf 7822230220957885309074) (lf 1008913530592428078) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311925) (lf 9150666019036560490540) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 8707745998485074772004) (lf 15906676901) (lf 15906676901)) (lf 3277079)) (node (node (lf 122608365592719) (lf 138551552344136) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 16577101844) (lf 1630403) (lf 1630403)) (lf 132507057627309) (lf 3342673)) (node (node (lf 3959808045) (lf 138548935262332) (lf 3959808045) (lf 3959808045)) (node (lf 5839167571) (lf 135805524607056) (lf 5839167571) (lf 5839167571)) (lf 8389566549) (lf 10470162571)))) (node (node (node (node (lf 1335429) (lf 131951060148336) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 1008905282241953844) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443416773) (lf 8781388846397831544844) (lf 16443416773) (lf 16443416773)) (lf 2040055)) (node (node (lf 95118293082253) (lf 1008913529518686238) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023591) (lf 1116994972639232058) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 9933160468) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808625)) (node (node (lf 10268893333) (lf 1135014320561684532) (lf 10268893333) (lf 10268893333)) (node (lf 139100905906333) (lf 9372026958916594040896) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023721) (lf 13154385988) (lf 15504023721) (lf 15504023721)) (lf 3457321)) (node (node (lf 15235063971) (lf 1117010368419266646) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 1071946879254511652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13503584177088541540398) (lf 3342687))) (node (node (node (lf 2483200005) (lf 1008913529116033048) (lf 2483200005) (lf 2483200005)) (node (lf 104465350049934) (lf 1135030261064368224) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430150809) (lf 1062926485121794060) (lf 14430150809) (lf 14430150809)) (lf 8523833403)) (node (node (lf 7600842271574581174410) (lf 1026927928699289640) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416622745) (lf 1026943870812586080) (lf 12416622745) (lf 12416622745)) (node (lf 6510338129) (lf 108861986488346) (lf 6510338129) (lf 6510338129)) (lf 116061638510497148659695712)) (node (node (lf 8043618171440365453450) (lf 105562444988480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 9298276029010826690656) (lf 12953575611) (lf 12953575611)) (node (lf 7315742819) (lf 8707746011679214305340) (lf 7315742819) (lf 7315742819)) (lf 3506487)) (node (node (lf 6641602578041397330052) (lf 1080989264223535204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 14898937907) (lf 1925325) (lf 1925325)) (lf 70926084202605) (lf 3309935))) (node (node (node (lf 4764852231) (lf 107214061928494) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 1144001177240715294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 745555) (lf 107761669537806) (lf 745555) (lf 745555)) (lf 8389566573)) (node (node (lf 10182981044251920580612) (lf 1080958477897957420) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855787295844221082) (lf 8265096200508301541416) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 55531981545509) (lf 108862657576996) (lf 55531981545509) (lf 55531981545509)) (lf 3244301)) (node (node (lf 2080563215) (lf 1135014321366990912) (lf 2080563215) (lf 2080563215)) (node (lf 106115624304824) (lf 9529876494) (lf 106115624304824) (lf 106115624304824)) (lf 59930565189677) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 1144046256076603504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 107764152664132) (lf 14966972615) (lf 14966972615)) (lf 2056403) (lf 3187075))) (node (node (node (lf 11342651537) (lf 125354795688036) (lf 11342651537) (lf 11342651537)) (node (lf 516147) (lf 1144008873822109740) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1071934785230585870) (lf 1826911) (lf 1826911)) (lf 115457138711704186634747966)) (node (node (lf 2080579607) (lf 1080971124630487086) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187757) (lf 9298239972726016966702) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081079493) (lf 8707863092075386617892) (lf 134706081079493) (lf 134706081079493)) (lf 3162395)) (node (node (lf 999903581552459918) (lf 1008922877850550356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042054213) (lf 999880487445356564) (lf 55531042054213) (lf 55531042054213)) (lf 8855504637150434525356) (lf 3359063)) (node (node (lf 1342130966160048162) (lf 92368640999464) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (lf 7852433461) (lf 92368641548328))))) (node (node (node (node (node (lf 548869) (lf 102264246198330) (lf 548869) (lf 548869)) (node (lf 4094009381) (lf 1008900884195442732) (lf 4094009381) (lf 4094009381)) (node (lf 5704933445) (lf 81373255860236) (lf 5704933445) (lf 5704933445)) (lf 16980549861)) (node (node (lf 92369178460294) (lf 136349911965816) (lf 92369178460294) (lf 92369178460294)) (node (lf 1564857) (lf 1135002774078980142) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 738671708118220820) (lf 69825364451359) (lf 69825364451359)) (lf 140204578824383)) (node (node (lf 10671562903) (lf 878307492533633076) (lf 10671562903) (lf 10671562903)) (node (lf 103916399599773) (lf 8265096207105371308084) (lf 103916399599773) (lf 103916399599773)) (node (lf 13208400242012121219110) (lf 108864268189756) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326235)) (node (node (lf 6510092313) (lf 1080980468130512980) (lf 6510092313) (lf 6510092313)) (node (lf 125908377247941) (lf 1112496870435356698) (lf 125908377247941) (lf 125908377247941)) (lf 69826572574827) (lf 3539287))) (node (node (node (lf 1597575) (lf 138551552508028) (lf 1597575) (lf 1597575)) (node (lf 129753983254668) (lf 1135012668878323776) (lf 129753983254668) (lf 129753983254668)) (node (lf 1761367) (lf 122055186694156) (lf 1761367) (lf 1761367)) (lf 1693423836756623476)) (node (node (lf 7527046286980775231620) (lf 1135014319085289502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825639465) (lf 123155772080200) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 999880487445594132) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023611969)) (node (node (lf 12416393365) (lf 107214866546746) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808193998979228) (lf 1144039658134208584) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16175112361) (lf 13288603718) (lf 16175112361) (lf 16175112361)) (lf 3326251)) (node (node (lf 55528357437477) (lf 1026943873429831776) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575395639430) (lf 13153894451) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192058031) (lf 3457381))) (node (node (node (lf 1351813) (lf 1116999920173121560) (lf 1351813) (lf 1351813)) (node (lf 1071961176664227982) (lf 837755302798901272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101239449) (lf 1062926486464200716) (lf 15101239449) (lf 15101239449)) (lf 16980598971)) (node (node (lf 1812111379) (lf 1144021519011135528) (lf 1812111379) (lf 1812111379)) (node (lf 12416524441) (lf 1135032460892930148) (lf 12416524441) (lf 12416524441)) (node (lf 8657838161) (lf 10335813658) (lf 8657838161) (lf 8657838161)) (lf 3252619)) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 738667312688955404) (lf 12819325087) (lf 12819325087)) (node (lf 909419) (lf 8707863109667572662340) (lf 909419) (lf 909419)) (lf 3350935)) (node (node (lf 8412526040113757855876) (lf 1144039659006836836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 15838666860) (lf 1695883) (lf 1695883)) (lf 16175194349) (lf 3391859))) (node (node (node (lf 1368199) (lf 105563586388032) (lf 1368199) (lf 1368199)) (node (lf 101716973625493) (lf 1134999475544096808) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 130851414065166) (lf 16846151899) (lf 16846151899)) (lf 139105000128748)) (node (node (lf 86321931657349) (lf 1144008872681259052) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026805) (lf 9371810775139363586092) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604253569890156580) (lf 11006902308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211535)) (node (node (lf 86441664369572064459407374) (lf 123158389325896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953551032) (lf 135799216144398) (lf 12953551032) (lf 12953551032)) (lf 13429734148749317144620) (lf 3293515)) (node (node (lf 11342766245) (lf 1144052856904466556) (lf 11342766245) (lf 11342766245)) (node (lf 16040714383) (lf 108863664291910) (lf 16040714383) (lf 16040714383)) (lf 9224480056518695862450) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 116557897359444) (lf 286739) (lf 286739)) (node (lf 7315365933) (lf 1116987275252531244) (lf 7315365933) (lf 7315365933)) (node (lf 5704818709) (lf 84671790792716) (lf 5704818709) (lf 5704818709)) (lf 16443547829)) (node (node (lf 1269899) (lf 139651064234110) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 864793393506025530) (lf 1564851) (lf 1564851)) (node (lf 12913288357932669026334) (lf 103364025614356) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 1148555360443547838)) (node (node (lf 14429708439) (lf 1008913530995081268) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472885) (lf 9298239979323086733370) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040911047) (lf 130854501072956) (lf 16040911047) (lf 16040911047)) (lf 3244321)) (node (node (lf 158336117375006) (lf 1135023667417153620) (lf 158336117375006) (lf 158336117375006)) (node (lf 1026937276495052932) (lf 11006271524) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826572574767) (lf 3277149))) (node (node (node (lf 1335443) (lf 878294296514854936) (lf 1335443) (lf 1335443)) (node (lf 3154436111) (lf 131951059927112) (lf 3154436111) (lf 3154436111)) (node (lf 12618104422856248573974) (lf 7305793435686459179020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2039993)) (node (node (lf 148437157003279) (lf 878300894658461736) (lf 148437157003279) (lf 148437157003279)) (node (lf 4362543129) (lf 1008922875233304660) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 8781713109969049321492) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889525345)) (node (node (lf 1270064576834289691) (lf 1026927929907249210) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4362592287) (lf 8855446078252865290324) (lf 4362592287) (lf 4362592287)) (node (lf 1117024664420122792) (lf 1048656) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3424565)) (node (node (lf 88255274378863047984037892) (lf 1080987068958376032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 745539) (lf 13288128563) (lf 745539) (lf 745539)) (lf 9372026984762366017742) (lf 3506535))) (node (node (node (lf 13221601413) (lf 107212988186654) (lf 13221601413) (lf 13221601413)) (node (lf 417811) (lf 9297969744653746339864) (lf 417811) (lf 417811)) (node (lf 123159665344664) (lf 8191020979543525720078) (lf 123159665344664) (lf 123159665344664)) (lf 9372081034554964132026)) (node (node (lf 14161191059) (lf 864785695783780396) (lf 14161191059) (lf 14161191059)) (node (lf 4228358203) (lf 7895981169550786134046) (lf 4228358203) (lf 4228358203)) (node (lf 106993846205060452603936802) (lf 1062934181703188506) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3416479)) (node (node (lf 103364630364300) (lf 1026927930309902400) (lf 103364630364300) (lf 103364630364300)) (node (lf 17114325151) (lf 9396215820) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 999907975236288582) (lf 15906726115) (lf 15906726115)) (lf 3178821)) (node (node (lf 6912598055) (lf 1117019164512288870) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 15972884590) (lf 1794187) (lf 1794187)) (lf 2023669) (lf 3252619))) (node (node (node (lf 13355835527) (lf 116558702665812) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 864785696924631084) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389353557) (lf 8781532962685419290638) (lf 8389353557) (lf 8389353557)) (lf 1139548161054703804)) (node (node (lf 117110136348821) (lf 878307492130979886) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570860085) (lf 8855446056262632734764) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681093) (lf 7305793448880598712356) (lf 130307497681093) (lf 130307497681093)) (lf 3227925)) (node (node (lf 122606218076303) (lf 131954482479176) (lf 122606218076303) (lf 122606218076303)) (node (lf 680003) (lf 9932529684) (lf 680003) (lf 680003)) (lf 139104396091621) (lf 3244369)) (node (node (lf 12416524453) (lf 116558702706772) (lf 12416524453) (lf 12416524453)) (node (lf 184725470322760) (lf 122052099571763) (lf 184725470322760) (lf 184725470322760)) (lf 8121131093) (lf 3309953)))) (node (node (node (node (lf 1106053) (lf 123154966773827) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 864790094165835828) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916741) (lf 90169349013516) (lf 14295916741) (lf 14295916741)) (lf 1040503)) (node (node (lf 17985536013) (lf 878307491057238046) (lf 17985536013) (lf 17985536013)) (node (lf 1564823) (lf 1008908581582143546) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 122055723565076) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841393)) (node (node (lf 1677910037) (lf 1080971125033140276) (lf 1677910037) (lf 1677910037)) (node (lf 103915996946589) (lf 9298167925027583557696) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870067985174806694) (lf 122058944790596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941)) (node (node (lf 319523) (lf 1026938375871692886) (lf 319523) (lf 319523)) (node (lf 56629748359175) (lf 98417297195044) (lf 56629748359175) (lf 56629748359175)) (lf 13503584177088541573222) (lf 3211615))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 1026943870007279712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 891789697402585100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615675)) (node (node (lf 6420178585566483398790) (lf 954870334661230632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639513) (lf 1008923974744932438) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 8781388854094412939290) (lf 8657838175) (lf 8657838175)) (lf 70926621089857)) (node (node (lf 6862900449933387776138) (lf 1135014320964337722) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 9150666047623862812768) (lf 8523341883) (lf 8523341883)) (node (lf 136355549839528) (lf 130857722298476) (lf 136355549839528) (lf 136355549839528)) (lf 3408183)) (node (node (lf 125905692598437) (lf 1144037459983581280) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695949) (lf 655411) (lf 1695949) (lf 1695949)) (lf 9372026984762097385646) (lf 3260781))) (node (node (node (lf 1105927) (lf 107213927710764) (lf 1105927) (lf 1105927)) (node (lf 1466515) (lf 963857192145567774) (lf 1466515) (lf 1466515)) (node (lf 136354475966616) (lf 8191048001141289992206) (lf 136354475966616) (lf 136354475966616)) (lf 8658067565)) (node (node (lf 1220629) (lf 1008900883859898412) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1144001175227007006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 8781713113267584204826) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424519)) (node (node (lf 2080595991) (lf 1080971125838446656) (lf 2080595991) (lf 2080595991)) (node (lf 8657575997) (lf 98415686582284) (lf 8657575997) (lf 8657575997)) (node (lf 1941613) (lf 1071986461069115472) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 15503515811) (lf 1117024658312331376) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 1048695) (lf 13758931085) (lf 13758931085)) (lf 2007219) (lf 3473785))) (node (node (node (lf 10268844165) (lf 123155772432480) (lf 10268844165) (lf 10268844165)) (node (lf 9002857884217955877012) (lf 1035922482765021228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 191323345518682) (lf 8707863079980758712334) (lf 191323345518682) (lf 191323345518682)) (lf 70927023726655)) (node (node (lf 7822230218758660702340) (lf 1026927929101942830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311917) (lf 9372026947921477763116) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 8781532974780047196196) (lf 16443547845) (lf 16443547845)) (lf 3375385)) (node (node (lf 855771350710796430) (lf 139647305891912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 891794094777851924) (lf 1728707) (lf 1728707)) (lf 139104127590573) (lf 3342675)) (node (node (lf 7181131821) (lf 810734804009386014) (lf 7181131821) (lf 7181131821)) (node (lf 102157552558725185994768402) (lf 16576938064) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389566517) (lf 13087506576)))) (node (node (node (node (lf 1597573) (lf 131954482741360) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 1135006071808557108) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295802005) (lf 103363488743436) (lf 14295802005) (lf 14295802005)) (lf 2089207)) (node (node (lf 112711552868493) (lf 1026927928028200990) (lf 112711552868493) (lf 112711552868493)) (node (lf 2023575) (lf 1135009371148746810) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 7305793440084505690132) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808609)) (node (node (lf 10268893333) (lf 1144013270727770164) (lf 10268893333) (lf 10268893333)) (node (lf 7084401006900703232156) (lf 9372062987713613070400) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16712081639) (lf 13288210502) (lf 16712081639) (lf 16712081639)) (lf 3522857)) (node (node (lf 15235080355) (lf 1135024766928781398) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504384708614) (lf 12616958003) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 140203907735787) (lf 3514795))) (node (node (node (lf 4630683653) (lf 1026927927625547800) (lf 4630683653) (lf 4630683653)) (node (lf 130854635823270) (lf 1144037460319125600) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711950551) (lf 1071933684510752780) (lf 16711950551) (lf 16711950551)) (lf 8255266875)) (node (node (lf 7600842271574514024582) (lf 1035935127954047016) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622837) (lf 1080987066341130336) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 10335420442) (lf 8657838175) (lf 8657838175)) (lf 116061638510497148122693696)) (node (node (lf 8043618172539877081226) (lf 107215269199936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 9372063005305799114848) (lf 12953575599) (lf 12953575599)) (node (lf 8255283307) (lf 882808889648119868) (lf 8255283307) (lf 8255283307)) (lf 3522871)) (node (node (lf 8412526040113757855906) (lf 1080989267981631588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 14899634270) (lf 1679499) (lf 1679499)) (lf 62129856946257) (lf 3375473))) (node (node (node (lf 4764917767) (lf 98966516621364) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 774711505353801768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007707) (lf 108861181181966) (lf 1007707) (lf 1007707)) (lf 8389500989)) (node (node (lf 10182981059645284720658) (lf 1080971124496269356) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1126004373065261234) (lf 8265006130714777223212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162274341) (lf 11006509092) (lf 59930162274341) (lf 59930162274341)) (lf 3260685)) (node (node (lf 6375596055) (lf 1144019867797536832) (lf 6375596055) (lf 6375596055)) (node (lf 106115624304824) (lf 12013649934) (lf 106115624304824) (lf 106115624304824)) (lf 68726792478765) (lf 3408201)) (node (node (lf 1384489) (lf 1144046259834699888) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 107760126132292) (lf 16040714439) (lf 16040714439)) (lf 2056371) (lf 3219847))) (node (node (node (lf 756688309946728580) (lf 125357413072996) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 417831) (lf 837765198671986734) (lf 417831) (lf 417831)) (node (lf 69825498701911) (lf 84672327663636) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634616894)) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 864790089333997620) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497435301) (lf 999889285820432420) (lf 130307497435301) (lf 130307497435301)) (lf 3195163)) (node (node (lf 999903581552427150) (lf 1026937272601968724) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940565910847266882) (lf 10335182874) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9298240007368015970476) (lf 3408215)) (node (node (lf 1342130966965370924) (lf 783720902826508332) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430134419) (lf 78074720927756) (lf 14430134419) (lf 14430134419)) (lf 16980582645) (lf 94567664803884))))))
set_option maxRecDepth 524288 in
private def p25666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190429685ff088a10fc201829084e31a9435b81491b7e0f441e383bf005a008400c89e30a46112c222843f0a520e344bb83a50b5e274c42589911342271c30c84cb0bf20fd41ca80ff06fa10b46a1877d0b7a1b543d184e282930b840a489b7078e36fc1708149121a18742ff8523005a0f44015852909ae023413885b3069a21da0a4c2e10292370440e414982920c546df82c1011a022c1b280c30686378440a4669849217c433448d786820d9243bc1d104790b866df852b02920b84304845710ee0c5446b82c71be521de6df852b05c2182422b808f011638ec43b46698c2a0aac70142e1805a0f440158dbf0a4e148426b852b0cd20a3416082e11b5119a66df852b0cd20a6430f83651b5119a66df852b029219a46d4831511ad237614a836491af38444434669805a0f440158dbf0a4e148426b82e185c209c6320868d04e23742170c6411c2d09c632083cf078e38dc709868c848f0d342d581d1048d05266df82710a5605243058df51bc509c66df814904a20aec3058271037206d41e883bf0afa0d9a0a4c08f05c236fc1df802d003236ec0a485ff0a5614a41c581f10cd22454498898712da26f41be88d711ba0bb40d58ce88cd3235c334492b8d1e38dc473c34d0b65235e04581f1044519a600c83bf005a0e2c04782e107a200ac2be81c50cd2235c32086a311ce271c4bb8939123e2644176856106fa34f2486c90d1356275c35c8954921b26c470686b51291235e1df83d10afa24ac48689ab134a235c0d582ed0ac233b2706c6b70d7226aa0a4cdbf1b76378c706814910ef21dc43386b9110d0526047808b005200640a4812501ed38361608e4c9bc70d8c6d4ce0d1b5136ee047808b029e391a4dbcdbb1292392c4db4dbb9bc636ec4ee4e478c12391c6fa8e489c9b0d0c1af42918c3e14ac291852909ae179c14782910d1a08f42d94e4b8d4a26aa724cdbf110e14ac44688770d46220a723c6090cd619047084e458b6614742be4e438346089a720c6150bde35cc3158e239c461df271fc2c31be5385618783629c1b383470a4e1d8692387212fc249011e022c12f4e3d8396382a396c2490c2a023c045862b0fa61b3c12fc72d04be0b940a74e3b824a052a71cc24904bd38de30f86410d1538d64c886a1128138ce3f187d29c1f383c08d4e318bde18aa713c251061e0ae430582729bbf023c0458dde82a3023c0458e2702a2219a713c0d91c4d38be047808b0052006407980f70636053a716c08b011e052c350888c9c57023c0458e298296219a713c86706362412712c6890991388e3f487d09c170ad430a8e0a8e3b1f0c38e4e2183ea201a70fc08f011a12740bc4e1d811e386e129864d05c538662b983669c2f171c3334e1592be1ae44db4e13869e10c42544e1190ee1a7c4464e0f8df61f6213bc25104ed383634f86a11291382e0f2862b1c131c743e187d69c0f094415c827291db07d44764e05856a185412485f1034a380e315825d02fb37ac3e9417982f20a5c0be4e01811e022c6ffc14b110d37f60c586db1bf71f7c3864df98bb6199a6fbc60b0cd537d6320866a9be70d0c1b24df18f061eb63e187ac8df31f8c37c47c58daa1f142e64def8de21bda6f6c6f91bd71f8c396428785160a1c047808d02ed37a6326868e8e6b1b5439a82828f531fa43d44de79b1635ca6f2cdc11041378e35d86a312bd3786351888c9bbf0c540a74ddd879e0f1c047808d005a00ac0108019095236940bb4ddb8c1e09d26ecc08f011600a400c830d01ee052a6ebc44b104126c64ac86bb136137560de85008df71b4437d4d6f84a635ba6e9c2530c3e19342f34dd1851e179a6e7c25104e109d612882749b9b19043334dcb8cae34626e4c1250109371e104820b185135be3268d6e9b8b338c1088c169b870e541be8d129b83023404580c29b7f023404580210032030c0414dbd834e07826ddc6a712a936e610885410ad136de22580848de31fa43be42438c821a32120c241052a090a338c19b03b919b63dd86f086cf19c42e8866c85c3094c32382e085bb094c16e436386ce0a1c1b14db596322cec35b8b3e9b670d0c3474db18116012c0514daf88660e8a6d6c08b043e0f6402680a48f6b1ed43a9c7cf0ea510be30d842e9ad3013c6b443a586ea0e926d5c08b009e0f5c0524da993c626c435389589ae3095c0858d709b4f0b1c12b81051ae13696083810509520f3c01a4da3811a02ea6d0c08d017202ec0418081021e0d2c1638d709b3f1f7439046c7812a1b7436387530705367604b84771b371b7c6ccc7bb0f1d365e1b584df07051c961b584df00820e0a365c6cb0e4936562a683d28e331e6c38c4d9388ca179a391c7df0e4536460568d779aee1c8a6c7c46907a51c5e01c8717012936361618364885710ac6c5c5cd0efe36263f187c68eb71f743ad4d878a82159a6c2c7210fba1b626c1c05d015936060f880829aff0d3c32080e69afb1b64372c7dd0dc935ee3ee86fc9af31bfc6bbc7df0dcd35d63dc879b0dc11c5e0d786dd0f9e1c5a6b9c3f50855039e30f849d0d1d039607280e7006935c631081d3054135be1a482e29adb0f9c05f4d6b8612054a6b4c3d7071916b630f85ad1acf076428b4d65899613926b1c09d02a53586152824903560bcc12e4b338c32186c5994d5f854a0b9c1ad4d5d8996141a313c6150c4d) (q (ReplayFast.packedGroup 6 0xd0c25345ef811e02340bc85ef066113a6046808b01861fd200cc2d5011a022c061881510121acc00c42d58116023427486810fce17bc16a83cf078e1fe41b28343096220141b1808b011a030c3fa84391bb1201616a83cf0fce17bc1e387f906ca0d0c3fec44109611fe61608dbe8fcf0b54198475186860b141b242d784960b5a16ac08d09d2022c16a86818186202216ac08f011a0b52274c08b011a061434d84e91c3e030c41444e989d20cc233dc7e90fcd13a60c286ad02aa022c04680c31bae13a2198c08b011a0cc22f7c08f011a17bc660815918c517be047808d02b60584629449988c6059409643d1852e0d92117c0c70259061604585ef003302346348bd717a60f44047808b078e06143fc80190cf6200c118822f046634ec3fa8e1f02f220a42da847d09321a0440987e70fd61fa43ea87490e72052c3a887f101fe0a0c15b82b3104214ac3fe4751811e023408380e902ee20141a38341100e357c40446d58fbe1d4233dc1850ff2023c04686d4830b023c0c2433181861fe200cc08d011e370400c880905ab0d041b2828b02ed00666e0808d18d21fd4047817908fa2f5c66383cf078e006441484a70662043c0bb83470696201c40182d505a208cc0fa867b1a221ffc3f383170fd220143a48d5e903b1b64049477f825a1d066bd86d88e5f024c1c0872d8dc61d1c3ac46d5869608f414d81768d9f118409645ef811a030a0c2ccc7011a0564634402d891e0fc43ca87dd0ed500ae02e80971afa02aa00cc08f005a00ac00c8021078e02340c2817909460d3c0bb8da5102a061c3f841858ff2061440a44e98ff206043f842e180320084148c125010109c63ea872e84bf036471c42478fd21d020a8c1011c8105266df81510a5637940a482b10556091c6ef8363061e217a123cdc1101105266df81491bbe0b041b28363067e0cf418982e08293052412f84410c46091c047808b1c5e052c4338e2d0c82125c3478e251c6d097e6e087f51b7e05240a882470a56114c6e0808f011a022c6ef814f02960c74184811f04be1b546bf81771c6a0d2c14886a104e223b449142918bde022c047814b01ae053c18d829109d2247a12fc08b011e052c06b814f0636204c39686a10522203c40287d30bde1b3c12f472d8202022c047814b01ae053c18d8615128224142f7825f0d9e1dfc3e98d7309120a4236ac08b011e052c06b814f0636225444c88930d4217bc14884e99c66097a170c85910c607d442942918c2a0a44320862b0bd217b42f786670ade25fa148c6151c622642123c1490992052421c86091b7e0544046808b052215cc17082471c3a030c3ff8e2110050b866df8151029210e41e3852b079e12c4143808d0116030c41088290d42235c4044291878e0f441e7808d0cce190425885210b9216e41a5887684e3233c35088e082a305240a8827112aa0a44222844713ae210c35089dd1afe06044504291811e022c148814b052205440a4827112aa035c4c3808f0116053c717831b089624544eb82a50bfa1cb2148c151110509c66ef888282a305246df83d1078e0efc046815104e2111430482910c3e19041a1866b0cce21dc12183131c8909c66df8151058237cc0a88dbf04e214a4148cddf0522221a138cdbf02a205246ef827105231a74446427187a20f1c04682e10b5e0a44120881d087e0f1c1e885af1bbe21f4435888d04e221ca170cddf0a46221a148c44b0a5909c61e3802d0042109c1d483bf00320e446ef80290a5a112c0798e2705220e542c58270852323e448989831082163c06c837d194509c66a1837d10dd054613881491b7e0f441e383bf005a008400c8151112a35fc4af869d12b2148c222843f0a5224f41d1838b12a216bc4a08945129a0e542c5837d1a85054613881491b7e0f441e783c7077e0234016802b0052008400c815502a225642918445087e14a449e83a3071625444a08945052225341ca895f09620df42448d4082a309c40a48dbf0d3a257c30f864102a210e44a283c7004200b41d1893d088e1824333866b07a20efc01480191c56106417089190afa0c6407842e18a3a15dc27a84e912a2233c2f3839510950546320861f07a20f3c1df802d005225040a8894508060404170847d1c820aac482860b0cd6199c18c857d04a20fce27485e685c325040a8894507ea00b401483cf080617bc30a808f01161b54170851d0c16253449e890506fa0aac31587d30d9e1de420a80d71c5105462f786410c3e18542208497127a20d43478e370daa0adc14b850f0a3a18ac21b894d0fa60fcc1be86cf0ef2105406b81508da304041fa842c82fb05f471c4271829236fc35b86d104e124661e883bf011e022c0a78667121b0c742be46d18c82187c1e783c7011e022c016802900421b4430385290a3a25c44e683a50daa125c333899b0aee13d4274839511c2212c2f38403083237fa425c08b172a08245aa481d9c5e380236ac6410c3e0f441e3892a8da30f441e783c7011a00b4015802900420a4429189710da236bc2878e368da3270432086d50baa17a4304860b131624641be86d10efb187c24b868f052e10da368c98b011e022c4cd83f50efa1ccc368877b082a035c6ff477d811e022c6b088e1110e0c740a746d58c820f441df866b0cce15f418e888685c3190430f868f1c6e0a3c28685e68523) (ReplayFast.packedGroup 6 0x107c1c54db38c1219aa6d7c1f100fd36a603480809b4b1c0c37480aa9b431b9c05540b1816235dc0fe4d8f804602026c4c19503f90e8628783a09ae70f8c6c74d6d8b7616d26b4c06900691b362a081950d9a1a026b3c5410e7535861db80a29a8335040fe4d5f8f1211d26aec4fb0ef1350639386809a7f0f5c02780a2901306744044d3d8d120a82676c7950f5533a611981fc8f9f116c3e74ca388b61a025ebc461025d106e20d85e6966710140794ae58ad210a61d9847687ef103c1c240c9881210a406483f693c71ef42cc49a59af611844d2812c8fd7116c39d46d78dae1faa4eec45b0e6d275e202847493a735ec2308131134b004439b48f988c223e2446c0cd0271221e2a08736901f143c2d9480989da143426b480587c201bc05f47ef83e202123f4c64d06920b7a3f1c16509321f8600480aa8fbf08a44f547dd80de1d323eac3e100de02e23e7c36d0e6d1f36056800b03f91f2e0318da08d8f00ec36347c986d626923e3c04510111f0e1f1888c8da3186c36847bb8c3220123d3c3dd1b5d1e9630c8d5c8a131864284450b8c32142a282c6190a09141e30c850687030dac1c0438586d60e121bfc36b06fd0e0e1b583828f43186c6b946298c2a18a2315c6150c5510b630d842c8cff185c33f46838c2e1a0a33ec6170cf90e7e1b6839e87330db41cc439d86da0e7212ec24904b90986124826087370db41cd479f8656357a3b0c253110d1d361ef880e8e3f1d3438f47478faa1d8236bc7d50dad1b263ea86c88d9b1d1c36647278e8e1c9a383c7470e0d1bce3a386f28dd71d1c375473b8fbe1cea361c7df0d851e163cf87848ef71e7c3bd479b8f861e9a3cac7e30f8d1dde3f187e08ecf1f8c3d247438fc61d0a030c7e900c1133e3cd84ce8ecb1e6c3f741038f76040a362c7cf0d891d763e7875c8e6f1f7439b46c18fba1b023b1c7dd0f2917363e685cc8ec31f242e6473d8f961732267c7a1099d0fde3bb83f6876b1d941da473b8ec60ed239cc76707691cde3b083b485071cf414146f58e760a0a36bc73905051b4e39b828282071bd408140618da60182364c6d700c1005636480148d871b0c00a46cd8d9a0052362c6c500291b0636080148fe30dcc3f847f981161fe2121c61f048512be1b984ae939b187c6d9413b811e04ea09bc08f026d04f6047813c827f023c09f43a986ea0ea21d0c375074102de04680b6938f02346b640bf811a02fa345c61f0d150b8e12982e28d27187c349468d8c3e1a3209cc08f0271100e1bb8402814f022c05340a1811602821c5c37307151a4630f869081ab095c06a427384a209ca4e0c6211acd145e3108516937b17ec6b043a786ea0e9a1d1c3750745135e1bc84d687130dcc1c4439186e60e421c7c373071d0e361b9838c834309540d040bd811a02f205cc08d0171029604580a48147022c05144378c4610da05dc3e7017526de30a8b3293630dcc6b447998f761e623dec79b0f7913de27584f70bcd200e2a082111005166e33a859a8db71f7c36d49ab80a207024d2c03b042e137c36346db8db626824cdc0651335268610880949337019c15049918a76166a3dac7b50acd262e1d5803b07de02263b689510125021e04380170111261e32f847693070a0c2e68d890e6d071e0f782a0837f071c00e81be817702340368239017525fe1ae82b9058603c24bbc169054125c60078130904320842b5496d829e27aa4afc1f305411cfe141874d0e7d1bfe3ef86fe92b310842f3478b9bf61e2a4aac04703e2071a4a8c7df0db5253632b8d3e90c7023c43149499296258434f895a8f1f1e3c3dd875491db192c347472191da1c824a2c063008a01fa4a0c09d101524f6262847692730a2411f49318cbe15a2495c1ed024601fa3e3c7c70b99217e42f8aa29247012c0a080cd01f1247e01281c0923311d448ac8770ed91ece3d987df0ed91bb63ef86ec92271b7c3888190920b0384377c7cf0ddd23e606381308dfb1bf4476c7dd0e9d1e063ea878091c3074411f42df84a60b7a467c0630182368a450c0630086030404147138e8e1c4a44cc5550aa6179a439c08d10e51de61b9804907191be637c8778912b136412c81c4912700c41e9488d8d1212b2443c64705bd220e1bc85e690fb12dc23b46e38e8e1b8a388c7bb0e2121de3ef878a90e7018c05f486f8116018c06080b890cf0dcc1eb804f09f60e32431c0cd08d204e242fcae5013a289a42cc6230c3e12c2429c22d03fd212e10880968eff201c063877e8e071eec381484380920212420c069074920d620f80f29053197c10c85691aea025a412c56910431ffc3c843bf87720efc409c25704aa00d23dcc79b0f7215a2407c50f07491cbe01d872e901307cc0918084900f00dc0494805839a3572401c037013235d42b347ff8f361ee23fcc3d7014d12be02a838e895712bc1e184aa8b5316a42cf83d28feb187c1a48de88d1f187c34747f180920e3a3f3c25101d20af41394769832a1c5a340c769076917be36a876c89d300ec04a83cf87da0f1e37187470ee90cc61628e4c85ab0c541b141498fbe1eca00cc185003237040a4882480330b54047808b011a030c40a801909d20f1c3f8818306620a1c1a0835d02ee0c4417f829b0ffe201c11e81f510050f1e2f7801905aa023404580c3102a0f1c21e8471101d0f1e1e783c71bba))) (q (ReplayFast.packedGroup 6 0x16727c5c4b507e13bb61dd8eec9de728e42f78ef2866b092c19a873e8a13132c2844f8986260d9a7c3c5bf07e1224e047846b05b6224a7c2c427089d3e0e29d854509c93e0627a83d9043e3782712c05d0dca1d6c71280ac8e07150410782d1076a1ce438186cb0262003c78f4f6f80863dba7bfc4b908b6261a770cd7b1b3e04bc0fd81551dc13df603180c11ef7233c7bccec51e693b0622d87630dca12e472a816100ae3b020fec1fd0f493dde27a857a9eeb11dc6e887929ee7366c04b4f7182021e827b7c3d707153db63ed862a8723013c1c84e0983c2382431543cf879e024a7b5c4cb13053da603783e107450e861ef83a09ecf18ac3b387d29127224c09e4f658086028a7b1c0171cd93d8610980989ebf18243334f5d893a0d3c3484a058b8634421f4ca0707d228127adca6d14d60b9c5374f5581da3d52082c109020a00d27acc03b01291f8e6bd86e50fc538ae01d8e2a9eaf043401a4f558c2209d27a9c219042e33627a8cd0d0426338a7a7c03f07013d362f886289e97188430f85ae9c63014407846c786d61b1a6bcce311af212627a4c99b01093d1e29d87369e8b156439b449182aa109c2484f4382aa12a27a0c7e102593cfe4038d9b9b3611d279ecf2307563836706876c9e77118423b4f3980ba0e7279bc34b047d3c864a886e51e42024a79ac0810106074474b4f338cea123a798c05d07353cbe02487ca845f11841174f2d8f1e11e2795c7070f253ca61c0878f08e93c9e1ec8db09e4b0f1c1f84f2387563b6a132c12304ca03c2790c00101553c7e2a082009e3b00ec0494d61808635844674f1b87ce233a78cc08508860e8a6f6c2611bda046a78bc5250381160e2f686268af715ec1de85829e2b125c4e64f1388d204ea321c6430c8a0f4a788c33b0cf93c3e1d583ec9e1b17c4315463d8c7a0b5a785c30d06c13c2603783e11b453c1e319867c84870d342d582429e0b168c3484f0386361f9a780c6410d1d21f622d887c9dff00e477ec21701293bee00080929df312d41f54ef780763bd60448eda9de713042e083ea9de335f47574ced8ed63b6a0fec197039e07f23ddcced0f753bbe38e8730868f0d1c4464eed879a15f2211c65108ed106e211841a9dd711a4774c14111193b9e1e38eda9dcb118423a4ee3876a3664239452f8c3a14ba700c209032a3802770c22d01793b7e37587749dbb1cdc3b546cd818e118436646c3818e1b0a76dc4c307d91da61048768835f06540d7475d8eba1dba76cc3e509513b5e230873a9b2f0584057472180821c846cb4ed580460212769c46902fd3b462a685b49d9f1bac340486382de218a4f1c9e30e713ade2a086810e0e1c9c75b4ecd82e602e275bceb7025913be233846509dd36ee02583d71b753b2e23383d29d93010426f83849d8f01740554ec590de0d2c4674ec387ca05d44374ec1891a109c1d14ebf8a8207f275ec1f103851f2e1f08069074a1f2c1d14ebb80d21e9a75cc0690e993ade00781fc9d6b103c51c878f1bad3ace32b84c508f53ac63728eae8c530aac3144eaf8466360a14dc29b047d3ab603787a786ea1e9a755c0c71cf13aa632683490d190d1e1a3813c9b2308cc6c88ce89c1b1b5451cc03f1c1928d65168a35072a28e2753c3e502de21ba752c1610972398a379c5531bb913f6063846101ba1bcc34044ef89de13f42f34ea390ee375a750cdd71caa3a7e37587929d3b031c7374da1818a0b3409e46c386da01740ac86c31b41134e0eb84d303413a6e22c87369d330a8409189449d07117c16b4ddf80920dcc1ea8779071613bc6ef8e831bb9257e0f5895e9d2f04a409082a09d2b118473c84b91d2735ec6af4e91857a09ca747c6f30f253a361be894e9d1700bc06281c304b2036a744c23904760a82743c1731d0b05d41504dd78972375a741c46b07a53a06066813c9cff12e473ec45b091913ae1c5838d09d637720d9c1b3006939ee27d84ae9cf3056c231812c9cef08ec4394e758a8e07f24bbc16d12ed39ce302862f1b9d39c602983d51b7539be23081591b4a04b2736c025038539ae39a871b03c939a644c8d729ccf16d428c85b89aef35dc0574e6582aa02aa731ce550316398638886e89cbf1b9472a4dc9808a372272ec0471cb7030c0404e5982b202aa72bc0c701b939560b080aa9ca7011409280f29ca310c42014e4f80ba0564726c0ab1afa024a725c233015d39262a68d73811e35ca715ce2b0125391e01d89a0896f12dc2394e458a1e14c271dc3d9043e01340534e358e5a0fda719c66d0dbd38461ea8e109b5f011c6d74e3182ca02ba717c0f10c2203ca716c33f06bd38ae39683829c531b9c4a880948aa315442a785e69c4f03c407986111b9d38961ce822d0a0616ca674c547032a33a2710c37307aa0f4a70fc5470e7520d60298834935700bc0e040fb935609ca07ac0fb003603d270ec5470e6d385e1f3886e9c27103c06e4da9809236a23e6c6e10db21b2c37287cc89ff0f5427f87789c2313cc3bc4e0d881e0e02701c951012d38063608dfa9bff13cc4d84dfb8db20262349c3490c9a1a4a1f9c4f107e537d61a6868c89cb13943cd873c9bd31eb437a4d859b0a07f26f2c7030769378e26c857c9bc315342e3857c9bbf15442a78ddd882e10742f34dd988c204c26ebc45b08e91d663ac8dd18dc6024a6dfc0491b77) (q (ReplayFast.packedGroup 6 0x3aaa412cf7f0cbe20921dac3e100de0e9428183a3084e1f7469683b50e8716f469743b586d615046968d29076a02fc11689e2876b34a40aa83b48da71d0c3694e75819a05040794e5d819a050c7184e53881e375a1dac45b076a1e6425c848c9c3b11a48104bd389f2179a5c6c7731f551f563ea8f371e1126ae1f08b8f0fba26ac6158c290b7e14ec26f8ebb0416159c5c68c2693570f845c7806f074a144c28187dd06d630ac6148c170b7e14ec75d804703e2309c04284bd02520fc43b9876b0f7a09fc2cc89ab181d278e22d89e2977b3e2c5dbc7eb0ed926ae11689aa971f018c06080431ef52e363d98f8a971305140504b7f82823f725bbc047044d26ae4bb8872901f13141ab818e8e8302340318047102506ce0dd81b28e53006c4d54551827e095c0698550829f054c810814e80d701ac766470994721bf4117417380d605cc21a811f8196047c08946c98c420ea2140c1951ce909fe231873684fb116c70e427988c2116c666412f88c6056c097423784ae094c09e410b8216041c718406196ee01845ae416787560fba030c70900c2081401d809512a21db40b38bb7173e3c8c01d836b049a093c36c86c10dc21b2c030820516ee0a0413f827d04961b243949009046e07ea0b3c061040a00ec04a89510eda1b84365824b049a2edc13c8f23040207ec52285bb175e14e41168bcb07c2203a030cb7700c22d72028c0cd0286014413480f880c301840b384d9173e397427a8b8e82cf1c2403084d900761d0478e80cd02861b743a98385080a394a030cbb702ce2ddc0308b9f0cb62f4a482cfff07011d064828b6e8e131d045bf416782ce1c245db486387760f342c047098b760dac3a082791e3a40144a880570eda3c8c7c58b890f4e2e3213cc90516de050c78e886312a22ef43b68f8a82cf2ddc2bd8651176e01864828741050209e413f827d06d63c7426186df12a240143888d990eda11dc791845b0d92018438486f702ce046c0c550299e4a024a813c01f006606f2812c3e5017d408e13181bea043033409f501f876e0f142c0501d878200d280dc60f1b9d4066311810f05410c9e1908133064d14be310852ea02f17047c5411d823a251280ac269037d404e2e090119e3a403e1e38faa9bdb0aa46f64e01807238022dbc5f10b6d35de1198d769e3301a478c40c986da03227cbc4611f2d0ebe00983aea01b17b4315500b808a0992785c2b91e15133e1b884ce87ef00fc1fb4ffd87b23ff27c8c0451f213f1e1558fc69f27011c7c94d6181823582786c2ab1e1918f619b863c9ca3119472847b58f6a0e0a7e2c3e502ea0d3405f4e07861a381a7aac30f1f890e461eb83909e070af47aa48098c163c0a2a9c55310112916125824d1487151c1004a29948628a43568a4481f703ec0df50098a8e40222f7c5ef070518a611986289cbb00ec1098e5d01294026125824d041a0802800c2b906c93976370871920012df60f8808696ef39745bb8ebb20122f2c4828b7d200f151c22d836b0d021b8c78e45938b1e123a016c45b096a16242c9802c96ef401c4828b76a013401c4828e5d1d722dda72ece5d06d6015c8024e5d808a024405481251cb537660928e5c8e833c743a0824f04963762803c36b00ba4016127824d00764012473c8e70b5d401636086d91e39241601d824f0492201c20789049f2b01447ca4e35807638d440350038b8613041f85001849a092401c81b0920b241436e472f86d61cba3fcc04f0ff138367068eda9fff17bc1f54ffd844202927fdc4b91ff3116c79f4ff78dca392a7face9701093fce1de855509d5380e7d58e030ed93de60318043014635841db8f789fe308946d54fef87561c92219c43307413fb622d847691070ddc4414feb843e16027f4c14110c53f9e43b814908ea0ecc2b346c5832a1b1272fce5f0ed50e2627983889fcb01241c54fe3897a0fb27ccc1610972116c7cc4fe1827604fc06681529cc7012c0534e2382c2398a314c1611aed16de07f86291c4610ba2d8c5b7078a16c27efc3d9014d3f7606681369fb710d42544fd98bf60bb47e84fcf8be63f3a7ebc4811ee13f5630880ed1d213f4e0e7858d0f493f460d5825c9f9f158c31b82f10cc13f361088d0c9f97072c0f04fc98bee38e27e3c5f104b93f1615c8fc38c16373a7e0c63705ad3efe1a686908d9b00f436649719b3e35ec0ff81fb076625c277ec7770fa535de6bb8ce88e5b00ec77e872d1d913ef6230812d0e82025a7ddc2bb0c1e06e413a4fb9857e09ca703c61101de381a7dbc7b30ad13cd61a58f34852301141484f999f3212323cec6eb0f390b1e16382a09f6b0c441b14fb384d238c27d8c06f00693ebe13181ef03793eb60a08db09f4b01347d24fab89860fc27d4c04d04360292770c46105a23e5c0078ee09f4f0f2c2dc4fa58436029a7d1c5ab0b913e861f0806f0faa0e8c0aa84270919167603787730b3a1ef41d985969f3f01a40414eb19d621daa4e9c2d10a8e274a7cec91508ed3b7676e83ea9f3701640ae80aa923f049404347e78c0a1f9a00bc017123d3e663ce86eb01551c1601c83b1841202521d7c3af00220ec47cb82d10e0a1b2c1004f9785a204c27cac26903793e4e0f3819b03793e46065811d01ed3e3e1f280b89f1b3c94403459d87c21dcc3b587bd0ec6123c2458155084e02fc1d4822d0a06) (ReplayFast.packedGroup 6 0x143421b85d50a0113a65dd8bb909d2337c26f856b0ace34bc35886af031d1fbe19e83010ec11c9604687c90a2e27040cd87248f930de40ce80348f6b094407b4725a03a21ca363cb971732257a131c26305410fbe02f86c700760fbc39287b51c8e25443b684bd1f163e1c2e18d3a8f6b3aec69985bf1e3a25443b687ef07e11c9675d8d371a62024c4a8876d0e4a3e2a384c58709150fbe36383ef0756017c6918d250b7e404236dd00f01251b1e3ee83ef07561c243da805f07de0eac01d8709042202544a8876d0d8e3e2c69046c780be0fbc1d58bb1176a1c2401d84e919ba137c10b80950dc21ffc6c3463b884e114a274c0631b0240d426d441385720a821f7c05f082613a4108803b012a25443b68daf07dd13a636d82110b8616ec3e486c709d2136467384bd0c751b6e01d83ef0db61db231dc06303e2136c2978129024234d45ea863a882700ec04989510eda104c1f64b33824a2cca728c95f010d36060238d808fab01bc1f083a51e1207643ea4e3180163afa709cd651e5608ba6f3c53b0b3136be2e185bf1a753596230840f08e933e60ca8d4097db18bc1504bd18a863e0a5e0c61d08a92ede19f823e96a314ec4ee4b4f835a09f438a4b4b8f0a3dc256ac40d080e10aa4d5c00b1e3d25c61a18690819f1064067492b8f4e34921f5c4b5176e0faa3f7c4c71a691ed62e18d2683fb1e846f881fc8f0f10c42f347258b8234e2384c7dd1a451c0e168812e8827131c69c40cf819e3942205c3350f0d0efe12d81ac84ff013413f43b58a7615a214fc1411d01099e3d687d680ff35943d287a90f45017e02f8bbb00be187c31183b500fe03040218bc904ce2f442df853b053e2e4c392804109be1d4c3da876f040a3be41f580a5178212cc1db83bb094d0a7e5e8853b053a0a6411f80430182233c1db83e5014a3ea45e08205104a2e92133cbc9008603041b58f1b1c2e08b40aa829f077e099c5c9429f97922e9414f85c317b10a7e10785411e3608b470b83e7053e05bc4128bc0853f083c30f8299053e188c5c2817b05a21c0c4b884590ed6129c25983ea877f086c0508147028a2dd43848b8480ff2d4402fc3b506d6017c6128d2b00fe34b429d848519be1c943a783bf13ba34a21dfc7250eae1b2c1f2840b119d01fe78d822d00fe099c66f407f9c2e0304031807f077e041c6d743bf9a520efc75a8c9480ff0f9c76280c10176010c5dc806308263a5c03f472181821bf6031829084cf1c8424341238246099a31dce89138e39dc7424597862e070a26dc0470fdd059e1f38b8e80bf0ed402f84db02cd0a6e14b829a890b07c445043bf81820f9c78d8e1701760efc24244db80860304031808d0522228404081f10242136c4af8f7d1ef23b0c1db83e7014a08147ee85970b7e34cc6728c9b198a1c9437e8eaa8b2f0dac2cb87250082137c3a987b50ede14ec77c8d328b2f33846728cb11df214ec80244db86f6175c2f188131722140426f896884ff086c13f44859d8a05ec4374167876a017c0b38d310182018c1488eb519310efe02180c100c624ac0a083bf1b61059e1f28166882703041f28ec300d6071a13fc1470141059e02180c100c602345c7880d1025017e614827f076a308c02f8c170e4a1d4c3b78166881708b4243416782ce170c616405f83e2011c5a68063076a0214041805f0b7e30ac81a84851fc6309a02fc1f100c63724603803f04fe308c5a78b4b076a0dac0b3876d0ee61dac36a87bd0eb63d3c1c184130816136426d848500be30aa242c76b03e2011c0318083010a2d341b583e7135640d46079021184d0e660a1813c80bf1c0429d8503073a0e642cb805f1e8e18ec2428de693231e143d047018b9214c2133c2671c61144e339899084ff018c046837504fe030402188130f95121e2a0820b1b1109fe614827f076a305c3928eb91d761c0213fc3e106ea1d045c78bed18523ae461583b506d614ec2df8ef90ed609fc60784bd06ea1d0402383e100c607c41d183a5010a140c2898129088216744bb8ad5090e3d1a5f6cebb184d2e561a2823e9257011c03180b5125625da0f6c04703da3cda1dac3b51776188c3108063074e0eac5da4b558a821f3a380c7530ede30ac61385bf1f150ed61da8bb90756178c2eb837b011a018c3808b5517da030402188a1102607c45ca850109be206a380c063011a0dd44098043169919c64bb85110ce10ed61da80632076030402188a11ef22e3c04081f1076e0f941f380a5022a030403182911fba40246a98cf91952333c02080c71d561c043778e12a0130dac6948d2d192a402465f503b876a30920bac23b02ea271a81ac3e5206a21cc81cc23b206f08e474b503583e2018c0ba80b51cee3a5a819c7cf0f123dfa818c5410f9e357e22d84b9081e357a338c977016a19c2815c3e7205540be2308fab1e8e1daa0e3c1e9038d40b67d589a50ed53dee068813e876b0eac1da8f7b07ca2e3c611502b83e226aa810c54104fd3dee1da8f7b0182010c5c783b7014a0f9c7bc88a103e2018c1d5836b05223f746918d251a42324c65e90098a76278a802c27f0ed53f760a282249ef70eac1da8c229357018c023808503e2018c4d582391cef144433849ab82523a5c4bb8e76876b01bc4d587a707693cde13381bc876b0ed46954ecd8ffe15aa246c15b08c612324f1c4631bca)))) (q (q (ReplayFast.packedGroup 6 0xfc42e1827e8bcb094c12b85e48f3f018c7b845e58dd61c1c3f08ec717020554234813e8baf177c2eb828f050a0d945ea8ebb06ba2ec420f8ba907560bd45a68147174219ac1ab865b162109fe7088bc484e3094413f8a190bca2ea41d58bb11d7609c22f2cbd50bbe175c1288e11178a199c32b8a1e84ff09fc5ea828f050a0d9403c84b30032177c2eb825504a2095c3cf80430bca00d457f806917620eac5d48e11178a199c32b8b028f3f09fc5ea801901862d340318f7110262ea40228b71100e1b744a887530eda28e43a4c01900c63dc45d483ab17623aec3ee8bbf202e2f322f2c27f17aa00642ef85d704aa094412b8043018200d45af806900e62ec42f28a4d07562ea47088bc50cce195c52745e584fe006412a8257008600d40348bb100ae060405586e50ed63c3c5d48e1120062f121aec045024a1ed213fc25106ea0dcc4848bb107562ea2138c25104a6285403c84b3051e0a145df827108b609fc5b885e512462d344f6814306ba2e8450b82e905d636722f2c251083e28645d483ab1762178e034829084ff2efc00c85d70bca035c13f8405084a3dc402b80631d422d7a13fc27100320a3c149825304a2095c50d840f17523dc40248063071605fc1dd813e84e32efc147829304a22e040bd815b13ed01e6147828506ca09fc5a680790bc62e8458084c313e209c451e831d0e92281c2ef85d70cce082427a8b908e93130c03c827f13e2178c5d08b0104e228f418e8a0704a2287412a8a3703562e4402381c484e3094450e82a504a6288419589f10bbe0a3c138879f0cae1ac434d8bc5147628fc2e3868c84e317dc31b874b0e9209c41238e3905ae035c095814a96032c245114add9d762ec213fc27f1601178e03c825304a2130c5108a1d05ce288a13fc0790bc6175c2618add028e3c9c13f8d3f178a2e442808ba909be28da56ec4c300f2175c2f28b7115ba2ea4212840f14652b7600c825504ae0dcc69f804f006a051402b8b81018e018c7378b5e80f32c0456e8078960f08847ef4add84a2095c0218add028e3a0256ec0c116be010c261801916e22b7402b806917623cf45d483d7071610147508bbf160e40f674e8b80960f11a40a2823695bb2dc42eb85e51ee2204c5d48425081e25f203cc4c30032175c12a85e504a2095c0618b4d00c63dc45d482f517620dd43a080351722011403c8b71084a103c71a8b0703522b72580cb011613131c5ea4b0197420a3c142835d0bbe175c129825117aa0d5c5808b0905de19ac58b4659841a19626bac2171dfe35d43e6503b8992115a81cc70b03150e6606682db07310ed610c83b49cfb062c73e87630e1540d625c8d548acf082c2b3502b89f64086029841f071d40762028f6ea01f12b421c84b0a01305bc05f4db98cae36e276cc46902de3b62802c4c31f193fb627d8536988f3ef46234b8d8ffe2e321c4c3d507113ef626385c107e13df61038f7c86130c242bd4f95881e19b451c4f8382de38727bec2d114853de623085d4927b195c49e4de59bca08ba36bc65f08f50d561aa86d69ee30dcc02488129ec30f0c09f4f4f80723d8260cc20b0422306274cc8cb0352236a521c195148529be01c803719091ece3d987cc80d70f9403543c78c46114208ec11d1d310bd61e38f2285bb0bd416e8f5a85eb29ac09e8a6f0ec20bd453d4f259e4a025279bced302793cce18b80f69e570b340fd47e182b21f843674f0988be1cda43ec65b10f937c6372875b1be11d0e2a387429df3196c23d4e8b82b21b3a274c12509d137c67048df09d0b09a47ca802f1d0304940784e7788c605947994e5d82c23b1a6f8cf391e623b1c6c181cf0f4a2d2e6f88fd68f5f073c3d28b4b0f5d391e0348dc88f6b095c3da488d82862232718c6210c3a14d23a1c03b0e850f1e1e38f1c9c13360c2c68f3883fb017479c8f311d5e3e6c72a81fc88270944209406d80da39da6fdc46d07a50b7e23582df026d196613e8dfa876b19641da4daf856a38226c3c65707692e5e0aa8f128cdb1d5433680e296a3009400e8080932301a41d3493d8a7616f42b245b18c3e16c2439c9910f5d0ed62de83b48f9b14ec2df85668e8708cc392c7cd012918be71880ac8bab195c49e44e984d23972267c199099d09be316826f0842184a1f7c4b91fd9017e1f78d2b00be08441f784e91a56017c01d836b012a1b643ee8ead1a5a2d4469444e987de34ac02f821100c6017c01d809507de34ac2748d2d0dc21ffc29d85d50c5e3254380c12509b517561f78d2b00be13a4696803b012a1b843ff853b0baa18be66f84df0e0117561f78d2b00be13a4696803b012a1b7437786e10ffe14ec02384db03e204542ea862f09b21c063a185668c5f1c0474587248bab0fbc02f84db022a00ec04a86df0e221b646bd81550316175465f816f1a5212fc69745d582aa08ba274c3ef1a56017c10883ef17762ee4695805f0076025437086cb00c613a4116848719be40e426d44e987ce017c439815507de34ac5dd8bb909d232540928dc90f8e136c0ef81eb19be25dc26f8cbf0e2e003c7de44e987de34ac2a083ef00be34ac1f3887302aa00ec04a86df0e221b743a986d91af61b843ff8bbb17720dec2748d291d5632fc815816902da337c26f8ec90ace10142dd85d50a2216cc2d885550d1d17564af82a11d2e18bc29b853508a6) (q (ReplayFast.packedGroup 6 0x39b456e446f830a3274092806308fa0bd468e841f0fe213246e4852908ad061681f8d1d20822d542028185185a13cc81f8d1d00920e2c69783bd100e130c36f89510dc636643b6846f1a6a132422d8f8b07de205c2ac868088df130c0c28c2d100e25443b68f871a761b643ad86e5207e34745ea8bd91d76349c802846f0b7631a46c1805d1e892d560c28c2d207e34745ea8bd916aa34d4697880709861b644a886e50eb61db47c38ebb200a012469d8d271fce16ec6348d8300ba3fcc7a2c22d0e912d560c28ffb185906167a2903f1a3a2f540c28bd91c223ae47b78d391a4e10148218d351bae2d543c45043809e13ae7f983d707c613aa7a2cd2f098634ec69784f3207e34746d5820507ae38443bc8d3909b21ece3d98f8689e734bc2798f451a7640fc68e80c1185a201c4a8876d09863e1c820ce111a713d1669784f3018230b4237c8070db240fc68e8049098640147f384050fe20e2c26c83d51a721f7427d8d2719ce0db410b8aff08de3d127f3c8070dc21b2c03183e7207e34743cf8f3f1a6a1184663816f16063ec4116823917aa2f645a68e9709b634e42438ce689e740fc68e837317aa2f6463480c307ae3dbc2028417083a13cc7f38d2700ba3a8469a8e691d3a331a7f3cebb07be34d46eb8ec10f1113ce69783d70ef23dbc2028d3b09e63aec69a8eab0f12375a279cd3b1a5e349c1b684d9098613ec2798ce71a723e1c2df876d1fce40bc1028215198e41043fc4d7589be35d281fcd2f207e34d41b58e531d6a1e241d58d271d72410a755c6e508b603047558c68a08709f469d503fa07e28e43a9876f1db634ba820c1451a2140fe697902b87563f326f8cdf10db11b3602e86cca04b021c04180671d2d405e6c186e712a23fe64038eff193a3b2e8158ce689d70dcc76584ea8e930f8c02485b50b661a1434485030a2214341cf8e971bba109c3a4838e9f9b3aec6934fb18476271a1fdc3fd07f604f2731c3d90442398a6dec1cb1b793e5615d8fc29e9b094415d82a09b8f0d040bf4dc5836a39ca576c5f102fa3d32575cdc71b892b3e5678aeb15a212245794acf95da2b3c23f8ad295db12042418aec9ee316fc6874f6d80d201246d48083087a14744c84e5f9cbe3f8a7adce551ea73b7c7c54f5187ae387e0608f6495c708347e647cb8d422b8a12ac2550f9501b60f4806c84df13e413745fd86da387a064c45b01910d1e066834684c317f41304a6f807629ba797c07b1e5d133e2a484ce823f019408f4bf380f22fca790c0c71af13bee02484fb03e20e3c0df8fd510853b4e7608f990db23bea755c1611bf23a0601680ae9cdb109c7cc4e398f861a243fe4e239d76342a704c0cd028237f62348155027137e63728737001a39526f3c5bf1bcd37d60c7869b091d36e62e18db89bbf01a46c04dd180be36c60608dac96bf1db45af876a9b3b056452c481d8a8e20726c7c8e7047928be7048a2e9ad301240404ced8036363a5eeccbb1a2e059462e45978b2e07025e6c03f1f292f162d58df4977f181c6fc85009763006c011808297233d4c7a8401d804a0074041478f8f1e3b22122c34b04892b8e34a869f162d1d6634e86a515c5139601d8759070911ae6eb8ea10f2600046e8439988d60e62266c4cd09c92e066fe880696e3031c74a439189b20e420a7c14f1e252d7e37f86e50fc12d360478dde963f01a41d2851d0105207601d836b08c21cdc40e4b11828e36c22adc4cd0ab618d42724b09828a3e92581c06320492c060ac8ec695ff025c37086df0ffe3664214c4290ad52b7620f84530fe214a40434a8f81fa0cd47b64a8d84ba3bbc0f142618552036413047bb8c32132c3dd42139a0a084c66d4a4f9eb6293c54582e91519293e17982ed151d29365268a4f162a1a9459f4a4f8d461aec58f4a4d8d6e1ad434e8b188213041c08480b8944f1a545134a3f8a9e135a51ecda3069602e250fc0471cda021224dc49b092a0f4a086c3ff021a035250dc07917b928661a18a17867a193a50ac06f07c20e92096c6ff0259095e0238a1484ab023412a825706ea3ec250ac25504a213d475e43b18db20ec23cfc4b51ff101ee046879e80eb01ec03a8034940f018c4e349f78b5a14d24f6c3d509e615e24aac21d09ea25522f2c08b0bc91ed63b68f210ed5179602185e48e771b9c372876b10ee130c2308fab0e76156423b42938ed63e1a11bc28f0526094c12b81371da608da3a4c51b08a5175e05586e519d90f3e202838884ff13242274271806e0f3a03cc27f177e175c5b88079169a201c36c89511af61db47558fe3170209c43a48bd484e31b945df828f0526094c12b8b5f02fe058409f8ec707863b045d8407980f2006402185e51762175c5b8827f177e018c7b88ba907563ad203cc019008617945d885d716e209fc5df827100f212cc147829304a6095c5af817f02c2017476386e710ee1bfc7558e231702036409f845908e9179612a825706ea35a22ebc0190bae0dd412a8257008a35a22ebcbb10bae0eac5d4841f06b9175e13f8bbf1fc60d743b684051d4509fe56e827f0032175c2f280631ee22ea417a8e0d00be2d345b883d9018236c22f2cb5f1db617943ba45d780320eac5d48f711c222f540318bc516be170c2f287751f5509fe03c84b30032175c5b88ebb17aa2ec479e8ba91ee2018c5af85e50eea) (ReplayFast.packedGroup 6 0x178a055c02d0eda1dac4a886ff0e461b9478e87e1183e32e402581411f5a028479383bb040a3434774829f02aa0b344d580aa805b10740168d06883b28e460f8d090182316c20e8d0507563c8c79e805d0e5e1dac6478e5f19721b946858141019a37f4763402d9472307c0608c5b1a1201a43a68d0f147a3aec685802d0b27058422d84c30dce1db43cb80af0b263eaa016ca39183e030462d816108b634242618043083a34141b58ba3173e21dc3f584751ca611dc2a2853b0a8600b4202840d080e323c3a380af1cea1f943748cb90cc21e6473b4a3d80d228e460f8d090986030462d841d1a0a045451e842707460f74685816115c604946474ae39ca61e4c56ec713031528f608a8a39183e34240608c5b09863aec68581611cf928e66848a3d1472341c20e8d0506d63c7426186d912a21d8c3b68ebb1ed2342c7d5842708b6122c39b85870fba343a51cc41d1a0a0bd46844a2392be3d2220eca390ed61b943b686ff10ee288c62d8373174a2e8456e8c1f07ae3dbc2028417083a1f8465c8dd71a163aec7348d071d5e343a56eca23147b02440614a399446030c00c8a2318b62e945d08d091f563dbc2028e111a1a3dc475c8d0700ba410c7508d0a944734245118fab1c2228146864a238182307c3b689510126025c01c8cd909fe2b8a3d3c6e50e6e02ac22c8f428f1f35f472a473b807638a472a42c782b239bc05580110e75042602180c1014902ee1f38063017602040418a3d02120b1a3b8c1b51f291d56324868a825f3184021812f09861d546d68c650f1e1e346cc87530ee21e9c51c8c4b03e2247a3d3c3ab0f4e317a3c7cdad18ca11d436b846118b6314c10d8b888eab31842618c5915ba316c3aa8c650f1e1b5a3aacc59008204bc63084c307b21d546258fad18a6118479483ab0bc6317a3aacc59025e0f646308043014a06541028add18b60104261836b04b61d5451c83ab18be3e7c75d8eb903be318c5a78c668eab1d546cc8a2308f52b760978add18ca010c7fe4add98b23b243aa8ad19b3228767598184825f3184261812e8bab0dac13e437f881e3cfa097c0c316c22d740218c61143a1db43b5877506fe21dc37f87630e26318c22d8e53189604946eb8477080a10342038e7518a6056c6fa812e86ff1dac3ad876d0daa130c75d8c5f0756383462581250baa10141c0837f0002010426c839d18b2140c0f88533143e11140778aa68bab3aec62f83ab1c1a312c09288770186010c2618e7518a6118423b8ad118ca17540c24ad186b6316c511c65b030928762618a1d18ba3c3c62f8eb918ce28867de8184943b384463289f99f56262e2e181848f4f262c03487a71f16318a4c5c5bf1d72319a3e6c61103891c0e04683e71b29178618a836689a313440d0442990ee052421444d58ba2176c280446f806606842f085db09aa37ea1adc1471cc50616697813388de0d6c0998d35030a3274815870288df11bc697472f96be3b6a237c46f1a3a0d6c1eb81851b7e3272237c35b0e5e31a43e680c108dd1f361ad872f18d2061464e87cd1a4e3c8c02f81471a2203043b686ff0ed60d6c1ec8185193a04cc69a8fe9198e0f9402580a5040a3b823e6c1331a6a1cbc7568c688e5f0d6c0998d35030a327476d876d0ed61bfc37287e1198e11a477481551d8e3f321adc1331a6a30b41ad8d1d1a5e40ac77b43898e5e38ac4c589511be20e223a4cec71dbe3c3a1c4c76d1e1d0d6e1ad8d27185a0e24634805d026634d40c28c9d17aa2f6469780c31c2234e46df90211ff2405c48f83bd09b213ec37086d9045a149c67387ff0eb61d2410b87cd1a750e260c28c9d1a5e107c1c48dbf204234e41de84fb19ce085c26c8185193a04cc69a817307ca2f545ec80970dc2018c3ff8dc90f9a149c28e895f11ce34ea1adcc2d1a5e061464e8e711a723b2c26181331a6a3bfc4a8876d1f0e10cc69d42f78a9a0f8c710413395ba31a469784b506b6349c23e8185193a058426482f7198e2b4406189f913e2050c099804500d234441b18a210102288c17380e914392b460c28c9d1a5e12d456e8c6908fa132417b8cc70282012c06689f115a22ccc6eb4ad195ba31a40b08d2f096a116c1ad8d270f12366437287631bf23aac3b880af091e14e469d8f8b045a19cc1ef8d6c85ef058423e812b0fc605e4385878913f229640c783ef018602740a38ad105ee344256ecadd185a0d6c69f8d26825f1d8c22d815b134a04bc1f74d3f830a32740258b558182095256ecadd06b6349c23e84c916aa1b7c6cc8dd7142a10140c28c9d024a391c291845696ab3c740498d1d007213fc6734add9a5e12d41ad8d27030a327469c8f69084e2b743b6876b12a221dc3b18eff1efe375c2468ce71a2210140288cc695bb34bc25a835b1a4e3e1c3ee8d3a89e7109c76942939e8e0a4a1adc35b185a061464e87031a5e0eac22d84f31a763f8c3a5c5fd0ed913ce27986e7030a32741ad8c2d00962f545ec8e5d18d2385c0608f1b00c63cd2279c35b185a061464e84f30e0736ec68e44f389e631a4697805d0756397a279c35b185a03041ad8c2d030a327437f846f028e05046888703198d11be0c28c9d1e4e017c69f8d1c86b711bc697412f8c6a056c097848f0316063c19b82eb055e0d6c3a585490e8d11be048846f18d201740c28c9d0186397c1d58d1d024a))) (q (q (ReplayFast.packedGroup 6 0xfee0fa8a9e878b07d454e438580e60d8c185830d061e0af453d8a7906ca0d0c53e81e78d2a06120ddc33f06c906ce15a862a831b12742644189824a3eea039c12500ee0d8c185830d05f60c3c15e8ddb1f7606ec224844b08861ba40398dc11be6062471d87f9014e22841db83b907760ef40d984a70c9e112c15e8df30886376c307861d09b2045412c825109da179c1b280d3068211fc1e2818d192d062615e836300ee112c2218df3061a06246f98ddb06ca0d0427d84ab08fe345a0c4c07706c6112c221830d022a096426c83510312301c0c6c03f07ee103c336418989b200ec78e86dd0dbe1d4c3888385032206240aa84810956103c64b412f8c96364a03bc3630616063403b8611169d03b602381e6814301340504077825e0d8c185818d01da01f478182bd00ee27c4223843d080a045446b8483061a096425583fb08fe2a4c61343fb895611fc64b412f86c60c2c0c680ed00fa3c0c03b89f109061ca4223843d0c221014431830d05f60c3c3fc80a7114210941db83bb0ede0fec25883c5030a04bc2628d9d08fe33021e2c18517ba372c52d418d824a0f141b1830d061627ac1e28363061a063418789f50ac627ca0c6c3c50912218c1b1830b061a0bec1878351022a09643f88b5d0b4a30cc6058413007e103c55880e30b061bbc259870f0f1a06347298d6502aa310c7898c148b4b010c05043c586c60c3418583c5061e198422585a4882730cc605840f14e10f161e282bd00ee01f4431836306160c34313844b0886104c1a08343095611fc6984627878a1fc403e886306c6169418682fb061e14cc0bb8d1910aa2aa43cc45a580fa218c1b1830b061a0af4299853702ee1692209c61d0c0a2d8420943c5857a01dc3f8807d06c60c2c18682fb061e0944313861d0c0a112c221827506ca1ca40e08343033a0f1478c86610c6e158c4364637958e0af41b2833f0ac218dc28f8ab515562ae46e18ac88c6f2c3c0fa8afc8c4f0af43f8807d10c60d8c185830d05f60c3c299853702ee37cc2d2863710aa29cc2b18ac115962b34533869f034e189a42aca65158a2b1c54185eb1c7918de185830d061e19822d2cdf300ee0d9426485c906822c0c2d280c30ffa0eec0534489922601f41b18aa109120c2c18682fb061e0af431b467f80be030a31bc09714f229d453d8a6d10aa297c36c85ed0c6e0ad43158df30fa229f433d8695066e19fc13e8f069543218c1b18aa104d202445754aa986fa160a550c863022a09643f88211193200dc554840f1a312a4e01b8aa892270d8c1858b3309660d4408a87f1024a2af453789130125160e55a8a9315662a847e78efd0b052d864f882748913181430e886306c60c2c186830f057a112c221812504ea011c5ae807d13e2120c2098341095611fc33082111a610f161e183c509112d76302836306162d3e15e8125157a09d2599c3630dd30c3418786e895c7029c5754ac380be34620f3c1e713e1218e1b1830d0616218c55bc0431fbd218e1b1830f06160c34431901f057a0d941a0833f11ba2af478186e891bb030c03980be90c70d8c187830b11ba120c431901f156e0d043fe410d821a03541fe844c957b07c455dc0171b012ade15e83648ffb1ff42644aaf87720f2c2c048dd857a2372554c8071c66038a436cac7156211c455e486b90d621b401a4aa587823e9a550caaf0d562aca539c5ed0bf22aca52ec2b51f951dde15a8dbc8c4f189c5548ab3158a2b2c53c837d0ac63462313c627056a1f5c3e9871d0eee078c0e58a8314fe2a1c7e78a6894b307c43944a5787b215e251ec07d0a6528e61db83bb095906862e981a0940b0d040bd49f1833607024f7c61d0c4214ca4ebcd0d140a34224d5c1f515411f9627a85368f332a945558471154d1dbe1a081368913100c32785e68907187c1a1841282ef0cfc31081d9082504de0bb8f37026d086610c865f15fd11fe23f8481156e122456144818906120455d447f94b2295c23f8a5c8dd327d44f8847113dd1b1668d85bf1a29163615a8e4080ff163403f466194e629ec2388a70848b074405a8244895f030479744998116410a20ec461093212d474942559c220892062c1590fc640e2016c02d1a1102ae2d5823e805b031468280ab18b6130c0168255183e3c7417a86d91a0e1d8c75d8d0b08b63e8212ac0ab18b60314682802d00861bf412a8c8f1e7a341a062c0ab18b6130c01680c5183e018c708841d1b0234343b68cd912a23bfa20ec02d174a2e840248e11017634347c38d0e818b02ac62d84c3005a2e945d083d7009e36ac1028e110ef202ec68684d90f66343a055c0ab1a0a0314029802d083a021c67681f303e2107c810901b01ed107609280c5815634142618019005a2e945d08c8f0cc2341c1b6805d0092384468682c719721e6408a8121083a342c36284af018a1b743b788071f56307c8218f70895f219c27d84af02a6111c4f846c592be4092062cc8f19b200f401686e9018a1b123ccc6611a0e01740558d051c2234341638cb9009200b45d28ba10102021c676806512be07c43748d0b140a3d6a374c46902e204e47f881528cc3323c0558d05005a36a408a8e23083b02ac68284c308b605845c0818b183e1c347b7887713ad02ae0558c8f1e7a103c68380691d761d346858d0f1d46164a055c41d1a0e02ac791441d805a) (ReplayFast.packedGroup 6 0xd8252ac78f13b62764356895694a313144da4941928226cc4da86a9135d292e4458885136f1aa444449419282276c35a89e092831abc35589d8910325e44ba869712dd21b632088658f56277c35089d88f571eac35286b713c920ce41986a50d62279a419c9df0d36276a3d5c9610d3a256a3c7c77112ba1aa44ad47718d6e1ac44f0473f8ab21f3a387c61108491be64a8820d012d1a3e16081ba845f359472b8183045d19be00f80271cb5074e0e985168c93250443442778c2209da2dbce8d12850ba62db82e905d623922dbc8d105e22572173c2e711a20bb448342e785d20b9c46542f98b6e233417c89368b6f0bb417788e48b530ee400f80a50622028a1e8cb5f1f550e261d583891e390a2e14583d08b273fdc3b545758b86170469b42f785ee0f541c644ef81ee13bc73944a18f1e201a238c2c11be5105610d87f88817191c33743c5842232a2180c9010d5a23fa0f6c1ed005e048a17ec3f50e1e1be420a407f80fe0d8c1888aac80ff0f1452882c515d20bf4238852b0a52148c5958b27165206ec57c8fd300fe1eac5968deb061e0c045828b0b05523f6203fc5f30ac2073c03f81ab081511c61e28a5115b60acc16283dd05fa2ba40dd8af908e22cb4228840b88162c12228c5f7034a114412e4471862a2ab2228ceef1f95102e0fa82fb16150bf617e836087bb0b941b143c5878a2c143b78aac878b0f142258b25058a11241b08b21155a11c418a8b2c878b0f7456d82a708962c9419f8341067a2be456b8b0b0396112422183c516422c8c7eb861b08150f762958b2b08962c9416284490a52148c2218b21164e2ca45918365067e0d0457c8ad716963f4a1e2c0fd020229442218b2286670c643b842fd867e0cf457c8ae903ea2c2a0bfc61b05061e142174137884a047c4af8dc8813f0aa47e4409b86860d8c30f848106ca0a2416081370116088404d809f0b9205fc17e849510d905fe1b181370442026c04f817e85fb16a4143c0271fe905fe2e4808b06860d941608d8d02fe0f142d48027010905fe1a18365058a363422a413786860d941448137018605fc4b8823f160505fe2d58a06826f0d8c18882fd06860d94145828707ba05fc09b8dc7006212842d4809f018505fe1ee85a306860d9414382c505820a8c145817f1b1a0d8c18882fd0b26187c05984510d1e128425189b70b6e15d42d585a3049616a44408875105a2174530886101fe0ccc39f45b786860d8c17e83111b1a0d9414582c107ba02cc228868f09420a1c16285b7111216a22dbc0b306860d9430f8575813e15d45bb82c1051212047fa44a58bf606a454644518c961a14432817a87bb0d0c1b282c51b1a0d8c188859312e21a347ae84a509461744018801f08a105fe32483dd06860d9414382c1051636341b1831306220bf417285930b6e192c419817f02f602cc432c13d00360212419c3dd06c60c4417e868510ca12922dbc68f0d1a128424e84a30b6e292c41985a9013e15d472186688b6f16dc545479d8fa63c322dbc5a308fa2a7c54d8a97152a1aac2db8395152119261a18365058a0d8c18882fd15391296324864b06860d941438971094a1e721eec36306220bf41ee87511539291e30c8a5487bb0d0c6c683dd0d1a168c1b1831105fa0b942c9836505460b045234a55839e104a1eec36305fa0d0c2c983dd05560adc52543dd8c92192c2ed836306220bf417283430b260d946e0828905820f74523ca8b148e2a6c52a8a63039a17c412486150c5619a43e881a908262a6453f85711f4529860e681cf14c11146078818908a10f762d18f050a2e0dd41ee879d87a615d42e4459385720c2c1af458987aa0e2a2c3c45b0986164c3f585890b0e02bc3ce848e865b0cb40e582ad1cd51e1e2a685c70b5d113e22b844f0c5a1e1a502c4c51df1041e0838a0494db0f5c0608b10835f01040d74a67855237a2532c20f0059296e3118bc093eb2cdc59c86ad162504ce2e0813293e72cfc5a086ad163113be79980f285ef13bc17b49f1828e3e922b3c5410acd26ae3328221155d24c6332821d155d1f361558aec89f3109427c87cc8ccb198c332888292270ecc2b244b788b6195c25b48ed839e16543d2473f8e7e1f6c786478d881e0dac23a87890f1a1cdc3a985391bc60fda2adc469027104b609686e68a2b1f8c3c443a58be6156a038c0710a2a0e923e2c3e5171d19f62a0820f126118e679a80b88a8719ec31c87c50a8619f2436c34311d903ee15f860501f639ca431c3f501b2105242ac6051f711e6630282bf04e904460888f56820b0414039476f81d20c343028e908e8706ac2fc826109ce1e6c398470f81fe046a374c0ff07ea03642168def02350e4620283908d9b151c340466d9f2e3422330c53b0d0118de10487428bcb2d5c2f28be68c4f10143f845a588b612d47ba45838e2a06b2276c5730d2a2572255c82b093f1a84411448986da1b32241c05f00f6286a240c079177111fe2608184821f128c1a7810f0d1e177421b4413867203f439a43fb85320d921e2c49f11d90e161088c2083130ddc1b9842480ef193c441407380ee062403941e786e60ee42bf850080e70af40dd8363061a0e145308363061a01cc542830f150e17ac705830f061a2a1c0e4848303ce2a221c2c38500e60d8c18682fb061e0af41b28343030a0f141fd86951355)) (q (ReplayFast.packedGroup 6 0x336c17886650aee3414103836311a10bc61b98ba9175a0ddc1f983751a260054109818505e20cc44ae83690a4a14644ad8a750bd613c60e68e0a86d325740c28a5512ae146c357895312960e5421f89468663084c0ef83cb0792007c0138085058636346f98a1685e30dcc27a8cdb09e20054109818506f20ddc49f8975066214942b88a7d11a6374c0d2892712120bc415c8275041234141ad8c208663061400a893f07960ee4019801f004e00c42bf896f11020da4198831110d50da60c28fb5136e222a13dc96f0a4a29ca081c373175a2ea44d589311842040c66d401586e62eb45d4827b030a0f2c1dc83571a0a00545578579135624c410285bb1842336c68a81038072131c7924015830a0dcc1a983571a0a2eac5d68ba706ea344c5d4827b04260ab41a881df06d2007c1bb802709ea0fcc66d87670a4a14645398a75039a0e541cb81e5064202146e4871b05b6045464887351976031c01e8157032a040c00a47678426077c00f8027010a061413d835114aa112c3b0c4c5135e1ac44da432189e213d400f80270ae202141908323057a03a413a47438e86279c35389b48e871acc34d89b88c931acc35c89e0850b2a5c4f086b9136909ee54d83731a0a0d5c0c24213830a192413d828504251a366e2868c850b18741b9828f06e622c2109c64904260de41ba8767050a090c2d6852c850b1d9c13d864904260a142ab818506f20dd43d587610902171c2b989c10f0e230c4e188e3139e279426586a712e626cc3d1866511de0e544ce84410872211c4c68743123607c47ca47a386e60dd43118bdb072a26723c3c2b10d4227244ea85ed09963d9c271476187960ee42be876113b11d9e13d8649050a06142b788650c920dcc1bb861f0c821d9a13dc64904260a140c283cb07720dcc1bb88b30f0e1a3413d861f048619042be876797520fca13dc95b0aae1eac4b089570d3e15bc290894b129e24fc4a985ed0996138c3d187670f521f4c13d478f856e403213dc5ed0c5609ec15b8509106e0e5422089468f0f0a144598649030a0dcc1e083750ae6255c3c787ab12c2148c351893f0f0e254c4a5858b087e350c1ca89468f1f0a1432488b30666241c2bb894f0bf6084c2ab837906e60dd430f85ad0c82254c26584e30ece1f4c786895b0bfe286c441464984260a142ab818511722a743248a550b8e149c2908a7314ea1e3c4ad84ed129e25741738fbf0be6132c355889708fa138c4a587a3092e1bc44a38395020210ba3c7c185050a22e4324878f153a2a1c3b08a8b93ca1a6c4f04a87842622e40c282850c9229542e38a9291df0dcc1ba8d129173084c1428557030a0de41ba88b3118a29e454586b10d6616b446088bb117e171c2928f5d1f7e22d445e889108fa125c2f984cb1172138c1ca81010f461bc42174213850a06141b980270782084c45988ad150e231454586b10d66230445d85c71eba23ba543c185050a084c4598a9f0c3a0dcc2ff8aa111821a944638ba9150d2a860c28285042622cc54f861d06e600cc24085730ade199445580fb1a0a0bcc4574a9f915a22cc1b98027078229e446186b90d421adc45d88c7118235fc2e388ef817e1652276c95b0f56258427689568ec31ab435089e70ae6277a109c285030a084c3b088ef153e192453d4a9f830a2a7c481861f0902199254fc6a50d4223f429588fe8ec3084c54d8285030a0dcc01383c1153e19242ca80bf05ce1d844f086b90d4226d47ae89e68ec3061454b86ad0d363d744f242e7830a25744ad86950d5625847ae894a84270a140c28373078207c410982e7153e192453d88cf0b2919261e583b90a5614a42bc45959a3608cc62e42e7830a0a141b982e704a61fa43b086470532220c2ff87ab15420d5c4ab88ef12c2171c2908d1b0b2a254a173c1f11f2a0614142821306e6192468282e706ae2492324c18515420d5c3244aa186e63412109c3730446084c3468a9d11a2238c7ca86a111d21fa446682e71a090a3e1ab8d04850b0d8c142828f153a0c441608373004e0f043478a9f1a362a8462e88d7017d2a86119885c953f0f2c1dc83c10b8e16cc28e8578953b0f2c1dc857f0a4e2aba147c28505820a3c1af8a9b86e622c41b98bac8d1b0f2c1dc852b0a5215f2147c299051e2142142c3730066007c34682850ae615bc45588bd03823d544578a478356336a142ca47118e0a141b983c111820d9419f8ed1115a163c68d4a47850a1a341b9861f06860d7c458cba90cc90a16346828d050a214633283628d1b06141bc8375118a2a6c2e3885111861a5435588c711760d0c3468f5d0c9a2244458824b1be60a2415182c30572145c41788af117e3c343e88a47047e22b2428c1851536171c1e583b906e6147c29282c5117e16044288e2d066222b446385951a35214618888509537231446086a90d2e230c3a888c695232a6454888c4953323041608956952f1ab435989b2952b211c35688368f3b1d9c3ce4a93869a2382548c6a911852a2e462869b118d2a2630f8a878c82220a542c3cb07822a0e23882c1037616e253fc0d91909084e1098c2094fb25cc4ba869512f129ee18088ee94f329e44624a7594ea274253cc8b30d5a230a53ac9cf0d5a254a539c93f12e61ab44ba4a718f56277c4ec86a112ad298e0c28df71ce6298632087aa94330f2c1e482c51432) (ReplayFast.packedGroup 6 0x2940db88e30d721a8446c88e91b9a1324304849700fa114a0dbc373036e082c68c41b786e6336a0dac15702a200541b3831d00660c6c1728261030a0dcc00f81bd177e06d40db8033003e06f445787f5117906de1b9876719b506d647188cb11560ac435086b70be21d9c47488df04ba090c39888c90e3a3f2a0abc26102a20a1c00a818506e61dc432489e11a320a940ab81b5040a068c1b98033003e0d5c1478317060e165c48e893709b23f1c195856d0e561edc1238d9908ee3cec74141b58346278452a81b5036e148448e89c514ea17c4265879d09cd055e0c289e10d42279c00a8373050e295468c88e502ae0ba41808213041e07d46828937028a35ba174c34d0b5623820abc8e5034606144f086a113ce187c1588615050e29542408649136a0de4019801f06ee23140e081bd0c1e220c6e985190c6224dc53a824b06560ba40e681e10e36091c39a82d703ea29ec0ab85ab1eba229a152c01506e6346415288e509df082c66d42a5802a209c04e822684c30544152855d04c213bc18b8e7289df09840c28373003e00c41ba891d0b1614ac29189db13a225d435d89b50896111421f884909de263c4cf80d9072a327a2c5c91d002a15844e285fb118a06a42c58185089629422c5c37306ee21242c5843b0c0610944cf80d701fe37b22c5c84906e6007c018898f09de29fa2b0c37906e618f2130c185003e009c13085290a4a276c35d8db7136909860d18033003e27142b0891d038617ec2c589b5088a263c225884904c21ccc3bd843f10c6267a2c5c1850d7614ac4ed4561862e06d442a87e7118a035c0778849055a263c2fc8561030e26d22b0c849087e0bf44cf455d854a00541b98033003e23942ae858b138a070429589db0ac234622c5c1a3030a0de41bb85290a36180429288c513a220cc4ed82ad039a18646e986bb03c224dc4da871b04960cac225843f0e6a212407f899e8abb0a944728151002a0de41b9858b0aba18f630085008b170dcc7398799028e0bc22aec2a5138a23943fa891c854b054400a818506e600cc00f837706ce17fc333864706360c743c887ed038a162c35282a5137e24444d388db0a56112c17888bd107e051c0d28425190a03644c042a58d4a0c6c18e8033003e17fc3f681c506e60a9448789171196112c68c852b05e2157441888af028a1d9c6598cf1030240b2152c6a506360c74019801f0bfe1fb40e282e5054a17ec3dc87f511be233429588ab0ece09742a0872b0ad2091c3db863d1b323cea3fac373148d1ee61b98d188b17054400a836706360c74019801f0bfe1fb40e286670c820dcc47489210f7227242b0858a8fdb0de41b985010a52409a3dcc5ff002a199c320815106ce0c6c490831d11d200cc312818506e6007c35e89df0fda346429588771e2e231c60c81a5028a3cec6594791898a06120a8c287002a0614434815111121e4435986a71116223c2ff8dcc8f2300540c283730f22372c44547918f2221840a8888910f6112c018801f088a03cc42a879907723e9400a83730632084c42b479190f60544444828710d200540c283cb07720dcc00f8377078200c412c87f5105a03c42d4888b06ce17fc21286671b9a21c44498647111e036418f86a519423204102846108ee1e442a087b88b5300542d481848feb0544225888882a30a1c4348015030a0ac435686b90d42222c43d888f1b9a35fc304884f10e2132423e849702a221d23d5c9d913be1a544ed4613835619a2178cc1905e1162e0d58cf4850f0a1c0c283630b163ed4189861306ca0b14525461387960dcc01383c1067e0d0c1a085b5017e165447e89030d2e24022c5c28707960de41b9802707820dd43098365052a0cfc1a183410b6a02fc2ca851711fa240c47d858b1a35184e1b180150066007c7d786130772007c18a80a715d61eaa276c4ed11c9184e0c28351050e0b141608a9105720d8c17280150fea16a61b98dca89db238c35488de850f00540c283b906e6007c68c85a9050e0d8c17284ed014e0c5417f830d0c260b0432b88c50feb239448e8e0513c11e8e46c88bb11ea243c22889b48c2712040c283cb07920f040dd8df306ca069c32782990682220c2e484c91cce403c30944ed850e169c1b185a9030a3ed4189809b111e222434a888a850f16a40c28363050e3ed4189888b11121a54447809b0fed0a1e14380150b520d8c0c284ed11c61eac47286951f4623a2143c02707821e8c05f834106ca0a3414482c1050d1eae18a8856850f120400f82868f4700543d18fb501861fda3d1c4ed0f0f030c40045a9858a06ec28f80151be62a942e445a78b520d8a276c37304250e1644588890d5621ea198c49d0fe903e600f803101e2111c07c42f19866082467a4213870a34620d3c1a7042626e434a89b484271a7c35589e6834f27844f286991365040e1bc83750b4e270200ac015030a0f2c1dc837305e2069c55785790b763454109895d0206196c6824103840a040a109c37307960bc41dc81a70af234542dd8aaf040a06140818362834f0bc41b98bad1752005410981df030a00cc00f80270cca0cc44a781a70ae6255c3c38cdb038637dc32084ed0e0221523c3c1a30352298c48341a7929e077c1b98033003e070446881a719b51d9e74c81a5034e2442198c37317522eb442842f186e62eb45d4801509ea))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec4c781bd13c224742f882ab0492061433981e10f56069c28c89d114fa073430b8447087218ac424899f0fa203fc1ca87a90e6a19dc285427b923a0a944e8832b04f62312195c185037a19cc0f087ab002a149c4e2837d14f90a960de81850ce607843d580150a320a92190c29505120d92152c9c506fa25d213dc1bd13c217c427841e18d3a1a5c4f041bd8ce606140de81e104f6111415282470642247400a843f0896267c4ba884906fa0aa44e2851b055a2742123c44504a2091a190c1850d2e078413d8445054a005448b843f089626644b7884504c20aa428d89cb055b0e5437442a5931e1a5c4c4427b84f61a5c34c89ae84f7276c35189b483c314940f089c5002a007c013897506fa0a944c741e18a4a061434c81e10642269a0f0c1850d32007c01381e104f625f4152c449050f14ac042427b8896111413d852b116d09ee00f802703be02120f2c967088a258a0f0c1850d3212040de82c50ce60054202837d12ce147c295896b116a091c48481e1087e25920f0c1a9054e073400a837d0be618cc1fa81e50e3e0782123c61d07960f2400f803108961814441864f067a0bec78580f310a9079626586170f6217344768249049623c4484892705f638b20dec67301fa00540c2895d048e1a5c222895712860636292894f030f0df449f40fd802a06141a880fd0ce61a6c12381bd10661114292897502ff263c1be89c481fb03f44f38185030e0a141a889e1056205fc4e28a7313c200540c2837d131e40343e887db0f521bc40c68f5d114e3aa449b81e50872267a0f2c61502020cd40e4c18506f20dd40e4851714ea073c1ca8a7b085e11f47df418d94aa16142d585a314f629d40e787a482ff07940c28351030e03f44f38a550a3229d414289e10562063453c827314e60d342d58bc50d223d74326847d092e229c49b899f065e092c1ca810102fd07960c28351030e03f44f38a550a3229d44f082b1031a29e41398a7b050e23940f282a50b0a09ea152c71f0fb61c6c3d485070b9618aa143c2b103ca0ac438f87db0c560de41bb85e903ea374c49b427b8ae21722139ca55039a072c53a810314f506360c2852714a9061e07e89e7030a0de41bb81870a52180428d8525118a374c4e88761055a073449b8619087e112c125832b133e212407f8e6a830f03f44e28015030e26d44ba837d088a263a0c3c0fd138a00544ba837d131e11240c3884882af180c0ab40fd830a0de41ba86b3031a03f413d887b0e861d842d68bc50a4a26a42e8864d134e14ac49688bb05d60ab40e68967054a12944878157857e03bc139815704e909ee07e818d002a111413d82870206142421f834d0b562f147ae86910c62193423e844b0a560cc4180832f09ce22dc4c2883b12f60d2449444e786fa22f44dd883f132e24bc1a4c2ad039a03fc1ca824b02fd0cc645a896312d220e44b2892712d60ab40e685f501fe186c1fa824b06563daa143c27b030a1ac400a826112dd09ee0c286b106a20de41bb85290c02146c2258525106626244608845139610fc6e982ad0c3207344cc893307ea03fc125832b05061e14216839504f503f60c681850d62005407e8349088a0a1c19888330a4a1422198c1850d6200541e583c1087e0cc47ae80e70c62112c273851b0a4a16ca273c58509ce25bc45a896312d2259449385a30bea0fd412587bb12d5139e13085a30ada0df447b88bd137620fc4cb84e7125d15b647988b7130a20ec4bd892909cf186407f84e6850f14ac143896e8a1325e44e4837d13250d260c286b306ea1d0c3b088f5021e265429581850ec222ec15681cb0a3e14944d489a712ce0e5428487b10e3e079207ec18d030a1acc1a4876111ea227429588bb030a1d843a1837906ee147c4d489670c320a942248603107a374c07e892d09cf092c19643498692139a2aec7830e3a0792273c18d030a1ac4451844b030221121a4c18d064314ac18bc01f004e36da180c89f06fa226a174c96b0a4222d2171c3070fd106360c286ad06a2009c1e0888914aa06f40c682e9126a19345e280bf037a0d2432686ad0fd20b8c0a280c310450ba60c6818506a21ab41758301152a061427382cd06a206f452a837906ea0c5c2d6834d05d2238c00a824111c2017c2b8853285d306140de835114aa00541e583b9040a0ba4120805f005a0c842c0431786a20f0418b44e7837a0d4452a83c10b560c5e53d8823062e07d44714317813a2372180c1850d5a06340c088a4831b06140de818d0509039e1a780e6854b00540c2876112fa1494147c37d134d0a1e00a85290a5609864df837d1311091e3a1896112ba1a644a5421382a225843518956838b1e647d28854836b06d44a441bd95161ab435089e6836f187c3208481110505460a886bb0d4a26e20dac1b513721a844d941b58d721a9c4f2415193be1a9c4d740a5934e1ae44e1401582a20a1c00a81850066007c05285a912ba0d9c18d831d036a06f40e286070a4e14a43338a6112ad06d614385a912ba00541b3831d11a20c6c4838373177e1fd44a741578066007c292852b0b2d02962d48151050e00540c28033003e09840ab836706360c740da80a5038a181c293886d0ccd029600a8367063a06141b980270782029417888e30d721a8435b88d911d2237c6bf8243017e1e1a052c01506ce0c740c283b9003e) (q (ReplayFast.packedGroup 6 0x244213ac185039a09d404f880b103e0b7435b8d7f10461fec22581810fe503e648680f885bb061413a880b103e1a9441542d184a2182c2f342b38c3a0f1a156c6b9030907360e68184854f0b4465f428f86f20dcc2b78500839b09d40e6880b051e20620e6c09f0bfe0a9c40c4151839a05444a542a984ea202a153c2751016027c35382a3836e20aa147c6b910450a26078842484eb09d43fb42838bfe2a2213ac2d5013d03ae075827484f71a8c0c242758c120622139c6091511097e00a852502ad097602f86c51a31091e1198c6083a70de41ba81d284273ea40a641f5856e0abc4ad41e38c72368a0f0cc5d0756318207ec0fd00ee25720d2c077034a279a0e6c4b30425072e30087ec83930aa412f41bd86da1b32097c61f025d06ce1ec8fea83530c7470c41a7809639d2036c23900d901c61ef807080ef194403b418d85ca0b72059c0b30ce1061e2df902e81d307c436340ab879a154204fc82700ef061c074818500ee027c4a081a708e237cc15c836305ca0a8c14483430156063446188e311fe114448d418d8d561e8a0c3c0e9030a01dc04f8fb50709027e03b80e9034a06141bc8375013e061c1a1818d06ca0b040d489f711fd06a603b80e9030a06940c3834306ca0ae448d80fd05822a44151836305ca11442768fb51111063604f81850d5203a40d28077030e0d0c07e836306ca0b9415c8a99122e381427683111495061e4f286a913bd027e03b80e9034a0054240809f058211c429081bb06ca27944ea890306820cf419586150bd6073c454893b0a4e1424308892105562a3c0d4409f80ee03a40c3818d0a3206f446188bf0bd618541b983771be60d8c0d982a305860ae417288ad105e22bc0e782490c561f443e984131bd6224404f825f01ce035c45b85d1084906f671f81bd108e0acc28c89cf039a37cc1b181b305720b9447f891b0bee114454688e30346026c2b885a7044d06f62f58e3d1be60d8c15c82e5036623ac70288c9062221720d9cdf305120d0c055418d80ee03a40d289e5118e0634490836305ca38144748311111d06360d2807713ca17ac07482b90365061e03b80e9034a061c4f288c70bd606340d9c1bb1c7a240a0d4c447109906364e489e5118e0b0c15c884d12421e3c0d487d70a661c740818a5d1205061e00f802701d237cc161808480ff1d9c45e88af035622aa03bc077088a03a40d28015030e091c03f850913262484294851b087e112c46389d51346213415382ac830f1d440744157903620341be881080ef03a416281a5030a01dc6f981e081df0a3c4be407781d20b1407781570a4a120430e80e9034a00541e583c90a12248430182fb00ed055e6f980e881df03a41628525034a005407784491be61422077c0e9058a06940ab80ef1be621320abc5250902187400a83790ba2180c284844f139903be07482c503761494240861d034a14ac441851f14320b940ab80ef1be627220abcdf3118d03be15484a50396073447d40e9834a03f400a818506f20ddc4b080e9120e03bc0ab894b0d5e255c292851f03ea253c4a988370552061c1be89430c06374c295892511660bbc0e684a4830f03f449f415781de03f40748907127e03f40ab843f128e11144a1801506fa253c29483691166112c15386e9106d055e2228943031a0052077c18501fa256c355894b099203f40c2895b0d56252c07489070bee06944b0847d092e12744a3889701de20dc53980fd12b609241558157124a061c3c287d91e19061e07e895b020218540c28a55034a2584217839512a62a3c2d181c882af040407e895b0c2a061452a81a512c20de41bb864d1ba63aa45e285850b4629ec53a8339039e1bd414187ad0f0a1e943d0894f0c1a250a077c0fd034a25840c2895b0d56252c24b8947093a225c080847d01d2241c15584471c82250a074c0fd02ae256c2f58869030a29cc07e80ef01d2250a077c37306ee03bc38740e981fa256c0c28a5504a206944b0861f002a0de41bb837d129e183c29388831ba629e4492827303661f5c38e8187106e03a415e8275034636ba0c3c18514aa149c53c827301fa256c15a861506e62a3c0f1889703460b9c2e384d482af03f400a8185037a055c4ab86af1296111421f844b1286251c41b893f06fa0fd407f894f0a52146c1b488b312a610b415981cd0ab9055e00a852502ae061c4a741f58a4a253c00a8449030f061c4a141e193be1abc4dc41bd81fa21a20d2c0fd030a19cc0de81e10f5609ec34a895b061a061434a81a506c60bfc44441a5830a1a541b181a5062222220d2c1850d2a24d4145891b05de0cdc2fb82490c66185c1bb837511c607d447f833f020606ec4e7828905460b0416181a5047e230c423872b0b0a073433d86830e6a11f407f8437133907d60c2869511c607d449a41a585460b0412e81a511850c360de80fd030a09ec34a895b065e0c341b1432f830a1a5444442fb85720cf417d836084f70cbc4c780fd12ba09ec0c281bd0ce6120400a8a7d06fa2714307832b1e16222a197c673090203f44ae827b0c224004195c3cb07920a6419e8076854b0d04807427b837a278407e895d030a19cc0f087ab123a0aac13d82c10a42274429389c5201a1f443d488ed0376240213dc8c5037a247407e895d04f623144e281a913c217c4155900d0fa637ac1ee825c84f7) (ReplayFast.packedGroup 6 0x21546e28dc8814f007c1dc80a700fa009c07380851b8a0ccc075c30b01f9039e1dc807d024a0712052c145160d026e04f83b90cfe3e9410d81f101d501f603e809b06f20dcc0c281a50c0e0294538848101ce0b041b28363053219940f8850081cf026c052848100fa061453881a51c620d8c303837906e600cc00f8313061e19946ea40a580fa026c0d28607030a15bc147852706ce029407381a901d70c6c81340e7911e22243508868814b0d9c7c4830f204d01f60ab80a502fa026c07d80e7051a0a641b2809f0c4214cc03e86230c120dcc1bb8425030a035c07f40e78136039c07581b5030903ae073817d014a18241bc83770902179c323809b013e0f241dc801f078200c4078843d01d60b0c253813d020e06ec46e825f06c503c6052817d0c120ddc1b9842502fa007c013808503e23d5401882d501e1039e0ab80a502fa182407d809b07920dcc1bb80270782109421c844701ae1f1c6e480e70a42061407f8365054a132207fc1c903122794423899d139e07d407f83950996046c37b87a90de2141433a842e831317b415886a10c56268c0c4884c8393256c4a3883701fe0adc707878e81cf009c0be80a506e618241bb84250f8e026c1e583c101ce16d40dd8a710309055e052817d0136270c0ab81848357188451e8a5a83131f6407f86fb0235055e4e4860907920dcc1bb802707821a8434f894f134e132421287c711ae403a052c09b034a02940c24101848a0702052c101014a120404d850902ae03ec1bc83750d4216dc19085c90a2e0d8c29981f307f619920bec09b0349040604d81a501f6029404d850902ae027c1dc801f020216dc1b183150626029c2e3867e82031a840c240e78a6e074c29640a582ae03ec04d85090492098204dc0e70136029407e8df301fa0b0429b40f992be14da052c0e70136187c1e583b906e60ddc3208189014a04043048f5f0cd603e42124101830a0404073809b01f6098435b8156814b0294080c10102f906261bc837705a105f60738157090209ca080c64101ce026c07d848104e609842db8343030a1ad40778f151b1a114a073c1cd013605f40c480fd00ee27841b18077068609641e583b905ca06ac2bf81c9139a039c08088a683930dcc26a902703de0d92080c2ab07960de423e8497133e04043348e410346263c30681e6835701dc7da888a8313026c4a0818482fb01dc48e818901f9026e24081e500ee05f412189e1013624740c4c2b91be5026e1a18d8d00ee1204121884906f20ddc2f88f0d0fa637ac04d8dd30c1a263c3f482e50391026e04f809b00ee239417c84711c0a23120bec1e500ee027c1a18d8d013603ec1e583b902fa1604472884913c2271415b878f06fa17b43e9898f1bd6062448e83dd1fa1062604f809b00ee23941a183b9003e0ae4703861106be029c5758269031105f604f81e50686363404d848101f62a2413985e90c16055c3f7827b03560df417382dd11b63c3415b80d905da05f20d5c90b130223540d582ed0cd1079624080fb03ca03f45448273048635fc305830102ae16dc14182851216260443881a90c262352142c0fb0506182c04f837d05ba19a40c082e704ea06a403e807e8507182c142837d12160bcc14188d4850b0b7417988db050706a413a427b92520df4497427590e20df443f41e58902079412180fc83cb029407d8481129e0df40f28942814b120407d8185050a2a241398607014a0df44be86b91319090e3038a8883cb09cc07e4103890209d207dc48101f6040c0f2824304eb0a0c07e4243820603ec49f8967055a25ca0f2c93f12ce25e43538184836f1efc2e240fb8206090c07d83431b1a120454486090bfe115a07dc2430206259c0198979036e12040c2869f12e61874295852503ca0c3c70c80fa83cb0ee4019801f03860d8c18a83130cca2b8c46941b792f2040c4b3827b12dd040e081896f036e25cc0f2897904931a740c241e5820625bc0f281b712e6061435b8471127d06de124897900ee06dc4ba424983ca148c4b586190592040c4b7807712ea112c41c81850a5210fc352896912ca24fc07f868f1c2a0d9447889090652073c476824914cd07960f2824380ee25d20f2c24312e6040c4b784b30796007c1e08031089620e40c2844503ca06dc4bc86a5127e0b1470a81bb121203dc2da88f101b2163c64d41b78bfe06da121c1030c4a14dc081896f030a01dc34e897512f2073630381b68207090c45a831712e60ad40c2807712ea07344b485ed0c561f5c38e81030ae6172429985a312f21a8449f831306c5040e4b988b512d2234c3bb88f1020614ca12fc313014d090e121852b12e5090e290848100ee25d40e68969048624fc1608363150a0d942e482990cc9090e2f6807712ea06140ef82e909020ac4350862b12f21f443e9824315121ea46f588f10c16073c48487a5137a161446985730b91073604f84810772181c2b7828f030a2a244bc86a1127e178433f8fa506c5055e151898c813f09d40e6825f02ae2044240809f0c122a2415484ab0309097e222825e854725cc1be89c282af101400a81cd05de112c151815685df0734177843f05f60a8c20282a9002a061440d850906fa1a844b942fb839a027c1bb83750c821df2151c2a9030a127c04f860705450bbe202827504be114a173c83906fa20fa16ec6070c16))) (q (q (ReplayFast.packedGroup 6 0x45413f41a787b2093465d818516020564730880e82fb111c21e8a34823706847088c211c220db403c8cdb1a3605f462e81a7192200f402e81951b22046c3618205005a32ec0a28ab6834f01741ad811b005905f602183d91c22030439088a10212069c7fe8c9103be081438a802d032a05f20d3ce11175a1f1413e8d16834309d42a683ab0aae171c0d3827b00823cf4791876d0ed61b543b1838103422ffc02e8e5f1c4a0f8c61341a1880a130c2e3854d011a0f9c7a58c07024a06840ed8c0f184e13247c2848c83b7018c6e487c703d6076a13dc3ab1e7a130c7918c050eda1dac36a827b17fa017472f8e2507c6306a13dc75b168a2d1c5a483ab00f2018c37e83e71b921f1c0f581db18361f3c2a5827b000200cc1cd8503084e239c2d982a1016a047a13dc383070217e420384cc83b701e40b981da834f171c2a68585075601e41ec827b00820a0c79e84c31e461db43b588770daa1b943ad8383070213642028a571bc208840d3805d1cbe175c6c18f390f5e3cc20d3c65101160a140f381a707de313a142c47708b211840f283e307de315a141c3e71e96059a13dc5c70a9a0eac79e8f230ed6320c3908c5900ba397c71283e319c1069e0d38923057a3f0a13ac275008200fc60b8c831e461dac372872119ca3abc62c4275875609d479e8f230eda1b541c0827b0506301c13a83ab1e461db436a838104f60a0c202876b0eb61b94092828501862ffc48f8a2f1e6214ac31d428580320eac791876d0daa0e0420282850343018c6e481eb0f8e049402280cd01ee03cc01a81430342373a142cf230eda303c23085fc85070eac791876d0daa0e0c26e83810ed61d6c3728f3d06da01e41418b7316de0a1c625805d1cbe3e6c6c18f39050a3cc2143cb750f8a175464b428387563c8c3b686d5070210141c184dd0ed604941ad81a7005a0a1c3908282850f0eac791876d0daa0e043b5875b0dca0db4397805d1cbe3e6c6c18f391e62040c5c182858b223c2456a428393a6314a13dcc2b1e7a326c2028f23024a069c662872116be319a13ac3ab06da3cf42618f230eda1b541c18381080a103420382751e461dac3b68f3d075601e460b8c8304f6049439781a7196109ee1b6827b18922dac5b48b6d171e2f441f287cf191109ee09281a70e422d645ad8c5117a23b5a13ac877183a2e6c5ce8c8d024a069c65b84611dae0e9423b40f98a9a0f8c0678ed10b661a14344850d07e6179c31680f8837301240dc427385b204fa130c98b1e4906e620f81250fe2021c67681b901ed097e0928ced1069019e0248dbf083e40840928291123e0edc1de8ced00ca019c293851d01ee3d2c4738f4c83b73a240ed42519dfe093e4a8876d13f10416031804907ce02346df8125083e40843e38dc9077a07ac293851d0a523d2c4738453054213440884015802a0412088c015022101d600a8074849b00547244249802a126a122c0150e81090e00a881283eb005432141ef802a39a20f3c0151ae5079600a83d281cb00540724035802a00d204ec4fb0aa607c46c08b7d0ef21fc455d8f6307760ef47ea809d057a0c644cd8ddd0d0e193a0eec4490a65076e03c8e87140d075e0228e8483a708747bb41cd83e207240e5c0c3123d07260318700838b081c67441b59d1e03820d4c0430282033409287c71c4d069609281a6831336945eb417f802a385c1ec8703026a3d920bec03d077d055e12d8bcc82a318842d8411b840e3642083c76d029219f2081c24d049e1b0207fc1651c9903f6230877e81f7195c2e18f6f080a2e342b483b307e2245423940f19a2e017c63140ef878a3022071c69b0d42290206fc0e30006037a075c05d1cde000c727408981123ef2073c2bb0372406a053c01503ae076c01a409f80ce077204ec3031fa9026e66d807f842a00b200fc0391c99005600f801480fb14742d7407780ba3d6c0b0858680673c3c3ae839c806301747cc40278baa1daa00fc07d01e200c416a807d020601dc03e8033030a007c0138287020e01f203bc03300fa007c0138529010900ce0c2803100fa03ec22480770066112c07885770ae60b5407785b70d760982019c03300ee01f401883cb07720b54075403380fa11240c2803101fa17fc2258481151200cc292815080ef00c404d809d00ee027c03f407780fa112403b861d01f60de41bb84810ede179c0e585ff02fd027e081807c813b027c04e867e813701f42ef85d100fe2a24073407f80fa112c224818500620694019852501360d8c0a84033834a061407d850901de1a9c16a85b6806300cc03e80ff014e01fc018809b81361582083c151088a041a018c07d0bfe03ec0188274820f03ec2db82610d4a142203fc0ff06ce00ce03e80ff0bfe029c30e80fb06f200cc00f837706ea12042f38665020e046c323852b0ade15cc0e18a4f00fe34241d58cea8237061403e80ff0bfe2a24083888510d21a9444741078c3a2142018c373003e0ddc0188449051103fe03e80f1834a039e3a880fc814f01f430e825106f20ddc30285e701f6029c073805f01e203fc320830f030a19bc225844902a2149413a40ff80ee222a078c0a701ce017c03e8605057e009c6e78dd910a9039e03e80e701e2215434680271b9103c603e861d04a20f2c1dc866501d71604292857e81cf01f430e825101ce199407540e7804e) (ReplayFast.packedGroup 6 0x112c553407780ee040c03c89f90a820a8c0f8886700ba0b1c3b6876b02921b94763815503660eac65d8d17030a170c32b82b7020e1594102802d09b20514394855a83671dac3728ec702aa3e6c1b6876d1ace11643ad87730eca21dc2a082a30986219c79884270366345c1f184b10ce606142e186571d661af435f82b11c8106ce3b5875b1e62109c3728ec702aa0db43b68d6708b21c8c43b85410546130c02e82c71e7a06cc016865f041e1b5c0fe8428836707c42a9821b03663ba40a28b75192e048e789855b05b6048a0d9c21b18fe2e14660811f04d2051c1f18f9303da34f4258412381a62f4c394410390ce040c1d581f111423172081cedb0eda01dc1b6807903e2150476b87eb02060ad465d410386da3b6c3b68d6708b2150476b87231ba23cf46298c4b16c6040c532804d01160504066829f02460d1c166899b1e3e064c01a407790ce3e0403b81b3075634620d9c1f11f02017476d85d70e5e1dac0aa86e50eb6360c79c822d0a06330c0d98c991e7a34620d9cee902062dfc1e183cd0fd216e2089c4670aaa079203bc0771f02319203bc8671f022b0a02ac03300aa01dc0898bff098609ec615419d857e0e4436b411390ce044c261827b0226346c79e8c9b09861d240aa805d0756397c1638cc51dd634ca089cc6703e2317479e8c4b06da061c2df8c530206041c01641038282086c0eb407780aa00cc03b810309fe31140898c02820700cc02a8077020630ac6108eb11e45040e6008f3d17f607c40e5407790ce06cc1b68103033a07046a3807718d907061b683ab1e7a3c8c3b586e50eb6070402e872f0bae397c6c18f3919aa055465685911d363ba20e0cf230ed6175463b41b38206346479e83ab098631943a4872f1986382464c419d855631ea081c04d043e13d40f880ed0382067428b81030366165462e828f1b0506ce261836d1e7a3c8c3b6876b03661b947578e3b18a605046254103843e13d40df8e3b07b2130c1b6810318de16546c186e7036633240a08b0910aa14ca081ce3b09860db479e8f230eda06cc662814119350156019836d00aa1214261821318563e1c081876a842700cc242821309fe30a2109c03300aa12141098c271842116c3a58f2284270af461a405589860b0c019821307ca0db407d805509f630ac2df81871f0e1dcc3de8c0f00c607c40b784690fe20214581843d096208b428940fb8aae03ea161c03304260b0c7088c28858700cc1098c210066084c79e81c9180d0b060cd8b94857b3cf40e48c0c84270af410983d70aae017c1f2836d0582061c7538079170e2e3a160c3e500f22f8c5c7421384260af215fc65f1226261a109c867057e030470f8ea704250afe2ab805f06da3fa468d818719750af66e883e510ce01e46d88be1171d06ce43b8ed708c206ca15dc3d900bd06ce29c842303650ae60c283570059037e37680de8237131c25e8d5a81a3131c25e8cfe8067046c01980d115d615040c282b78b86195c7db8faa855b1364313427b9d623e1a0becddd02fa1fc2018c27b006105f61f185b31cce144428d86891d2e114c24b845682bb049406681431069044e75786e50ed6311a081c27d184d013e1f3806300f211a40b78a0710b2013a07dc05f1841034608d80331851013e7d882391fea3a5c4af843501a2044a019c15d006605f407d810307ae1de465884d90986022c03c85410546013c0168145172633843fc82050f66410c672404f8a82083c027417d8066057407d817c834f0f5c7a88fdd021103ee261820b01f606120bec4c302fa3162019c15d034e0ab401982b705760ae410a898b0cbe130c7d5876d10ee052457242bb828a13bc0ca85410546345c4fc876d0ed61c8c3728f1f1d8e0b345cb42b993ae15041058fab0eda05244a68568856f069c02e82c719750ab61568cda820f041c7d542ad80ba0b1c26183ab1e7a1d2472f81551962320c7758ce0834f0aa40d382ad056e317422d81a706da13bc0ca854120663504016822d028a358215bc2a9055a069c15acc5d1d4e345a156c1a706da0adc15a8cbb08b6056c0c38d1b055a3c6a15bc1a718b90ad61b680c100c632ec68b84611f1e0f940aa88cf055b08b42778eb6834f137c0d342a999b6017c62c428d92be04720aec2a902ba01747b784051d420a34757828f8dca1dac510428d80f234dc698808b1792410a081c4c3203a2c0474f8ee4806700cc081415d85520a3c1468d190067017426183ab034e010479187490066397c3b6876b02ba1b54372875b0702360c79888731fa50a3668c81039f561dac3728f9b1b061d6c02e8f5b09860db41d581a7008200cc4828f3109ba040c30c81cf0f422b543c1845f0f5a0a3476e42ab80ba130c6a583ab1e7a1d2472f872f195e05546ac8eeb19ad0a3e02e84c319ea0eac79e87491cbe1cbc0aa828e85530a942618c6502fb3dbc1eb87790086030403188a1010214740be42a59a32017c63241e380c6078a027c65f009e0f5c7b7838d080a136441086d685470db422d8ecf1cb90a3e6458cb51dd633f2146c5450a0d0a2600d8ed4850f047c07c41a787563c8c02085ee8343143451f411b8342046c70881a718410a0e269852c834f38442e3854d00f2010c1418c5d00ba069c016835b160e32440a28e9d1975069e02e81a71a2e0a167cc827b9d4a3a84213840504eb)) (q (ReplayFast.packedGroup 6 0x84e4f68e210ca211640fdc3cf08f1075e0a98307061104e67bd8213027d03762e3854d07c63d2c12688070dc21b2c0b78a07045208b42598d8907663cfa027c40f0b8e095c0f88047030e14bc3f285311a1221542888a1f037e070c08a82cb005e007406e8d63018e013c5028cd2809f030c0278977052e0b7c09c4131826207ec0fc803304d601740eb426b9c2200cc68a803307b2093402e840f1d4234a2130c66b1b66174c227422987c6171c1dd8a390f8612a47ed86850862257c1f985310a6e14445f641f782fe028a098c1f70066384409881fb0452028c6354229881e0f6404585c70a9a028c5b28b6718aa031c74a8c7307c6044c0f28c7508ca13141f98d650afa1e241108d7b0cd904c62a68c4d181202341f383d9008603040f28ffd026107ee0198c2483f300cc64a41f7806631840198c2502ff03040bf41e19af6118447c81f90e6d062602e803301d612840f0416582ca06220f0cd29049a32fa0ebce9d197d074e0b4816d01da25dc0e3902282fb11b423784010069053604780cd006904d66c785b282630f9c4378e1f026a0532081c3d9021102ce37f895108c23b5c049809703ee000c098405589f62aea019c0550066029e127884a81131f240538516809f3a240598a06806700cc0be84fb2042040c0278055011232620bec1031a32040c02a83890549040e0e9817d009e00cc0f884f50206075c02a8033005a08340e480971de207820ebc03309ea07c40818055005a0834773809682fb00cc27f804f00aa05f4044c037011105f60be8c90809f013c0e98d3703f6013c0e98bc9015201e401981d7018602720fdc04f03a634dc632803300c6075c0d98063006601e45e481fb1932130c02a826909f607c42a987f1037e106c202820507323dcc2308cc283f7015401990050b7607c473d84db08923fb20e9c4ff0065013e0be8d1902fa00cc03c805503ae346c2e3854d030e00b41068185012e130432d86d90dbe1b946cc887d1e7611dc68b8cbb08b20f8c0278c5d1b063b1c11681550b6a06c63f48fe0809f011c027418783e2171c3f2855309ea27bc023821d12aa074c00b87291dda09ac33180850bce110c224840282fb0bd402a4177869e3ec2096c12d1d8d03fe1048f588063017423e803081b30ab457f406788fa375c1f7845b080a1a5c358848b0322109c13a403380660bd401980ff00ce03646728e1104a234da06cc0ff01b23844671853b0b7e20a4016836d030e4014658815d190503fe66d806701fe346a044c089030904be1b6827c81ff075c61080d98e0a03264a8876d1441019e064803300ce2eb45d38cdb1756317401c84c3205203fc68b81db192206142e1812f04122c0c11680d8825f05540b780fd197503660ca803901261b7c6cc87110dc21b2c38c81fb1b1218fc1d985491eea11d435886550812064439e80d90f36138c0d840ff80660324240806718ba2eb466d8039098640a404986df1b321b643b1845b0b4a375c20280ff0d2e0612082c0b502d2394207fc47d00c6123c2458155084e281c7d8903704fd0326019806703ae0db407f80791c2201246718c650e0a041437086d90dbe1b8c64c87191af61c446cc84c304e20324698804f0296330c07e80c711f23cec575822702aa3e5c70082cd0ca22c0c097802c819340142618ce300722f1c5e1858503ae1e7c2d287cf019210142fa863515d61fc40ca854909b21e540d887c101b217143588190825f0e5c191832514ee0a2c0bb40ff81fe0944261804909020db462c8ce1020a013c6418cb1006e201c7c684610db21cdc2ac8f7481ff120407f8105097a09ec22d8c8300723bfc114902881ff316477f89510eda06142e18f8a80cf00cc07f806719b6345c1f18039175a120402e80a903ae094468c854d0b8e024c36c86e50eb602b4763822d02aa16d42d986890a0614342888e97073e109c143812f092a030c0758ced010e32ec2ad813f0a3a0b8c6b5857a80cf0124708848100ba019c5e48ce31a623fcc1f1818509821c1436c89510dca1db405683f1045a16ec2da85b30d0a14340be406784a202a40eb81850b8613047c6806681ff00cc07f8cdb00720a8c1d840ff9c2201741308ce3007203fc661828f0db20a8e3728e5c851f201c7a78c9902ba00b2130c4b50152075c13d80670072085c13040679906030c033427b896a116c01b88071f1a08a67ba873f0db1084e4af8288825f12a422a862d025d07f66b8803483af024402ac39300a9072e22d84b51f3a3e2a06fc0df0ed9028e02180c107b23ff40a680a2838319ac089c3e3022506ae2ba818481f70f9480440778b7e170c63e40558066015403b80fb00f207c427d89ef013a06ac06141b39c2208a477d41ab80c6360403684fb0fe207c402384c300f2210c08a8449088e3fb40d585bb1fea3eac7d8877502aa2b7207dc03300aa01dc07d4103843a405207dc10301f61dac3728ec702aa39745af80a903e2011c03c80c303660eac0438b53182230c4812846907c638e20d9c0fb0152030c3b586e51f3639743ad81f109863cc40438a2d13fa112c2238a310b1a28aa081cf23184103ee08180fb17fd040e0d98103075630820d9cc0300be30ca081c1f1020630040618f3d123e2fea081c5c70986018c0d9895503a60c6c08141b38392018c26181530207171c0f884db0fca) (ReplayFast.packedGroup 6 0x6cc01683630572196c58b8e37006217fc33581f507c200cc69241b387b20884084415f8b8212ec68d8c2b18ce05840d7815f005906be1ad81751936384c662415f835e203a020c3e100de19d425d876b008216743b1822d0a06201424883a880cf12ec01284c900ce19d42e08b3b023a1a44349868b1c6e3efc14b829506520d3c58685dd0bb62ce457d8ad904960bac0d98805086e145c1ac815f02b62cc459a8fc10c36073c36941b38976170404881b280cf12ec01280671a3600ec81441b3818628ea0d8cf8b02c21ed2033c02500cd06be3c5887c80cf346c25d8f1d0db21b7c3b187111b32019a020c3e100de170425d86750ee61dac2ce87bd0ec6140c2cd83a9076601020d6c0331a25061e1d587d51a4905fe0128d2c82ef0714016411d967625c4589407d88b61e32036c6a115c100c6526807d00621ae43538b42806301f45268b1d0d3e2c6a012c025030e171c0d683e70a9a0474018817f1e96018c0bb806c835b061c1f385c71da208ec2a68025023a00c40bf8f4b00d904d643381b28037006c09a405583e201520d0c2b3089d067e30b854282a30a740a84187804a13d42e381f10a6e0094018811d02fe061c0f8804709ea067c00e80870386049442a419f804a3e040614151853208f40a8417f80f22f9a0becd1f0312317a09bc02d041a308a09ac3ff0223044421b411d8b8e153401284f507be143c3ee813503d23912056c4c5023901c61ef8069015a01c47fa411d898640d2082ca4f1a1103e64fa80f9167a1adc58b40f98d621abc3548b1481c728a40718a27144903d621080f4819727cc3e58b3d0d362c52056c6230d9101f65268db5166e1a84589406b809605047ef4041884e122a012ceb9008200c40128eb919b9009603c8025015a3c6c11c81f701820f9c762804302fe0f64031808d0a9a171c7a5811d01f201ac03e40ad9d7204dc0568031004a04140658cbd176a1184261837f03b6324a09bc025026e00c404680791a262ed402482f6826f00c408281371a26348465e846302b61dfc7388c92826f38446174105804a00c409b81a102de281c75d816f07ce11a442c807902fa067c37081950d9604120d0ceb9019504161168f2b0209032e01281370062308c690819f0986116c370837f0e32324c0be80ca833f3c7461141379d7200c408fce111a25009675c802481ff1c3438586ff0dca3d02079c0450299009601280418062347a012c03118be00c466e80311c22009468983d9011601e42a68bb500820f8c0f381e5030a32f423284c702b2384c07f8c93044204940794041806238440128d130b8e348425e83d908b601041ad82210f1a324a020cd21026e00b41428057001201046498dc90352077c0b98cbd0fc6107438a837d035d0106020825b1ca6103c0da4065865a1c5a012c03119ba00940188c5e804b030c032803102fa02b401c80950db235ec37282e500f238442e3854d023e0f8c7a587e1033e009465e419f8072025436c86e51af61f8426181950072025437086cb17662ebc6898c931c6a0dfc27084dd0766117c22e87470e4a08043a2823105ad047e01c80950db21b940cf80570522047a0cfce551a41047e08f8d12815b00c46114065806205f40618223184600e44f585c7141a025436c86e507d225b40a9829100ae39340568155045a0194264418987a232f20bec209184505d602180a482e71cbc65e413999ba04de103802c823f324c207811e826312d422d89191f15047e690879f192503e6031804501f101961f1846903623b42027c039006e321a018c033009e0194612835b090204943908c61006234a406780f281f3090c14640f3811615341ec83e303ca171c7a5811307e603e452b8493038236cc3168452804b049406680451c22171c2a683990286099471780f308320fcc2f3850d034214b4012819f16a210ec06183e712ee239c09b407d8b8e15340f2817d0c8a192c03e857881ff044c1f98de081f3171c2a6811307e609842bc4065806602440278065039a337a032c0331c22345407f8033023e318436c86e51b0608b4019811f18c22eec2408091009e171c0618031052234a403280f8823f00cc7088d15009e072466f8f1d0dc21c6410480cb808a023403182430b8e15341f38f4b024a372409887c703d6032c2d98ed1017e148c1a7901909921152065c0630f8e1bf4022808d0486171c2a683e71e9602d474480cb023e064c08840cb8072068c022808d00c6171c2a683e71e961bf46e487c703be1c5c0d684d904b2032c2d98ed1017e134c1a781fc8197018c3e38045011a090c05a8e890196047c7c8803508760a0a098c045011a018c121817500c637240b9895e80db018c0f8804700da3fd2082c23b04723a5c082813881bb257c7fa404f8262171c2a6803306da013c06e81f9100e1b6436f86e51b32360c68a81e107aa27b465f824d0ca207ec69440dd80660db4027805d0262325440386d900761b946c181e1197e08b436f8d991c9a055471a84d9015202442e3854d0186062472983b71a5216cc76880dd0d122ec46d38cec81bb11a42ad81d7027d013e09885c70a9a00cc0fc88070dbe3664630808d07ce013c1098d14809f00cc6308481026207e440386df1b321b7437786d91af600dc0488e35081e13640278cdf1ca608bc6948cbf041203720fdc45b03f5)))) (q (q (ReplayFast.packedGroup 6 0x324470f89e3028a32ea04dc02d01362092059c003055101064c580410165042e0018cef1d7233da020cf8b00821daa079c1611c9502ce005898b016611fc1f8876d029205fc67040b38006345a053c0a70cfe02cc6ef81f88167002c0538c2713163e2c3b68c17029205fa053c0031841008e10a840f0495002e05380b300be03cc4c58ebb0066317c0f8810d175e2ecc5da84c300f205f47d584690eda1dac3ba887702921b5437287131f3604c4016821b028a042c0118c9309b6103c1fb811508f6158c52f8191065a002a098c6d706fa0afa086c0331d76130c1f6828302e61dac6e481410dca008a079cebb0066337426f898b051e3eaa059cebb03f1029e75d8003035901fe75d8d2480171b946cf862e800700cc0058003004a3ae4691400b8016029c0fc807f00f2000c0198c5f176a059a03fc00b00fe000c01281fc80ff002c054807f0122030c019807900062ed4128809d19b901fe00581f900663dbc202807f131604c4690407f976a01e424c800280cb00cc69080418a820972005ceb90005001e057818f00160192001c033000e000c6924007806638441bd8003021a001c02081371c06308a020c041000e018c0608dab026a0892003c0330006010403f837b021a130c1f8876d0ed61b6c01c8007016609f465e823d19ba03cc690410d8b7e047c691407f8082000c03f8c2307ae03047d48cdc80ff0104024807f021a03047fe410d8006308a03fc0030082068c031808d0092308c0d380c1114229b44d88f6f01021124223812103d6043202ac1a3027233a2020ce11000600cc69280330006348c01980030082317c26185bf1f0e1db40a48877033a0f5c2df803310ce1de426c87b3040a1fe40c4814500fe33aa020c0330006317c06184c31f0e1dac2df853b000606ac12e80330986015402082051c0630e20d5c4c31f0e1db44a8803303f23bfc66e404189f639ec5be8d810ef210f402b83b7088e205c3d340039c22130c0e980911d7601040d586db1f1a075c7d580030072030c3b681b510ee1bfc0c284c9035e34c46eb8e7904d2101466b8d0100a232ba0e9ce11008234dc75d804103a612bc1358c4283a704cc75d80410986075c1f880c30eda3dbc1188877080a3b9426481af02622afc0a28cd48083010475d898b09860fc43b688770292075c06181851ede10140e984b71a65074e4d884d9039724f40c240418aae01a40fb84af142a140c75d81ab036a130c1f88185039601040ed8d328083130c1f8876d12a23bfc0c284c90ee61ef40a480790a7601041da859903ea3384016822d08c2025c49e88051982081426c81d284633dbc4d8806904621464421843d132106d650a8f6900d2148428c81b510850a3e3b681490acd0a3625e84c718f1008e01180571cca156a143c763050d0a2e2ea8d5e850f116c38489dc850b404c0c2428380663834649427f98ce314c1308c5884f708240ca8d851eb1081e1038d7684eb3d6c0008f2484e30b3442941f78c4607da135c18504d33ef42e08040839730ac0208c2680b7072c02d40bd8dca0584740825c816314ec119820b032a350400680b0816f151c6c48a43045a0b3405b80bd00463d820e5c6570b86072a130c4610a8e3df410386cb075e1ce2083c5bf020d097622d8df884af0adc6a2424d9d5204fa0f6c89501c1042e13481ed111a0d1c7c9810b0541092e32f84df1d92092c3ab83b31d99092e7968ec881e7018c0b78f8301e60b045814243867a0d0470e40e587ca018c04683d901823a9c76188cf1c3e028c11f88e1128a0754072414f88d2053a11ec0331f1a324a11dc8870db22682118c5210a4e21041db8778845f0edc420422988c2366c78e422187563bca109c03318bd08061d58fff1fdd01b60368af681eb09b407a41fd8066348a0fdc427074106a638081a880b712e422d8f7f00b61e2429d8df880b7058422d8f7f0f121e4c37287631bf21c4c72a8f9b015e123c29f818f00b63c4419d835480df01bc3a6825c83b712f470190290396157c0ed41f98066308a0ebcda900d2075a0fbc621074d07d64d682928223115c088845483d31b9c05741e18a823b8a088c3f90221076e0038bbc83af075c7b6843d0ef20edc1d141d79fca0edc0248b1f071d073e22d84b91ee5071602e84a0820b0c7c08241c1845a150467c410d821a134403a41bb844e2bd20dac43d0fe105fe26f856682bf010c5aa407d9d7234ca018c0311a52131c0af8031004a132469985c1035e01f469985c1098e0f640d7822106b6330468b8c9708c21e320afc0311a5200940188d331a2e404c613407d828a2afa018c4bf00620094264807d1a120d5c1b1865b162e38dc58c86751a5901f625f80311a2a057c1ec835b044201f464a415f806234540bf9007184904760dd833f127103e63aa868b0c960792033cd8b085900c603384bb004a1324018815f035e0b940da867516760474348869312e21a2c71b80f8836b06cc61541af86c60ae458940f986a60d3c586863101f206d456c415f8976057c0d7867516760474348869312e21a2c71b8329069e2c343188b3901f22b6417581b582b6060416b803314a61d1422184490f022cc43688b2e835f12ec6158c6702c20fc43ba81af0e26203c016415f8976346c33a8b3b1f7e165457d40318992019c25d80250b82057c0468c2b07b2) (q (ReplayFast.packedGroup 6 0x1b046d08f1e824706740198123005a197c107836706c60ae442f419f88c205646f24123843602f402e8e9d00b60514207848103e2154c09181551d8e1b9c43b8a1c833b00cc0c8d03100ed0626288809e830f1bbc72b417f80960334121814112fd00a60848541005105f6763806082e703cc727806e820b051401640299dae1b9c72c401b8052006a001c003020905ae00182a6809f000c0274163800609e2077c00301dd057e001824682af000c2f240e9800603a209cc0031aad04de0018b8a826b000c5fa4133800630fa098c0031879047e0018bf08237000c5f7411580062fa2086c00316f1042e0018be48213000c60941078006310207cc00317ed03ce0018d5081e3000c6a940df800632a2068c0031a55032e0018d148193000c69640bd80062eea05bc003187502ce0018d54814f000c5ef409b8006329a040c003195501fe0018c0880fb000c5bd40798006325203bc0031a5101ce0018c5480df000c667406980063342032c003199901860018cca80b7000c65f40558006353a020c003194900f60018c368067000c68f403180062faa013c00319bd00660018cfa802f000c5cc401580063092003cc610007006400b803b000e01841b58033002a000c01285571a4a3c742618f691d761b6436f86e3084e34cc3b18d990db6116c2d28e7f0916375c34085f502c61a5c203819f036d008606185e2803300540018007004a005c61580c10e4203940c38c9b1d6a34ca00ac003002a001c0128c66802f01dc001c019050a005c00c8003174e2eac0198d131ed23aec2138d17004200e401b8cdb03923242010c45b003200cc26186db01263bd42d286d90dbe0eb43b182871b321d7c245837106de375c33c85f50f29005e00b8019004208240648f588043006404880c30042377c00a8c58804300cc00a8c5e8033008475d801902be01a40038015004a005c63185d50f12394c625835b0e0206a413f802c8043001c00c83d90086005403c802500fa01946d68ffd040a00b401080630e4222840728081014607cc0f58115004e00c46498c8316ea116c4bb81bd0e4e02da018c0070032005403e8dad07b2010c7fe802d00421c8401280e500c6020408a80271142077c03282050a8e0a2c0038003023e336c3e7825b007a06542c140278006345c6908c9719c20eac0ab4021800e0064021801500fa3ff401683d91b5a009400b8c5f04fe3eb46258221030900660fc8ebb003209ac6134019802a2ffa00bc041002b001c01280a9004e005400b80910066030c6ef8d24802f00540138047000e009427a81f11856061404583d91c76087c2638017037e00cc26d8d25024220244958073203e03e41d18f190882032a00ac027008e068c0548007004a13d40f882410032024406181cd1b022df455d801d00423d8c00a821d05723a4442a89fb142617a451282351b5d006601381f1000e13d40238025003200c41ec8e3b043e06fc00b825909b61c040c28115024220242638073203e015475d8f19099203e406540558066001c08f8c931f7a103c06f40318066009c05480c31bbe308a013c003000e009c2dd80550062061202ac05b0266009e013806f00aa009c03780770066001c0128d251a6630ac03483d11f56010c662876d014a21dc0d48e53193501de00380250006346a037c02700b700cc003802500fd01560038025036234ca013c0a90006009c04880c300aa178c53786da80ab009c01980032022344a013c4c307e21dac37280f3004e015426183f10ed6016c021876d0e46001c1e88cc1014a05da02dc0bd184d015601980071d76308c0c480431f56029402a40278066337475d802680ab1db43918054804f33847a980f319c1002e0a380431dd60334234834702d6402c51140078016017c0038c650066348c75d8d31097a058475c8d370266164c1f8400b800e000c68c40078016009c01d805f000e016c75c8ebb00ee0a34814405b8076268437087ff006636e46384027800e002c00180271d76010403781db1a2d01060018c5c800f002c05480910082001c0618dde800f0104005805b1d72026c6ba82171dfe137c5e586d90dbe254437287110eda3e6c8018ebb0236356c5fc8161000e1cea04dc0410016016c75c8ebb04223d644a8876d2006340c0688f8680b7010400580030136016c75c80a71dfe25443b6900301663e1c6a640b3800612f46a440a78066000c679810b097a16fc13a409b9d76010202dc00b0122000c17840418016000c0198d130422093c7ac4027801600cc00185410422095a005c05b0016262c053800301e2010475c815f18ba319c0138f8a8083016c005800301e201040f8898b014e22842a0800318ba317c1b583ab07d501f6060821280cb0424109405b8082002c4c580a70066026c26183f10eda1dac43b80b300fa019475c8bcf17963b0402d8e53076e00b44f88c9a80cb002c4c584c307e201943b540b389860fc43b586e501e6130c1f887730f7a00cc69083d11982041c1198d0b1bce2c24281822e80fb01f4690409b8066002c4c580031a2e344c0b08f8b1d721dac7fb8d1a80830104005898b014e000c26180f10166026c1b5805f0402317c22d8eb90526319a04dc00318ba057c22d8d1306da026c68d8f1b09de070204dc0030a76026c001815f1a260db40608bad00f2010c0f186fd076e) (ReplayFast.packedGroup 6 0x57c7904005800a1b9c75d8028800b08cc02a853b00161c8c002848708d2012c775829f019a05040b88253059a080c0ff8193041e0534016826509d2005c4cd400580f2002c02a814904661c8c24380590dda14ec02e802d0cbe19f4107856b0b7a3afc0ff8a4509b2001400780130326065c0cc82d3059e359c22e801900c20964026406181c2036c2078411022e04640538982809b013475e405d801601540a482330e46121c02c86d50dda14ec234800100ba08140138145009a02840308203059a04f409d802f01a613e4065840f07ee2a0426c810080c30134002800f0326032c20781ed07ed017600580a9028a01540a482330e46121c0008d870032086c1208a6880b314ec1eb89b109b201642b5865f005a2c240134059840a083c08287f880ab0344022c0450016007c75d80551c76151c11980cb00660dac75780530dce016c43b8175028200b403c840f00af28140c240559d76007c2a382330016032c013803306d63abc02986e700b61c8c0ba817680a7056476b81e8808b37fc005402b80b63a7403c400b8016005200fc0010191002e00f802b06f6002c0648637004d00ae015817900f100c610880d0803f032c00f807701520244061802b00f20124092841f04be36fc067808719da0d743f880f707760ef429480e7060a0c6c22b84530c46125c32784f6803f02a404880c3005601e4065816103720a440138057003d00ae00080c90056201c36c86e5006100f675d8064806302a475d807702be365a015c8070db21b94014c0a90066057c6c140238dc606f2010c4f514b100060108001004a002c06880271dfe085c36f8d9900520612010c001012202a4061800b090202f404e40018002002c75d802102ae00f401884988043008400580490046002c6dd805d008a00ac81e810c808b04dc74e807c8057002c04584eb0001008e02e836d0046008600a800100160f5c05e8481004100a6262865701b23aca011c025005204c2010c049011e079c1c581130de50006000802501e2008c005802b012202a4022806501d6008402a4045883e1fc426c815d005a02b410c40018056008c0228001004a01bc075805901e50006005816101ae0dec25c846b00b2014c36c870b0f12024c0c5818f07de0004157865d00c1014e37287e302f90116005802b083e1fc4092802300a603340ae80f7005a039c6e480571caa1be4373402b9d72008c015809b100e1b6437280551b0608b402e8f9b0dbe36643ad86e1004a03c40058045080a048a022c36d0ffe00dc01280f10236047c02487f1071613641db83bd1006084411d85410b76117422f856b0b661974281839f099e10aa015c02500b200ac06f81c501e500ae015804480b3002c024846b080a0e2c1db84f30741011623584b908b605840208115021600dc40384a1082210247ba86d9001a0164329876313ba39fc29e806680570584048802500ba00ac25080ee8047002c0118dbb004602dc022810901ae12e422d816100160dec3f180ff018a06243c4818f0dfe3b941f782af0d9e17d4004806185fa3e62022c0250262002c0ae802d1efe21dc0c440239d72002c0228f6f080a038c0b180231d42002402e8e9500c1008e04d805500460192071c00b1ede101401280d1099202b401280e3005a0d9c0d440e3828a21e40968076808b00f41b680b708b600940c88130803b1bac0ce400b9d7203d4005801d008a0f8c00e800b01ea011404880a90186009409281cd123e2d4417085210a4e14ac1ed80f9022614ac2938521019e120426b80e314b6068207cc0250b3e1684575822713fe27a45048a11141e282c3c7826711d9038e08980cf004a12040f284d715060924249845308423d7c2f380e301f1011604880a901860114092891f16a20b8429581a681eb009406581110016024405480c3003a0f6c09a80f504562e441b182b9140503d609a803b012202a406180f5035a05ca07ac2e5019e035c0a18469068e079c11b8aeb044e054444c8a0d01ea18b41368127141e28041b287cd0d6e280a09ac03b019e05fc09a8bf3035605ca0bfc0cf090202f401981ab02fd0446005801d0196024405480c3015a13240198815008a049448f8b51022228b42948523146e28d41be843b146505e604881cc81eb033c0a180f503dd002e065802502f20054068800b086606b6019817f80b606145808e9f1ef1002e00e80d108d203340a0813d015208dc02581251c5e05fc05e800a82ff05fc016840b0cbe0ae455141ab835607ba0d0c959034106ae210805106ce09ba0cec36b194505e6012819d02f203420d3c4c9022105e603b81a702f200b47bf851500b505e60d384b9003a051c05481790992367402d41a781a201dc00e81a5080a02b40d341a985720d8c32f8b16834f0dac096c45b0259067605b845b02620dac0c8cd670313058437387971d8e39fc0fd803c803b009400e412d830a195c0f04023818e0564096401d819601e40118eb901a200cc40386d90dca3b1c0aa8d83090208b402e84a10076393c03b805b100e1b7c6cc80910cfe00740f8840f1d661cb400c401d87c611a442c80871762007409481210ab604fc0c482a105b2054a091ceb30165008e00a80d100f23ae40198123032200b401180268323064402e803f06d6009c26f8489041606541fb805b0eae1d3c23481450d96))) (q (q (ReplayFast.packedGroup 6 0x32c007804707760e1c09f813b005e07c42cb4001802a011c002800b001e10140468063000600b427f821d0196003400984e9000200441db83bb005e066c27284d9002e05b41394017848a018c004823f02d202fa009c01509fe032c00784051e3a1b7c6cc8dd700263aec01e80ad0451004e27f80cb002a002c007840509ca1364001802d043a011c002808d00c60084044801a801b003c2e785d9039a1092005c00b000a009424180bd02ce0052005c00f000a009402f80cb083e101403c80d1100e2b4436f40038006009c00581c90009002e00180270026005c023800500c60b940068153003e032c02f802500020edc05c800b1b45007e17284ff0fbd005e1028017003e36ac0654013800a03040098017841a0052009c005018200540078405012e1b7c6cc80568007000c00b81a305ca004c1114017800a003c20f80cb00be040c01280068007001400b80c105ca054c00181a304460b940d1800f04ee29ac12d8078802f0b9400b81a3003e032c12a8daa803f00141bd805f07b2000200ec0051ea23d9415d80ca802f000c0d182e5002e054c11189ea802f1bf4002400384120052000c0050196000400180171d4e01e41458076802f032c03c840f002e00747fd8076803b032c0018079002e0a2c05b40178002000c03c808f07ca11a40f280170db2007200bcd9f002e00764038014802f032c00b805e803707c40ee84da802f005436e875307ee13642c2816f1d5a14e4581822d04f6153c0b78b0313820a6c031800f0a720f942348859002e02ac301900f0a663f140744017845a0b345ca81ff040a03b401340038196032400b80048003032c00180050002005c0404001881e000402f80250146006c0994001800201a400bc02500bd000e02d858501960014001805f080a028c00b84b91bae056c3c98e130dc63c7403f4017800a032c02f80a308c2005c03f809b1e3a3aec37181bd0081005e06585850006101400b801b807e118478e80198efe3cfc36e8183030d005e065800500be028c00a4011806a0ff427c4001800201ca007c0050006009402f80108007003c0018017000f001403180cb002a032401d82090a8e026437086d90d9617541408077045a0f9405f8155134a001a00bc00f0006032c00a80c9002e207402d4017800a03242a3800f002a000c065803b06d6018c0958017005a083432c809900ee001c37080fb029e1b2c13840178256001400180cb00be0324013800f002a02f42408063043a014403c828b00ee001c07d8469053638d426c800900420d1409f400f801a009c002800f0192004402f81b3005a039403b82610516016c0d2807880271c8400240118006032a007c003000a009402f80ca801b12140024009838e03b413181be800739ec0014007800a01dc0b7805a8007012400380031ede1fc41c58589076e0ef40028aeb09b2002400a80270072025437087ff0192072c068400b80c60d2c05a88e10105002603d804900c6399c05a80bb0016020a001c007069e187c004800500f6257c00280070c3e01ec024838b076e078c05a8f6f0b12089c1dd87f1069e002403188431b923a5c0948ddb000605ec00684c9089a0d3c3488071021d00365758227069e146c7808751013e0c9c017802d02a60632001c34f000a05bc24e84a31c36052c22687510005001e002804900c600347b787f109b20e2c2c483b7077602fc007800703a2076442180130952110c0084013800a0034024838b001e018c1db80bf1ede1fc426c8589000e074442181d9089600462e48534800f00141db8063017e2bac11383bb176e08fc1a68a39096210fc22085c91086077c008800715ce29240c08ad2802300643b48106800f2bac113875915d6089c0368006801f00140318049001a0e2c1db80bf1ede1624575822700220a542e4811d0d22003a008c00500c60124006838b076e02fc7b7858915d6089c5db823f069a1724007c185099202b45798adf0d4a2bba006c7f1000a385c012822715d6018c4e3823909a20014031808d009200d400689c704723ec4004807b071602141dd87dd001e38c406e400f800a018c1f389c71f6214942d587fd1b1a12b400d80ad159e2bcc5788adf0d4202ca006c00500c6271c11c83e71f62002403d804907160e3c1de81f30542002e2938f4a8013001403187f10242210c294903b024210d4229400795d606ea002c0070003002c000801f0152057c00280d100aa0d6c03b802d001a016c0b58165001235e2006c00500aa01dc068801f000205040358e3b040a18a40134005801a003c0028076801f000400f8547001a0504066845b0022058401680b1004e04947d9400d803e151c054815f001a016a000c013004e003c2ab805500ee0584000802d040e007a009c00f0aae015403b8161003e02a427f815f0196151c00e80ae801f007c03c80d10a76004c007805a8027000401680d1003e14ec00b80119efe09743c4400d80a600340088e6e801f067c0068e9c8003007c03c8001002605140074013804e1054065836b003e38ec068853b0152067c02d815f000a01dc0ce86eb1b2d0016002801e8003007c00080a90086004c0a280a502be09040688541032a082c42d8d4108b6005e0028076802701e400f800f80b611840638e8b0e0e003c0688661001a00aa007c05b00f2007c054804500ee) (ReplayFast.packedGroup 3 0x1dc0198dd70f1204bc0644009802a0004007840500b6009c23080390012107c03c8019100d00260058001000f001c0134001801e1014002800100be032c20f8009001a016c03c8b7100ed0036004801500160014000805f0196003c20f8ebb001a037c09c80f300de201c2308022801b002c06480050002017c0658ebb00120054007841f080a14ec019805b00f20db423080fd006e13f40c18f3e801302f400a800b000a000402f80cb001e1014001802d006200340e784fb0ef20eec03b8047048a018c0b780fb053608fc470800903aa165c0e1830302750036002800100be032c6ae800502da000c01682d900be)) (q (ReplayFast.packedGroup 2 0x7ac268812101aa01d2000c00b000a018c007800900020f940b7846901f6001c00688e1201e11a4144824c801b11a40b783e500c63f148074007888e10f476c4001802a00040078405000a001c02f8aeb0196107c027809900ee1b7c6cc8dd6800f000400580070012002c0078405000a01ec05e8b4d07c2) (ReplayFast.packedGroup 1 0x1802d000a003c031808d000203040d9801d00be051c0a280cb082e219c4d88d691142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25666 : (runProg 6 (evenMask 217) (s25666,get4 s25666 0) p25666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h24 h38 h39 h46 h52 h68 h80 h85 h88 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3992 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4800 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2109 121),Z6891,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R u68 Z189 68) u100 100),(R Z4172 u14 14),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R u27 Z1369 27),(R Z5106 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2389,Z7178,Z2389,Z2389⟩,Z3236⟩,⟨⟨(R u27 Z531 27),Z4416,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1530,Z5601,Z1530,Z1530⟩,⟨Z2592,Z7564,Z2592,Z2592⟩,Z3445⟩,⟨⟨(R u16 Z783 16),Z4600,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1734 u38 38),(R (R Z6246 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2804,Z3719⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4038 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z4842 u8 8),Z1141,Z1141⟩,⟨(R u108 Z2159 108),(R (R Z6972 u24 24) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z294,Z4238,Z294,Z294⟩,⟨(R u91 Z1393 91),(R Z5137 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,Z7254,Z2424,Z2424⟩,Z3271⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4468,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1548,(R Z5760 u100 100),Z1548,Z1548⟩,⟨(R u116 Z2680 116),(R (R Z7655 u24 24) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3517⟩,⟨⟨(R Z878 u85 85),Z4646,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1812 u100 100),(R (R Z6450 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2836,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4901 u8 8),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2256 108),(R (R Z7015 u104 104) u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u68 Z380 68),Z4300,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u91 Z1425 91),(R Z5176 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2449 46),(R (R Z7338 u24 24) u88 88),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3317⟩,⟨⟨Z702,Z4518,Z702,Z702⟩,⟨(R u91 Z1585 91),Z5852,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7736,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3589⟩,⟨⟨Z932,Z4682,Z932,Z932⟩,⟨(R u101 Z1894 101),(R (R Z6476 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2867,Z3827⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4140 u14 14),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1331,(R Z5074 u14 14),Z1331,Z1331⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3180⟩,⟨⟨(R Z484 u14 14),Z4358,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1498 u85 85),Z5460,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2561,(R (R Z7507 u24 24) u88 88),Z2561,Z2561⟩,Z3378⟩,⟨⟨(R u16 Z733 16),Z4552,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6123 u24 24) u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2766,Z3661⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4724,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1997 101),Z6560,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2942 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4006 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1101 21),(R Z4807 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u46 Z2124 46),(R Z6909 u104 104),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R u68 Z193 68) u100 100),(R Z4180 u14 14),(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u91 Z1380 91),(R Z5114 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z7210,Z2401,Z2401⟩,Z3257⟩,⟨⟨(R u91 Z546 91),(R Z4432 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1536,Z5656,Z1536,Z1536⟩,⟨(R Z2618 u52 52),(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3463⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4608,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1759 u100 100),Z6257,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2810,Z3742⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4046 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4858 u8 8),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2181,(R (R Z6979 u24 24) u88 88),Z2181,Z2181⟩,(R Z3074 u52 52)⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R u27 Z1397 27),(R (R Z5154 u14 14) u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,(R Z7269 u104 104),Z2430,Z2430⟩,Z3275⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4480,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1553,(R Z5782 u100 100),Z1553,Z1553⟩,⟨(R u116 Z2688 116),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3539⟩,⟨⟨Z898,Z4656,Z898,Z898⟩,⟨Z1817,(R (R Z6454 u24 24) u88 88),Z1817,Z1817⟩,Z2840,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4116,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4965,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2265 108),Z7039,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z415 1),Z4316,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1429 91),(R Z5185 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z7360,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,Z3323⟩,⟨⟨(R Z718 u80 80),Z4526,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1592 91),Z6048,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7762 u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3614⟩,⟨⟨Z936,Z4692,Z936,Z936⟩,⟨(R u101 Z1898 101),(R (R Z6484 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R (R Z2909 u88 88) u104 104) u128 128),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4148 u14 14),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1350,(R Z5088 u14 14),Z1350,Z1350⟩,⟨(R u101 Z2317 101),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3206 u128 128)⟩,⟨⟨Z497,Z4368,Z497,Z497⟩,⟨Z1502,(R Z5472 u100 100),Z1502,Z1502⟩,⟨(R u116 Z2568 116),Z7512,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3386⟩,⟨⟨Z761,(R Z4568 u100 100),Z761,Z761⟩,⟨Z1659,Z6177,Z1659,Z1659⟩,(R Z2777 u38 38),Z3670⟩,⟨⟨(R u116 Z1019 116),(R Z4736 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2028,(R Z6571 u104 104),Z2028,Z2028⟩,Z2946,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4016 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1105 21),(R Z4812 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u46 Z2136 46),Z6922,(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u121 Z2982 121)⟩,⟨⟨Z247,Z4192,Z247,Z247⟩,⟨(R u91 Z1384 91),(R (R Z5128 u14 14) u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2407 u39 39),(R (R Z7228 u24 24) u88 88),(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u91 Z558 91),Z4448,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1540,(R Z5715 u100 100),Z1540,Z1540⟩,⟨(R u116 Z2627 116),(R (R (R Z7642 u24 24) u88 88) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3472⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4618,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1763,(R (R Z6354 u24 24) u88 88),Z1763,Z1763⟩,Z2819,Z3747⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1162 21),(R (R Z4865 u8 8) u100 100),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2197 108),Z6996,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3105⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4268,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u27 Z1401 27),(R Z5159 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,(R (R Z7308 u24 24) u88 88),Z2434,Z2434⟩,Z3279⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4498,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u27 Z1560 27),Z5819,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7679 u24 24) u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3568⟩,⟨⟨Z908,Z4662,Z908,Z908⟩,⟨(R u37 Z1883 37),(R (R Z6458 u24 24) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2854,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4128 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5020 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2272 108),Z7054,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3158⟩,⟨⟨(R u65 Z443 65),Z4328,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1455 21),Z5215,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),(R Z7375 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3337⟩,⟨⟨(R Z722 u110 110),Z4534,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1606,(R (R Z6056 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u101 Z2734 101),(R Z7773 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩,⟨⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),(R (R Z6488 u24 24) u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2931 121),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z5093 u14 14),Z1355,Z1355⟩,⟨(R u46 Z2341 46),(R Z7144 u128 128),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z506,(R Z4384 u100 100),Z506,Z506⟩,⟨Z1509,Z5491,Z1509,Z1509⟩,⟨(R u116 Z2578 116),(R Z7523 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3417⟩,⟨⟨Z766,(R Z4578 u100 100),Z766,Z766⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6186 u24 24) u88 88),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2792,Z3692⟩,⟨⟨(R u116 (R u68 Z1031 68) 116),(R (R Z4761 u8 8) u14 14),(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6611 u104 104),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u57 Z2950 57),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R (R Z4828 u8 8) u100 100),Z1115,Z1115⟩,⟨(R u108 Z2147 108),Z6949,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z4218,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u91 Z1389 91),(R Z5132 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R (R Z7235 u24 24) u88 88),Z2415,Z2415⟩,Z3267⟩,⟨⟨(R u16 Z577 16),Z4458,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1544,Z5737,Z1544,Z1544⟩,⟨(R u116 Z2674 116),(R (R Z7649 u24 24) u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3495⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4636,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1786 u39 39),(R Z6372 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2829 u39 39),Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4084 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R Z4884 u8 8),Z1193,Z1193⟩,⟨(R u108 Z2250 108),Z7004,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z348,Z4284,Z348,Z348⟩,⟨(R u91 Z1421 91),(R Z5170 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u16 Z2439 16) 46),(R (R Z7332 u24 24) u88 88),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3283⟩,⟨⟨Z666,Z4510,Z666,Z666⟩,⟨(R u27 Z1570 27),Z5848,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,(R (R (R Z7686 u24 24) u88 88) u128 128),Z2700,Z2700⟩,Z3575⟩,⟨⟨Z924,Z4672,Z924,Z924⟩,⟨(R u101 Z1890 101),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2858,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4134 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R Z5066 u14 14),Z1307,Z1307⟩,⟨Z2276,(R (R Z7083 u24 24) u88 88),Z2276,Z2276⟩,Z3173⟩,⟨⟨Z475,Z4344,Z475,Z475⟩,⟨Z1476,Z5294,Z1476,Z1476⟩,⟨Z2541,(R (R Z7501 u24 24) u88 88),Z2541,Z2541⟩,Z3372⟩,⟨⟨(R u16 Z726 16),Z4542,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1625 16),Z6113,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2755,Z7846,Z2755,Z2755⟩,Z3641⟩,⟨⟨(R u91 Z980 91),Z4712,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1941 101),(R (R (R Z6492 u24 24) u88 88) u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2937 121),Z3863⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4163 u14 14),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u27 Z1362 27),(R Z5099 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),(R Z7166 u128 128),(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,Z3225⟩,⟨⟨Z510,Z4402,Z510,Z510⟩,⟨Z1518,(R Z5550 u100 100),Z1518,Z1518⟩,⟨(R u116 Z2582 116),(R Z7543 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3433⟩,⟨⟨(R Z772 u80 80),(R Z4588 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6202 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2800,Z3708⟩,⟨⟨(R u21 Z1057 21),(R Z4777 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2093 121),(R Z6711 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2954 57),(R Z3982 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3994 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4802 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2112,Z6898,Z2112,Z2112⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R u68 Z190 68) u100 100),(R Z4174 u14 14),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u27 Z1377 27),(R Z5109 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,(R (R Z7203 u24 24) u88 88),Z2392,Z2392⟩,Z3237⟩,⟨⟨Z534,Z4420,Z534,Z534⟩,⟨Z1531,Z5606,Z1531,Z1531⟩,⟨Z2594,(R Z7566 u128 128),Z2594,Z2594⟩,Z3446⟩,⟨⟨(R u16 Z784 16),Z4602,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1735 u38 38),(R (R Z6247 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2805,Z3721⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4040 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4852 u8 8),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2163,(R (R Z6973 u24 24) u88 88),Z2163,Z2163⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z295,Z4240,Z295,Z295⟩,⟨Z1394,(R Z5146 u14 14),Z1394,Z1394⟩,⟨Z2427,Z7255,Z2427,Z2427⟩,Z3272⟩,⟨⟨(R u68 Z605 68),Z4470,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1550,(R Z5767 u100 100),Z1550,Z1550⟩,⟨(R u116 Z2682 116),(R (R Z7657 u24 24) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3519⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨(R Z1813 u100 100),(R (R Z6451 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2837,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4106,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4902 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2259 108),Z7028,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4304,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1426 91),(R Z5177 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R u16 Z2450 16) 46),(R (R Z7340 u24 24) u88 88),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,Z3319⟩,⟨⟨Z703,Z4520,Z703,Z703⟩,⟨(R u91 Z1586 91),Z5870,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2712 37),Z7739,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3591⟩,⟨⟨Z933,Z4684,Z933,Z933⟩,⟨(R u101 Z1895 101),(R (R Z6481 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2873,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4142 u14 14),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1344,(R Z5076 u14 14),Z1344,Z1344⟩,⟨(R u37 Z2291 37),(R (R Z7113 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨(R Z485 u14 14),Z4360,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1499 u85 85),Z5461,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2562 u52 52),(R (R Z7509 u24 24) u88 88),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3380⟩,⟨⟨(R u16 Z734 16),(R Z4556 u100 100),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6124 u24 24) u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2771,Z3663⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4726,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1998 101),Z6564,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2943 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4008 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1102 21),(R Z4808 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2126,Z6914,Z2126,Z2126⟩,(R u121 Z2979 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4184 u14 14),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1381 91),(R Z5115 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2403 u39 39),Z7212,(R Z2403 u39 39),(R Z2403 u39 39)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u91 Z550 91),Z4436,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1537,(R Z5671 u100 100),Z1537,Z1537⟩,⟨(R Z2619 u52 52),(R (R Z7638 u24 24) u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3469⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4610,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1760 u100 100),(R Z6264 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2811,Z3743⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4048 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R (R Z4859 u8 8) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2193 u44 44),(R (R Z6980 u24 24) u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4256,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1398 27),(R (R Z5155 u14 14) u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,(R Z7270 u104 104),Z2431,Z2431⟩,Z3276⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨(R u27 Z1554 27),(R Z5785 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2691 116),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3563⟩,⟨⟨Z901,Z4658,Z901,Z901⟩,⟨Z1819,(R (R Z6455 u24 24) u88 88),Z1819,Z1819⟩,Z2841,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4118,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4979,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2268 108),(R (R Z7041 u24 24) u88 88),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1430 91),(R Z5190 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R Z7362 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3326⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4528,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1596 91),(R (R Z6053 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7766,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3616⟩,⟨⟨(R u27 Z941 27),Z4696,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R (R Z6485 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2916 57),Z3839⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4150 u14 14) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1351,(R Z5089 u14 14),Z1351,Z1351⟩,⟨(R u101 Z2322 101),(R Z7129 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z498,Z4372,Z498,Z498⟩,⟨Z1504,Z5481,Z1504,Z1504⟩,⟨(R u116 Z2570 116),Z7513,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3390⟩,⟨⟨Z763,(R Z4572 u100 100),Z763,Z763⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6179,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2778 u38 38),Z3689⟩,⟨⟨(R u116 (R u68 Z1025 68) 116),(R (R Z4753 u8 8) u14 14),(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R (R Z2032 u38 38) u39 39),(R Z6572 u104 104),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u57 Z2947 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R Z4815 u8 8),Z1112,Z1112⟩,⟨Z2137,(R Z6924 u104 104),Z2137,Z2137⟩,Z2998⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4202,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5129 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,(R (R Z7229 u24 24) u88 88),Z2409,Z2409⟩,Z3263⟩,⟨⟨Z560,Z4450,Z560,Z560⟩,⟨Z1541,Z5734,Z1541,Z1541⟩,⟨(R u116 Z2630 116),(R (R Z7643 u24 24) u88 88),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3475⟩,⟨⟨Z830,Z4620,Z830,Z830⟩,⟨Z1765,(R (R Z6356 u24 24) u88 88),Z1765,Z1765⟩,Z2821,Z3749⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1164 21),(R Z4869 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2201 108),Z6998,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z331,Z4272,Z331,Z331⟩,⟨(R u27 Z1402 27),(R Z5162 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z7310,Z2435,Z2435⟩,Z3280⟩,⟨⟨Z647,Z4500,Z647,Z647⟩,⟨(R u27 Z1564 27),Z5829,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7680 u24 24) u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3569⟩,⟨⟨Z918,Z4664,Z918,Z918⟩,⟨(R u37 Z1885 37),(R (R Z6459 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2855,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5038,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z7056 u24 24) u88 88),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u65 Z450 65),(R Z4332 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1456 21),Z5221,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2529 121),(R (R Z7376 u104 104) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3340⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4536,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u16 Z1616 16),Z6064,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u101 Z2738 101),(R Z7809 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩,⟨⟨(R u91 Z971 91),Z4706,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1904 101),(R (R (R Z6489 u24 24) u88 88) u128 128),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2932 121),Z3859⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4158 u14 14),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1356,(R Z5095 u14 14),Z1356,Z1356⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7147 u104 104),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3211⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨Z1511,Z5493,Z1511,Z1511⟩,⟨(R u116 Z2579 116),Z7526,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3420⟩,⟨⟨Z768,(R Z4580 u100 100),Z768,Z768⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6187 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2794,Z3694⟩,⟨⟨(R u116 (R u68 Z1035 68) 116),(R (R Z4762 u8 8) u14 14),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨Z2064,(R Z6618 u104 104),Z2064,Z2064⟩,(R u57 Z2951 57),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R Z4829 u8 8),Z1138,Z1138⟩,⟨Z2152,Z6954,Z2152,Z2152⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z285,Z4220,Z285,Z285⟩,⟨(R u91 Z1390 91),(R Z5133 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2416,(R (R Z7236 u24 24) u88 88),Z2416,Z2416⟩,Z3268⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4460,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1545,Z5747,Z1545,Z1545⟩,⟨(R u116 Z2675 116),(R (R Z7650 u24 24) u88 88),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3508⟩,⟨⟨(R u65 Z859 65),Z4638,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1787 u39 39),Z6393,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2830 u39 39),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,(R Z4885 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2252 108),(R Z7011 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z349,Z4288,Z349,Z349⟩,⟨(R u91 Z1422 91),(R Z5171 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R (R Z7333 u24 24) u88 88),Z2443,Z2443⟩,Z3284⟩,⟨⟨Z668,Z4512,Z668,Z668⟩,⟨(R u27 Z1571 27),Z5849,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),(R (R (R Z7687 u24 24) u88 88) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3577⟩,⟨⟨Z929,Z4676,Z929,Z929⟩,⟨(R u101 Z1891 101),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2859,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4135 u14 14),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1324,(R Z5071 u14 14),Z1324,Z1324⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7107 u24 24) u88 88),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u46 Z3174 46)⟩,⟨⟨(R Z480 u14 14),Z4348,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1483,(R Z5381 u100 100),Z1483,Z1483⟩,⟨Z2547,(R (R Z7502 u24 24) u88 88),Z2547,Z2547⟩,Z3373⟩,⟨⟨(R u16 Z728 16),Z4544,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1628 u24 24),Z6115,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2758,(R Z7848 u128 128),Z2758,Z2758⟩,Z3642⟩,⟨⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1957 u104 104) u110 110),Z6536,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R u121 Z2939 121),Z3864⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z4164 u14 14),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u27 Z1364 27),(R Z5100 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z7170,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,Z3232⟩,⟨⟨Z511,Z4404,Z511,Z511⟩,⟨Z1527,Z5568,Z1527,Z1527⟩,⟨(R u116 Z2583 116),(R (R Z7545 u104 104) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3437⟩,⟨⟨(R Z773 u80 80),Z4592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R Z6204 u104 104),Z1712,Z1712⟩,Z2801,Z3713⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4788 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z6884,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2955 57),(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,(R (R Z4803 u8 8) u100 100),Z1095,Z1095⟩,⟨Z2117,Z6903,Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R u68 Z191 68) u100 100),(R Z4176 u14 14),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u91 Z1378 91),(R Z5112 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2394,Z7205,Z2394,Z2394⟩,Z3251⟩,⟨⟨(R u91 Z541 91),Z4426,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1532,(R Z5616 u100 100),Z1532,Z1532⟩,⟨(R Z2615 u52 52),(R (R Z7633 u24 24) u88 88),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3447⟩,⟨⟨(R u16 Z787 16),Z4604,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1737 u38 38),(R (R Z6248 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2806,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4042 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4856 u8 8),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2168 u110 110),(R (R (R Z6974 u24 24) u88 88) u104 104),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3052⟩,⟨⟨Z296,Z4244,Z296,Z296⟩,⟨(R u27 Z1395 27),(R (R Z5148 u14 14) u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2428,(R Z7257 u104 104),Z2428,Z2428⟩,Z3273⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4472,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1551,(R Z5773 u100 100),Z1551,Z1551⟩,⟨(R u116 Z2684 116),(R (R Z7658 u24 24) u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3524⟩,⟨⟨Z894,Z4650,Z894,Z894⟩,⟨(R Z1814 u100 100),(R (R Z6452 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2838,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4108,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1199 u88 88),(R Z4903 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2261 108),Z7034,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨(R u91 Z1427 91),(R Z5180 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R u16 Z2451 16) 46),(R (R Z7341 u24 24) u88 88),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3321⟩,⟨⟨Z705,Z4522,Z705,Z705⟩,⟨(R u91 Z1590 91),Z6045,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2714 37),(R Z7740 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3593⟩,⟨⟨Z934,Z4688,Z934,Z934⟩,⟨(R u101 Z1896 101),(R (R Z6482 u24 24) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2881 u24 24) u52 52),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4144 u14 14),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1345,(R Z5082 u14 14),Z1345,Z1345⟩,⟨(R u101 Z2313 101),(R (R Z7115 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨Z486,Z4364,Z486,Z486⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨(R Z2563 u52 52),(R (R Z7510 u24 24) u88 88),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3382⟩,⟨⟨Z739,(R Z4560 u100 100),Z739,Z739⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6138 u104 104),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R Z2774 u38 38),Z3666⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4728,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨(R u101 Z1999 101),(R Z6569 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2944 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4012 u8 8) u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1103 21),(R Z4809 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u46 Z2134 46),Z6915,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4186 u14 14),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1382 91),(R Z5116 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2404 u39 39),Z7213,(R Z2404 u39 39),(R Z2404 u39 39)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u91 Z554 91),Z4442,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1538,Z5689,Z1538,Z1538⟩,⟨(R u116 Z2621 116),(R (R Z7640 u24 24) u88 88),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3470⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4612,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R Z1761 u100 100),Z6273,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2813,Z3745⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z4861 u8 8) u100 100),Z1148,Z1148⟩,⟨(R Z2194 u44 44),(R (R (R Z6981 u24 24) u88 88) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4260,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1399 27),(R (R Z5156 u14 14) u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,Z7284,Z2432,Z2432⟩,Z3277⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4488,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u27 Z1558 27),(R Z5788 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3564⟩,⟨⟨Z904,Z4659,Z904,Z904⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R Z6456 u24 24) u88 88),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,Z2850,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4981 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7045 u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),Z4324,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5192 u14 14),Z1447,Z1447⟩,⟨(R u57 Z2493 57),(R Z7372 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3327⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4530,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1597 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2729 101),(R Z7768 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩,⟨⟨(R u27 Z945 27),Z4698,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R (R Z6486 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57),Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4152 u14 14) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,(R Z5090 u14 14),Z1352,Z1352⟩,⟨(R Z2325 u110 110),Z7134,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z501,Z4378,Z501,Z501⟩,⟨Z1505,Z5487,Z1505,Z1505⟩,⟨(R u116 Z2571 116),Z7519,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3413⟩,⟨⟨Z764,(R Z4574 u100 100),Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6180,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2779 u38 38),Z3690⟩,⟨⟨(R u68 Z1029 68),(R (R Z4755 u8 8) u14 14),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6590,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u57 Z2948 57),Z3888⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1113,(R Z4826 u8 8),Z1113,Z1113⟩,⟨(R Z2141 u44 44),Z6929,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4210,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z5130 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2411,Z2411⟩,Z3265⟩,⟨⟨Z565,Z4454,Z565,Z565⟩,⟨Z1542,Z5735,Z1542,Z1542⟩,⟨Z2639,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2639,Z2639⟩,Z3488⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4624,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1773,Z6366,Z1773,Z1773⟩,Z2824,Z3750⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4078,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z4876 u8 8),Z1167,Z1167⟩,⟨(R u108 Z2203 108),Z6999,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z334,(R Z4276 u100 100),Z334,Z334⟩,⟨(R u27 Z1403 27),(R Z5163 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2437 46),Z7317,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3281⟩,⟨⟨Z648,Z4504,Z648,Z648⟩,⟨(R u27 Z1565 27),Z5843,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R (R Z7681 u24 24) u88 88) u128 128),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3572⟩,⟨⟨Z920,Z4668,Z920,Z920⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z6460 u24 24) u88 88),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,Z2856,Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5061 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7060 u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,(R u46 Z3170 46)⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R u21 Z1467 21),(R Z5270 u100 100),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2532 121),Z7389,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3341⟩,⟨⟨Z724,Z4538,Z724,Z724⟩,⟨(R u16 Z1618 16),Z6066,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 Z2740 101),(R (R Z7811 u104 104) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩,⟨⟨(R u91 Z973 91),Z4708,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1937 101),(R (R (R Z6490 u24 24) u88 88) u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2933 121),Z3861⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z4160 u14 14),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1357,(R Z5096 u14 14),Z1357,Z1357⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),(R (R Z7151 u104 104) u128 128),(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,Z3219⟩,⟨⟨Z508,Z4396,Z508,Z508⟩,⟨Z1513,Z5503,Z1513,Z1513⟩,⟨(R u116 Z2580 116),Z7528,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3427⟩,⟨⟨Z770,(R Z4584 u100 100),Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6188 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2795,Z3696⟩,⟨⟨(R u21 Z1044 21),(R (R Z4766 u8 8) u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2067 57),(R Z6620 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2952 57),(R (R Z3978 u8 8) u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4034 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R Z4831 u8 8),Z1139,Z1139⟩,⟨(R u108 Z2157 108),Z6957,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z287,Z4228,Z287,Z287⟩,⟨(R u91 Z1391 91),(R Z5135 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R (R (R Z7237 u24 24) u88 88) u128 128),Z2418,Z2418⟩,Z3269⟩,⟨⟨(R u68 Z593 68),Z4464,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1546,Z5749,Z1546,Z1546⟩,⟨(R u116 Z2677 116),(R (R (R Z7651 u24 24) u88 88) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3512⟩,⟨⟨(R u65 Z866 65),Z4640,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1788 u39 39),Z6395,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2831 u39 39),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4887 u8 8),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2253 108),(R Z7013 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z350,Z4292,Z350,Z350⟩,⟨(R u91 Z1423 91),(R Z5172 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2444 16),(R (R Z7334 u24 24) u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3285⟩,⟨⟨Z669,(R Z4514 u100 100),Z669,Z669⟩,⟨(R u91 Z1580 91),Z5850,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2706 37),Z7694,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3578⟩,⟨⟨Z930,Z4678,Z930,Z930⟩,⟨(R u101 Z1892 101),(R (R Z6473 u24 24) u88 88),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2861,Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4136 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,(R Z5072 u14 14),Z1329,Z1329⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7108 u24 24) u88 88),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u46 Z3175 46)⟩,⟨⟨(R Z481 u14 14),Z4354,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1494 u85 85),Z5383,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2551,(R (R Z7503 u24 24) u88 88),Z2551,Z2551⟩,Z3375⟩,⟨⟨(R u16 Z729 16),Z4548,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6121 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2760,Z3645⟩,⟨⟨Z985,Z4718,Z985,Z985⟩,⟨(R u101 Z1995 101),(R Z6538 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2940 121),Z3866⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z4166 u14 14),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u27 Z1367 27),(R Z5101 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2382,(R Z7172 u128 128),Z2382,Z2382⟩,Z3233⟩,⟨⟨(R u27 Z518 27),Z4408,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1528,Z5582,Z1528,Z1528⟩,⟨Z2584,Z7558,Z2584,Z2584⟩,Z3441⟩,⟨⟨(R Z774 u80 80),Z4596,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1726,Z6213,Z1726,Z1726⟩,Z2802,Z3716⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4789 u8 8) u100 100),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z6887,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2956 57),(R Z3986 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1100 21),(R Z4806 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u46 Z2122 46),(R (R Z6905 u24 24) u88 88),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R u68 Z192 68) u100 100),(R Z4178 u14 14),(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u91 Z1379 91),(R Z5113 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,(R Z7207 u104 104),Z2398,Z2398⟩,Z3252⟩,⟨⟨(R u91 Z544 91),Z4428,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1534,Z5618,Z1534,Z1534⟩,⟨(R Z2616 u52 52),(R (R Z7634 u24 24) u88 88),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3449⟩,⟨⟨(R u16 Z796 16),Z4606,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1755,Z6256,Z1755,Z1755⟩,Z2808,Z3724⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4044 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4857 u8 8),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2170,(R (R Z6977 u24 24) u88 88),Z2170,Z2170⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨(R u27 Z1396 27),(R (R Z5150 u14 14) u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R Z7267 u104 104),Z2429,Z2429⟩,Z3274⟩,⟨⟨(R u108 Z607 108),(R Z4476 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1552,(R Z5778 u100 100),Z1552,Z1552⟩,⟨(R u116 Z2686 116),(R (R (R Z7659 u24 24) u88 88) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3525⟩,⟨⟨Z896,Z4652,Z896,Z896⟩,⟨(R Z1815 u100 100),(R (R Z6453 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2839,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4112,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1200 u85 85),(R Z4909 u14 14),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2262 108),(R Z7035 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),Z4312,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1428 91),(R Z5181 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2455 16),(R (R (R Z7342 u24 24) u88 88) u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3322⟩,⟨⟨Z714,Z4524,Z714,Z714⟩,⟨(R u91 Z1591 91),Z6047,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7760,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3613⟩,⟨⟨Z935,Z4690,Z935,Z935⟩,⟨(R u101 Z1897 101),(R (R Z6483 u24 24) u88 88),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u116 Z2886 116),Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4146 u14 14),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1347,(R Z5086 u14 14),Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R (R Z7116 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z496,Z4366,Z496,Z496⟩,⟨Z1501,Z5463,Z1501,Z1501⟩,⟨(R Z2565 u52 52),(R (R (R Z7511 u24 24) u88 88) u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3384⟩,⟨⟨Z750,(R Z4564 u100 100),Z750,Z750⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6140 u104 104),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R Z2776 u38 38),Z3668⟩,⟨⟨(R u68 Z1018 68),Z4732,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z2000 101),(R Z6570 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2945 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4014 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1104 21),(R Z4810 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u46 Z2135 46),(R (R Z6920 u24 24) u88 88),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4188 u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1383 91),(R Z5127 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2406 u39 39),(R (R Z7227 u24 24) u88 88),(R Z2406 u39 39),(R Z2406 u39 39)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u91 Z557 91),Z4444,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1539,Z5703,Z1539,Z1539⟩,⟨(R u116 Z2626 116),(R (R Z7641 u24 24) u88 88),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3471⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4616,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1762 u100 100),(R (R Z6353 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2815,Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1160 21),(R (R Z4864 u8 8) u100 100),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2195 u44 44),Z6992,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4264,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1400 27),(R Z5158 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,Z7290,Z2433,Z2433⟩,Z3278⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4492,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u27 Z1559 27),Z5798,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2695 116),(R (R (R (R Z7666 u24 24) u88 88) u104 104) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3566⟩,⟨⟨Z906,Z4660,Z906,Z906⟩,⟨(R u37 Z1882 37),(R (R Z6457 u24 24) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2853,Z3791⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4989,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7048,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3155⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1449 21),Z5214,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2511,(R Z7374 u104 104),Z2511,Z2511⟩,Z3331⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4532,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1598 91),(R (R Z6055 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),(R Z7771 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩,⟨⟨(R u27 Z954 27),Z4700,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),(R (R Z6487 u24 24) u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2930 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4154 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,(R Z5091 u14 14),Z1353,Z1353⟩,⟨(R u46 Z2335 46),Z7135,(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R Z3209 u110 110)⟩,⟨⟨Z504,Z4380,Z504,Z504⟩,⟨Z1507,Z5490,Z1507,Z1507⟩,⟨Z2573,Z7522,Z2573,Z2573⟩,Z3415⟩,⟨⟨Z765,(R Z4576 u100 100),Z765,Z765⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6185 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2790,Z3691⟩,⟨⟨(R u116 Z1030 116),(R (R Z4759 u8 8) u14 14),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R Z6609 u104 104),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u57 Z2949 57),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4023 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z4827 u8 8),Z1114,Z1114⟩,⟨(R u108 Z2145 108),(R (R Z6947 u24 24) u88 88),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4212,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1388 91),(R Z5131 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z7233 u24 24) u88 88),Z2414,Z2414⟩,Z3266⟩,⟨⟨(R u16 Z566 16),Z4456,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1543,Z5736,Z1543,Z1543⟩,⟨Z2646,(R (R Z7647 u24 24) u88 88),Z2646,Z2646⟩,Z3491⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4628,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1775,(R Z6370 u104 104),Z1775,Z1775⟩,(R Z2827 u39 39),Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1173 u24 24),(R Z4883 u8 8),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2222,(R Z7001 u104 104),Z2222,Z2222⟩,(R u57 Z3112 57)⟩,⟨⟨Z347,Z4280,Z347,Z347⟩,⟨(R u27 Z1404 27),(R Z5165 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2438 46),Z7318,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3282⟩,⟨⟨Z665,Z4508,Z665,Z665⟩,⟨(R u27 Z1566 27),Z5847,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7685 u24 24) u88 88),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3574⟩,⟨⟨Z922,Z4670,Z922,Z922⟩,⟨(R u101 Z1889 101),(R (R (R Z6461 u24 24) u88 88) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2857,Z3814⟩⟩,⟨⟨⟨Z88,(R Z4132 u14 14),Z88,Z88⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5065 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z7063,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨Z1470,(R Z5276 u100 100),Z1470,Z1470⟩,⟨Z2537,Z7395,Z2537,Z2537⟩,Z3343⟩,⟨⟨(R u16 Z725 16),Z4540,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u16 Z1622 16),(R Z6070 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2753,(R Z7815 u104 104),Z2753,Z2753⟩,Z3639⟩,⟨⟨(R u91 Z977 91),Z4710,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1938 101),(R (R (R Z6491 u24 24) u88 88) u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2934 121),Z3862⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4162 u14 14),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1358,(R Z5097 u14 14),Z1358,Z1358⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),Z7164,(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,Z3220⟩,⟨⟨Z509,Z4400,Z509,Z509⟩,⟨Z1515,Z5505,Z1515,Z1515⟩,⟨(R u116 Z2581 116),Z7529,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3432⟩,⟨⟨(R Z771 u80 80),(R Z4586 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6197,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2797,Z3706⟩,⟨⟨(R u21 Z1051 21),(R Z4771 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2086,(R (R Z6628 u104 104) u128 128),Z2086,Z2086⟩,(R u57 Z2953 57),(R (R Z3980 u8 8) u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4036 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z4836 u8 8),Z1140,Z1140⟩,⟨(R u108 Z2158 108),(R (R Z6971 u24 24) u88 88),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z289,Z4232,Z289,Z289⟩,⟨(R u91 Z1392 91),(R Z5136 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,Z7248,Z2420,Z2420⟩,Z3270⟩,⟨⟨(R u108 Z595 108),Z4466,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1547,Z5751,Z1547,Z1547⟩,⟨(R u116 Z2678 116),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3515⟩,⟨⟨(R u65 Z872 65),Z4644,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1791 u39 39),(R (R Z6449 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2834,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4888 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2255 108),(R Z7014 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z352,Z4296,Z352,Z352⟩,⟨(R u91 Z1424 91),(R Z5174 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2445 16),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3288⟩,⟨⟨Z670,(R Z4516 u100 100),Z670,Z670⟩,⟨(R u91 Z1584 91),Z5851,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2708 37),(R Z7696 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3579⟩,⟨⟨Z931,Z4680,Z931,Z931⟩,⟨(R u101 Z1893 101),(R (R Z6474 u24 24) u88 88),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2862,Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,(R Z5073 u14 14),Z1330,Z1330⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z7109 u24 24) u88 88),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u46 Z3178 46)⟩,⟨⟨(R Z482 u14 14),Z4356,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1495 u85 85),Z5457,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2560,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2560,Z2560⟩,Z3376⟩,⟨⟨(R u16 Z731 16),Z4550,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6122 u24 24) u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2762,Z3653⟩,⟨⟨Z989,Z4720,Z989,Z989⟩,⟨(R u101 Z1996 101),(R Z6539 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2941 121),Z3868⟩⟩,⟨⟨⟨(R u68 Z188 68),(R Z4168 u14 14),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u27 Z1368 27),(R Z5103 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2388,(R (R Z7176 u24 24) u88 88),Z2388,Z2388⟩,Z3234⟩,⟨⟨(R u27 Z522 27),Z4412,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1529,(R Z5598 u100 100),Z1529,Z1529⟩,⟨Z2586,(R Z7560 u128 128),Z2586,Z2586⟩,Z3443⟩,⟨⟨(R Z775 u80 80),Z4598,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1733 u38 38),(R (R Z6245 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2803,Z3718⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4799 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R (R Z6889 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2973 121),(R Z3990 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25666 ok25666)
