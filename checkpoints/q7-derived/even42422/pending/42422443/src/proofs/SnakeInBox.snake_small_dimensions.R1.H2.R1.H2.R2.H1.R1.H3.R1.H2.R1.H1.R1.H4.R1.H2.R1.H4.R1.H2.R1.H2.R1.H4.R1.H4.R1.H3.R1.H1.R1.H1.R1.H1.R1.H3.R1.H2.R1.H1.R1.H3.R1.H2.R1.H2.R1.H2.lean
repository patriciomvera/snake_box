import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s28683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 828759099802173604) (lf 7084387488397454164012) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731143) (lf 6936669403027247153164) (lf 7449731143) (lf 7449731143)) (lf 2056371)) (node (node (lf 110511187370117) (lf 1144052853146370172) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124835161333678124) (lf 639585917299965960) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332555767837) (lf 9445471634152094990350) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768237)) (node (node (lf 204809) (lf 123157785346106) (lf 204809) (lf 204809)) (node (lf 16711688377) (lf 1112519960850972708) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079461) (lf 8781713113267584204826) (lf 134706081079461) (lf 134706081079461)) (lf 3318163)) (node (node (lf 123158188507292) (lf 8486313007608072929308) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 8707502788712033533960) (lf 17114325151) (lf 17114325151)) (node (lf 110621361578709332567834702) (lf 8117459201921619902512) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3408193))) (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 1026930677881012270) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 108861046964236) (lf 6107619411) (lf 6107619411)) (lf 16980549813)) (node (node (lf 1206988890263601156) (lf 139648446742556) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 434227) (lf 9395658764) (lf 434227) (lf 434227)) (node (lf 1135030266232520860) (lf 8781496933888400261134) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513900345000124)) (node (node (lf 8043618172539877081226) (lf 16644636792) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026805) (lf 16577839214) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584145509) (lf 8781442902787499622436) (lf 7584145509) (lf 7584145509)) (lf 3162383)) (node (node (lf 88255274414894044227608580) (lf 6420241649148895789096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728433) (lf 7674584199774221926408) (lf 141300197728433) (lf 141300197728433)) (node (lf 1974385) (lf 8707800060372300988486) (lf 1974385) (lf 1974385)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 783718703467708456) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 9150539925943575281722) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134471) (lf 8117459182130410602508) (lf 14430134471) (lf 14430134471)) (lf 140754200477940)) (node (node (lf 95668115988618) (lf 136350717116456) (lf 95668115988618) (lf 95668115988618)) (node (lf 1098979476296319140) (lf 1153057303689166860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843297) (lf 90170288537626) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 121508719730843) (lf 136354743648356) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 990906279244038224) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8255283307) (lf 9445795905419894161444) (lf 8255283307) (lf 8255283307)) (lf 3457315)) (node (node (lf 8412526040113556504708) (lf 7084360464600666636328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15302557828) (lf 8707655911099364409352) (lf 15302557828) (lf 15302557828)) (node (lf 62129722499121) (lf 9445804952201567518828) (lf 62129722499121) (lf 62129722499121)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1008911878976176192) (lf 13355786375) (lf 13355786375)) (node (lf 855780697969049742) (lf 8265105231896812109908) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794139) (lf 6493947546356924235790) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 10182981059645553131524) (lf 13423198254) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 2023591) (lf 1153019920428040206) (lf 2023591) (lf 2023591)) (node (lf 6913024035) (lf 8707655920994969059354) (lf 6913024035) (lf 6913024035)) (lf 141304359002337)) (node (node (lf 12819095695) (lf 8265096191712208519192) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 6493884492663606050824) (lf 4362592303) (lf 4362592303)) (node (lf 132507057873069) (lf 120959567364166) (lf 132507057873069) (lf 132507057873069)) (lf 3359031)) (node (node (lf 26940786647049) (lf 9371954888128416448552) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 9445795890026731372552) (lf 114912455614601) (lf 114912455614601)) (lf 1153054011731837104) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 10201686040) (lf 155655) (lf 155655)) (node (lf 828759099802157192) (lf 1035937877001551916) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1513271053890756686) (lf 8707556834106585333772) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9224480056518695862450)) (node (node (lf 900812293645844612) (lf 92369446043676) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 806234502379896840) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839366271999406669852) (lf 114358739402766) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067049149)) (node (node (lf 12416393353) (lf 136351925076026) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 12617932860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1892455) (lf 103365099356196) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 11208532131) (lf 9298167905236374257692) (lf 11208532131) (lf 11208532131)) (node (lf 70922862534705) (lf 84671522357256) (lf 70922862534705) (lf 70922862534705)) (node (lf 140203907735787) (lf 8707800048277673082928) (lf 140203907735787) (lf 140203907735787)) (lf 3162439))) (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 8855446057362144362542) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 130851279847436) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 774704907278172292) (lf 136350046027806) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482931) (lf 792710508217499660) (lf 1482931) (lf 1482931)) (node (lf 17114603739) (lf 8781541969884674048014) (lf 17114603739) (lf 17114603739)) (lf 2089087)) (node (node (lf 6241361947) (lf 136353669906516) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504365) (lf 936847140595564592) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584145449) (lf 7674737337554715590692) (lf 7584145449) (lf 7584145449)) (lf 3326223)) (node (node (lf 125906229436579) (lf 8412490009113151242280) (lf 125906229436579) (lf 125906229436579)) (node (lf 17248559289) (lf 9445471630853560107016) (lf 17248559289) (lf 17248559289)) (node (lf 62129856946225) (lf 8781641079862801956934) (lf 62129856946225) (lf 62129856946225)) (lf 3342673))) (node (node (node (lf 1006706695) (lf 1080956278874701864) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 9298239982621621616704) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272597) (lf 8117504218126684389388) (lf 6510272597) (lf 6510272597)) (lf 140754200477880)) (node (node (lf 221203) (lf 105564659515436) (lf 221203) (lf 221203)) (node (lf 1515699) (lf 16577052686) (lf 1515699) (lf 1515699)) (node (lf 8657838161) (lf 9445471640749164757018) (lf 8657838161) (lf 8657838161)) (lf 70926889590881)) (node (node (lf 121508719730829) (lf 136355548954736) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 1071971072536854608) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040943843) (lf 114361021104176) (lf 16040943843) (lf 16040943843)) (lf 3326245)) (node (node (lf 6912598055) (lf 9297996775047603634216) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 7674737322161552801800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 70926083956785) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1144019867797536832) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 9298185957018279116896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810651) (lf 8117261024846317568014) (lf 1810651) (lf 1810651)) (lf 68727732019293)) (node (node (lf 10268893331) (lf 131953073193006) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 1112503467505221658) (lf 4362543145) (lf 4362543145)) (node (lf 15504007331) (lf 8781496940485470027802) (lf 15504007331) (lf 15504007331)) (lf 141304358904001)) (node (node (lf 10671546511) (lf 9150593950447406153752) (lf 10671546511) (lf 10671546511)) (node (lf 4228243487) (lf 8117197971152999383048) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091621) (lf 120960238452816) (lf 139104396091621) (lf 139104396091621)) (lf 3506487)) (node (node (lf 2751766537) (lf 8855473075661373751336) (lf 2751766537) (lf 2751766537)) (node (lf 876623) (lf 78074720927756) (lf 876623) (lf 876623)) (lf 1007733) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 11678081070) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 9150593961442522431532) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271053890756686) (lf 7305649320498383061004) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566565)) (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 891811141637423112) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890978005) (lf 140747018862606) (lf 123709890978005) (lf 123709890978005)) (lf 141304224653501)) (node (node (lf 85232590831888008332066826) (lf 125357211287616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 13960110160) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143526599) (lf 129753378816036) (lf 131407143526599) (lf 131407143526599)) (lf 3293449)) (node (node (lf 55528088969251) (lf 9298239962830412316700) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806492703664571351088) (lf 7674539163777948139528) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 140203907735727) (lf 8781713125362212110384) (lf 140203907735727) (lf 140203907735727)) (lf 3293511))) (node (node (node (lf 73733) (lf 774702708119928856) (lf 73733) (lf 73733)) (node (lf 130303739076749) (lf 8855301945472603127860) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 8117360102938608271372) (lf 696403) (lf 696403)) (lf 2040055)) (node (node (lf 1171471) (lf 102265856147496) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 936825693676134412) (lf 1482805) (lf 1482805)) (node (lf 17114554583) (lf 8781587005880947834894) (lf 17114554583) (lf 17114554583)) (lf 17249067247)) (node (node (lf 4093878285) (lf 125359358771296) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860061) (lf 936857586157355078) (lf 68723570860061) (lf 68723570860061)) (node (lf 8120999977) (lf 9445624768634053771300) (lf 8120999977) (lf 8120999977)) (lf 3277077)) (node (node (lf 125906229469349) (lf 9371720700947792756776) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 114358336749576) (lf 680003) (lf 680003)) (node (lf 70926084202577) (lf 9445804931310846591046) (lf 70926084202577) (lf 70926084202577)) (lf 3277145))) (node (node (node (lf 1543626759) (lf 963864887586111532) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 1117015866312949856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272537) (lf 8707854071681992327180) (lf 6510272537) (lf 6510272537)) (lf 8389615675)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 936826793187762190) (lf 2023609) (lf 2023609)) (node (lf 17248821457) (lf 114359544709146) (lf 17248821457) (lf 17248821457)) (lf 70926621089857)) (node (node (lf 1288063580369010710) (lf 139654889193596) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139100905906333) (lf 1071977665580089436) (lf 139100905906333) (lf 139100905906333)) (node (lf 68726792429613) (lf 140749300564016) (lf 68726792429613) (lf 68726792429613)) (lf 3506479)) (node (node (lf 11745419427) (lf 1008916278968844328) (lf 11745419427) (lf 11745419427)) (node (lf 127007083520135) (lf 9445624753240890982408) (lf 127007083520135) (lf 127007083520135)) (lf 141303419363537) (lf 3260781))) (node (node (node (lf 22541666164743) (lf 1117009265149542484) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737416622125) (lf 9298276029010826690656) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794259) (lf 90169483231246) (lf 1794259) (lf 1794259)) (lf 70926889361469)) (node (node (lf 14429642899) (lf 102266661453876) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 11006828580) (lf 8120639513) (lf 8120639513)) (node (lf 59930162520101) (lf 8781541976481743814682) (lf 59930162520101) (lf 59930162520101)) (lf 9482770506747171700928)) (node (node (lf 12953313433) (lf 9150341751067296202780) (lf 12953313433) (lf 12953313433)) (node (lf 12953575599) (lf 5682236760618164142088) (lf 12953575599) (lf 12953575599)) (node (lf 1135039063399416036) (lf 129757136912476) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035)) (node (node (lf 97318121824421) (lf 9150666016837537234984) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 7674485122781442850828) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2007267) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 1638539) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 9371972904725949218860) (lf 33538124849165) (lf 33538124849165)) (node (lf 15034097864) (lf 8781388846397831544844) (lf 15034097864) (lf 15034097864)) (lf 16712114389)) (node (node (lf 1171595) (lf 125354795368476) (lf 1171595) (lf 1171595)) (node (lf 1080961229026328744) (lf 1071955126732570632) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890928797) (lf 8707655914397899292686) (lf 123709890928797) (lf 123709890928797)) (lf 139104664395965)) (node (node (lf 6862900449933387776138) (lf 15034024032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 15839158380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846502) (lf 7305703376888051138596) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 9150341752166807830558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 90169080578056) (lf 17248559295) (lf 17248559295)) (node (lf 1080995317913796782) (lf 9445624781828193304636) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3244363))) (node (node (node (lf 303109) (lf 774704907143184412) (lf 303109) (lf 303109)) (node (lf 1062946280693858444) (lf 9150666023434607001652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 7305757406889440149516) (lf 134155184283858) (lf 134155184283858)) (lf 2039929)) (node (node (lf 9961593105864873598986) (lf 123156577386536) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103916265447589) (lf 1112518859728715788) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159933796510) (lf 9445723835731228196878) (lf 123159933796510) (lf 123159933796510)) (lf 17114718399)) (node (node (lf 10537361549) (lf 138553498501216) (lf 10537361549) (lf 10537361549)) (node (lf 35738221912093) (lf 1062958375723958342) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361844068073512) (lf 9445669804630327558180) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3277083)) (node (node (lf 6641602578041397330052) (lf 8412499016312405999656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15302557896) (lf 140746616209416) (lf 15302557896) (lf 15302557896)) (node (lf 7584194641) (lf 8781713142954398154832) (lf 7584194641) (lf 7584194641)) (lf 3277149))) (node (node (node (lf 4765048839) (lf 1116987274916986924) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 1117019164847833190) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 9445795892225754628108) (lf 8120868889) (lf 8120868889)) (lf 16980599003)) (node (node (lf 10182836931263069306884) (lf 138550008840236) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564839) (lf 1062947927880466446) (lf 1564839) (lf 1564839)) (node (lf 15101305041) (lf 140747824168986) (lf 15101305041) (lf 15101305041)) (lf 116061638510494949099438144)) (node (node (lf 12819095707) (lf 9150359763266782461976) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 5239505895649074839560) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788191944845590572) (lf 129754989428796) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309873)) (node (node (lf 8486285992611741450374) (lf 1117002670025932840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575462789254) (lf 9445669789237164769288) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141303419347121) (lf 3211631))) (node (node (node (lf 9740061028098481635332) (lf 1144037459983581280) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695672361) (lf 9150666050922397696102) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846119067) (lf 7674584203072756809742) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419772)) (node (node (lf 7895918115861830975622) (lf 136351522422836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 936847139790258212) (lf 12416622745) (lf 12416622745)) (node (lf 15906676963) (lf 8781587012478017601562) (lf 15906676963) (lf 15906676963)) (lf 9482761497348356702400)) (node (node (lf 15101075609) (lf 8855220867485170778140) (lf 15101075609) (lf 15101075609)) (node (lf 12819325087) (lf 6936615357632695353352) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399366828) (lf 140753327095916) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277117)) (node (node (lf 97318121808009) (lf 7084360466799689891884) (lf 97318121808009) (lf 97318121808009)) (node (lf 15705260170) (lf 9445372553860781031436) (lf 15705260170) (lf 15705260170)) (lf 2023635) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 792726454291169416) (lf 9297996777246626889772) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302181903) (lf 7305604284502109274124) (lf 5302181903) (lf 5302181903)) (lf 1859795)) (node (node (lf 110512261243017) (lf 92369177608216) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333661736) (lf 806222407751811080) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725987057693) (lf 96766553096206) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 466969) (lf 125356808634426) (lf 466969) (lf 466969)) (node (lf 12416524441) (lf 1153019921904435236) (lf 12416524441) (lf 12416524441)) (node (lf 15906676901) (lf 9445795899922336022554) (lf 15906676901) (lf 15906676901)) (lf 3326211)) (node (node (lf 123158188507288) (lf 7084387479601361141788) (lf 123158188507288) (lf 123158188507288)) (node (lf 1581121) (lf 8781289765007005958152) (lf 1581121) (lf 1581121)) (node (lf 110620845065368920025317422) (lf 8707755012281399296048) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473729))) (node (node (node (lf 1335431) (lf 15301959780) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 1035937877135769646) (lf 97318390243469) (lf 97318390243469)) (node (lf 102157552558725185994768402) (lf 114358605185036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443547861)) (node (node (lf 1206988891270258698) (lf 116558836432926) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 483379) (lf 12013633548) (lf 483379) (lf 483379)) (node (lf 1135028616763703452) (lf 7674737325460087685134) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 16913072252) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 17181335680) (lf 35738222026797) (lf 35738222026797)) (node (lf 8121016421) (lf 7305757420083579682852) (lf 8121016421) (lf 8121016421)) (lf 3211535)) (node (node (lf 95119098552483) (lf 7084324435803647606824) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248559293) (lf 8117306057544056471560) (lf 17248559293) (lf 17248559293)) (node (lf 7584211053) (lf 8781587036667273412678) (lf 7584211053) (lf 7584211053)) (lf 3244369))) (node (node (node (lf 1155205) (lf 109962438205480) (lf 1155205) (lf 1155205)) (node (lf 61026184060967) (lf 9298239979323086733370) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134423) (lf 8707754992490189996044) (lf 14430134423) (lf 14430134423)) (lf 1153058410315284664)) (node (node (lf 783713206178758790) (lf 138549740404776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675319574692) (lf 1112473779885522958) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321745) (lf 6493992588950267789338) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)) (node (node (lf 12684861581) (lf 138553766936676) (lf 12684861581) (lf 12684861581)) (node (lf 95509714816837451367415836) (lf 1062963873282097232) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040960235) (lf 9445804912619148918820) (lf 16040960235) (lf 16040960235)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 9297969753449839362088) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 7305757404690416893960) (lf 1630279) (lf 1630279)) (lf 8657969233) (lf 3539301))) (node (node (node (lf 10134610055) (lf 1080969473014235200) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410598) (lf 9150548947436481200212) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8255152219) (lf 6936669404126758780942) (lf 8255152219) (lf 8255152219)) (lf 16846119099)) (node (node (lf 10182981059645553180676) (lf 123156980039726) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 9076653869361316282518) (lf 12013748250) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 8781442897289941483546) (lf 15504023779) (lf 15504023779)) (lf 141304359002305)) (node (node (lf 1302671) (lf 9150539907251877609496) (lf 1302671) (lf 1302671)) (node (lf 4362592287) (lf 6936606350433440595976) (lf 4362592287) (lf 4362592287)) (node (lf 139104127639781) (lf 129755660517446) (lf 139104127639781) (lf 139104127639781)) (lf 3408183)) (node (node (lf 3288670245) (lf 8486529186987256873000) (lf 3288670245) (lf 3288670245)) (node (lf 14027399305) (lf 9445804897225986129928) (lf 14027399305) (lf 14027399305)) (lf 1085498367919390896) (lf 3391859)))) (node (node (node (node (lf 286727) (lf 10470121500) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 9445426597056309575692) (lf 184724396580942) (lf 184724396580942)) (lf 2007157)) (node (node (lf 7379454317793297612932) (lf 94568469331996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 12013600776) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861148) (lf 120955809267726) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719085)) (node (node (lf 101165338640520) (lf 138550948364346) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 16577429564) (lf 1531963) (lf 1531963)) (node (lf 6913024071) (lf 108862657576996) (lf 6913024071) (lf 6913024071)) (lf 3211529)) (node (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705601592) (lf 6493947543058389352456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507192090799) (lf 8781587024572645507120) (lf 132507192090799) (lf 132507192090799)) (lf 3211591))) (node (node (node (lf 729663413244969092) (lf 16644137080) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130304007577741) (lf 9150593962542034059310) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 140746884644876) (lf 14430134419) (lf 14430134419)) (lf 1040503)) (node (node (lf 85771370446980) (lf 94569274638376) (lf 85771370446980) (lf 85771370446980)) (node (lf 1532083) (lf 1112485874379390988) (lf 1532083) (lf 1532083)) (node (lf 15101288607) (lf 9445624756539425865742) (lf 15101288607) (lf 15101288607)) (lf 14093889002893577470014)) (node (node (lf 33537051025421) (lf 138552693194836) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 1062947930162167856) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121016361) (lf 8117459195324550135844) (lf 8121016361) (lf 8121016361)) (lf 3178773)) (node (node (lf 99517413531813) (lf 8486276985408123666472) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559281) (lf 96766150443016) (lf 17248559281) (lf 17248559281)) (node (lf 8657969263) (lf 9445723866517553774662) (lf 8657969263) (lf 8657969263)) (lf 3195219))) (node (node (node (lf 1543577607) (lf 783720902490964012) (lf 1543577607) (lf 1543577607)) (node (lf 61027123585039) (lf 1035945575461994582) (lf 61027123585039) (lf 61027123585039)) (node (lf 8120885333) (lf 8707800028486463782924) (lf 8120885333) (lf 8120885333)) (lf 8523849851)) (node (node (lf 679955) (lf 13423181868) (lf 679955) (lf 679955)) (node (lf 1564857) (lf 846775145766289422) (lf 1564857) (lf 1564857)) (node (lf 15101305041) (lf 96767358402586) (lf 15101305041) (lf 15101305041)) (lf 70926889590849)) (node (node (lf 990895282651873420) (lf 138554572243056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 1071971068510322768) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846282987) (lf 120958090969136) (lf 16846282987) (lf 16846282987)) (lf 3359023)) (node (node (lf 11745435815) (lf 8265006128515753967656) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 8117459179931387346952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419363565) (lf 3178861))) (node (node (node (lf 13356032135) (lf 131954818244720) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 8855473106447699329120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 8707556835206096961550) (lf 14832853203) (lf 14832853203)) (lf 68727732019261)) (node (node (lf 10671562903) (lf 136351119769646) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1153057304628690970) (lf 4362543129) (lf 4362543129)) (node (lf 1053968771944571042) (lf 7674737332057157451802) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224751857)) (node (node (lf 12819095695) (lf 6641584557038233780252) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 8707493781512778776584) (lf 8523341871) (lf 8523341871)) (node (lf 132507057823917) (lf 129756331606096) (lf 132507057823917) (lf 132507057823917)) (lf 3522871)) (node (node (lf 3825606697) (lf 9150620980841263448104) (lf 3825606697) (lf 3825606697)) (node (lf 647179) (lf 6493893502061884063756) (lf 647179) (lf 647179)) (lf 111830139851395718072385586) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 12080734260) (lf 548899) (lf 548899)) (node (lf 33538393350157) (lf 8486529189186280128556) (lf 33538393350157) (lf 33538393350157)) (node (lf 184725470445649) (lf 7674584201973245181964) (lf 184725470445649) (lf 184725470445649)) (lf 8389566549)) (node (node (lf 122891) (lf 13423050780) (lf 122891) (lf 122891)) (node (lf 132504104607913) (lf 1112497968739041288) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103053766869) (lf 7305703364793423233038) (lf 139103053766869) (lf 139103053766869)) (lf 141304224522429)) (node (node (lf 85232590957988797898440714) (lf 136352327729216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393243) (lf 16577593424) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407143526567) (lf 130852890460196) (lf 131407143526567) (lf 131407143526567)) (lf 3326217)) (node (node (lf 29140078338083) (lf 6862945487022662680606) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575613) (lf 8707556831907562078216) (lf 12953575613) (lf 12953575613)) (node (lf 131407411994799) (lf 8117459208518689669180) (lf 131407411994799) (lf 131407411994799)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 954846693215076376) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 1035937877538422836) (lf 130304812884109) (lf 130304812884109)) (node (lf 761941) (lf 8707655913298387664908) (lf 761941) (lf 761941)) (lf 2089207)) (node (node (lf 43433863667727) (lf 105564391079976) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094107701) (lf 936847138179645452) (lf 4094107701) (lf 4094107701)) (node (lf 17114554527) (lf 9445669792535699652622) (lf 17114554527) (lf 17114554527)) (lf 141304358887615)) (node (node (lf 6241361933) (lf 126458870415456) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977645) (lf 1112503470458011718) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098281) (lf 8117504231320823922724) (lf 8121098281) (lf 8121098281)) (lf 3326229)) (node (node (lf 99517413499013) (lf 6862972514117985091624) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674953) (lf 120955406614536) (lf 15369674953) (lf 15369674953)) (node (lf 70926084202545) (lf 8707854109065387671632) (lf 70926084202545) (lf 70926084202545)) (lf 3178845))) (node (node (node (lf 2617368583) (lf 1008900883859898412) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 1035953272043389028) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120885273) (lf 8781641047976964751372) (lf 8120885273) (lf 8120885273)) (lf 8523833435)) (node (node (lf 945853788618670227) (lf 126455380754476) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564851) (lf 936847138313863182) (lf 1564851) (lf 1564851)) (node (lf 1843409) (lf 120956614574106) (lf 1843409) (lf 1843409)) (lf 70926620958785)) (node (node (lf 1288063580368977934) (lf 900812294651707416) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 7084401006900703232156) (lf 1112519965682810988) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788193594314408036) (lf 108864268189756) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178801)) (node (node (lf 15503515811) (lf 1026930677478359080) (lf 15503515811) (lf 15503515811)) (node (lf 126458200129735) (lf 8117504215927661133832) (lf 126458200129735) (lf 126458200129735)) (lf 141303419363505) (lf 3309933))) (node (node (node (lf 9740061028098481635332) (lf 1080987065200279648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688749) (lf 8855473108646722584676) (lf 62125695688749) (lf 62125695688749)) (node (lf 2056411) (lf 6493992582353198022670) (lf 2056411) (lf 2056411)) (lf 68727329366109)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (node (lf 94300641436780481642561560) (lf 846775147242684452) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7852630117) (lf 9445624763136495632410) (lf 7852630117) (lf 7852630117)) (lf 9482770506747171569856)) (node (node (lf 12953297049) (lf 6641602571436743295004) (lf 12953297049) (lf 12953297049)) (node (lf 12953575583) (lf 6051171642093026263048) (lf 12953575583) (lf 12953575583)) (node (lf 1080994218402152620) (lf 130856648556636) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391803)) (node (node (lf 92919941079177) (lf 9372062974519473537064) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 8117206980551277395980) (lf 1925339) (lf 1925339)) (lf 2007251) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 8855473077860397006892) (lf 59927477723173) (lf 59927477723173)) (node (lf 16107839688) (lf 9445471633052583362572) (lf 16107839688) (lf 16107839688)) (lf 16712114357)) (node (node (lf 1269899) (lf 131951865233436) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880044) (lf 1153019920025387016) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053717661) (lf 8781442890692871716878) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053)) (node (node (lf 8043492070650799079562) (lf 15302459492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126003273486450842) (lf 16577822828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108012517094375590) (lf 7674638258362913259556) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260685)) (node (node (lf 88255274414894044227608610) (lf 9297915704756752678942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171377) (lf 6493992579054663139336) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144046262788374702) (lf 8707854098070271393852) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 810733699330375708) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877965025420) (lf 9298239976024551850036) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 8117414146134136815628) (lf 1761367) (lf 1761367)) (lf 991349)) (node (node (lf 81605370723245044522893318) (lf 125355600674856) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134702859460773) (lf 1071955127001006092) (lf 134702859460773) (lf 134702859460773)) (node (lf 139653010899102) (lf 8781713106670514438158) (lf 139653010899102) (lf 139653010899102)) (lf 9445881521099734106302)) (node (node (lf 12684861595) (lf 139653010145376) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311917) (lf 1112518863621029958) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361844068057128) (lf 8707854084876131860516) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3326235)) (node (node (lf 8412526040113757855906) (lf 9150368779262130241576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14228717700) (lf 7305703361494888349704) (lf 14228717700) (lf 14228717700)) (node (lf 7584194609) (lf 9445795929609149972560) (lf 7584194609) (lf 7584194609)) (lf 3293533))) (node (node (node (lf 9597689991) (lf 1080959577409585198) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 1117024662405972080) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967193) (lf 9445804899425009385484) (lf 8120967193) (lf 8120967193)) (lf 16980598971)) (node (node (lf 10182981046451145162756) (lf 139649520484396) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564823) (lf 1112518859862933518) (lf 1564823) (lf 1564823)) (node (lf 17248821469) (lf 7305703371390492999706) (lf 17248821469) (lf 17248821469)) (lf 116061638501487749844697152)) (node (node (lf 1302683) (lf 1035937875659374616) (lf 1302683) (lf 1302683)) (node (lf 9298010295745849426076) (lf 5682227753418909384712) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788193594314358828) (lf 130854501072956) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3326257)) (node (node (lf 1384489) (lf 1135017068535447592) (lf 1384489) (lf 1384489)) (node (lf 126458200121478) (lf 8707854069482969071624) (lf 126458200121478) (lf 126458200121478)) (lf 132507057660081) (lf 3285391))) (node (node (node (lf 1188972293469052932) (lf 1117024658312331376) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 62126769446953) (lf 9298240003512342544486) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 8117306060842591354894) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 990882084149420068) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681061) (lf 8707854079378573721626) (lf 130307497681061) (lf 130307497681061)) (lf 3162371)) (node (node (lf 105563720745112) (lf 6862999529118679597084) (lf 105563720745112) (lf 105563720745112)) (node (lf 17114325179) (lf 7305550239107557474312) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 140753461313646) (lf 1957999) (lf 1957999)) (lf 3309885)) (node (node (lf 101716168319113) (lf 8264952087519248678956) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 6051225687487578062860) (lf 5436465223) (lf 5436465223)) (lf 2023603) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3211649) (lf 286725) (lf 286725)) (node (lf 828755251310133384) (lf 8855301941074556616748) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 7674539165976971395084) (lf 7449731087) (lf 7449731087)) (lf 1859763)) (node (node (lf 756688309476966532) (lf 131951596797976) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132503030849709) (lf 639585921863368712) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725718556701) (lf 103363622961166) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180253)) (node (node (lf 3825410057) (lf 126456320278586) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 12013928496) (lf 16711622825) (lf 16711622825)) (node (lf 16443547813) (lf 9445804907121590779930) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 123158188490904) (lf 8855392004271011168284) (lf 123158188490904) (lf 123158188490904)) (node (lf 35738222010417) (lf 9445372551661757775880) (lf 35738222010417) (lf 35738222010417)) (node (lf 110621361578709332567638062) (lf 8781541988576371720240) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3522881))) (node (node (node (lf 1204363) (lf 15436177510) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 1080973873409556526) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 120955675049996) (lf 14430150867) (lf 14430150867)) (lf 16443547829)) (node (node (lf 9887652997285959254020) (lf 123155906297886) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 417827) (lf 16577036300) (lf 417827) (lf 417827)) (node (lf 1135030266232471708) (lf 8117459183229922230286) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9335178535360133824700)) (node (node (lf 1946378253) (lf 17047289982) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 891811144321777712) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040425) (lf 8117414159328276348964) (lf 6913040425) (lf 6913040425)) (lf 3244303)) (node (node (lf 99517145063587) (lf 900814494748737576) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953526449) (lf 8707601867903835865096) (lf 12953526449) (lf 12953526449)) (node (lf 70926084202605) (lf 9445669823322025230406) (lf 70926084202605) (lf 70926084202605)) (lf 3260753))) (node (node (node (lf 1351813) (lf 109962437615656) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 1035937878343729216) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430036119) (lf 8781541968785162420236) (lf 14430036119) (lf 14430036119)) (lf 1153058410315284664)) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 806234502782550030) (lf 516153) (lf 516153)) (node (lf 8657838173) (lf 7674584209669826576410) (lf 8657838173) (lf 8657838173)) (lf 70927023808577)) (node (node (lf 14832345229) (lf 131956831289446) (lf 14832345229) (lf 14832345229)) (node (lf 95509714830349899516968988) (lf 1112518864292118608) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906726115) (lf 103365904662576) (lf 15906726115) (lf 15906726115)) (lf 3227941)) (node (node (lf 3154452519) (lf 7084387486198430908456) (lf 3154452519) (lf 3154452519)) (node (lf 12027736550504854511682) (lf 8117414143935113560072) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8657969201) (lf 3211625))) (node (node (node (lf 11208351879) (lf 1116998270033264704) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 9150593983432754987092) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241869851) (lf 7305604285601620901902) (lf 6241869851) (lf 6241869851)) (lf 9372081034554964132026)) (node (node (lf 2080579607) (lf 125356003328046) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 1112492472388780058) (lf 4362543157) (lf 4362543157)) (node (lf 15772459235) (lf 7305757414586021543962) (lf 15772459235) (lf 15772459235)) (lf 141304358969585)) (node (node (lf 1564831) (lf 8265105198911463276568) (lf 1564831) (lf 1564831)) (node (lf 8523358271) (lf 7305541231908302716936) (lf 8523358271) (lf 8523358271)) (node (lf 130307900350637) (lf 130855172161606) (lf 130307900350637) (lf 130307900350637)) (lf 3424567)) (node (node (lf 31338833158153) (lf 8855464068462118993960) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362699792520) (lf 5682236762817187397644) (lf 114362699792520) (lf 114362699792520)) (lf 1153054011731607728) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 11275427880) (lf 548871) (lf 548871)) (node (lf 33538393350181) (lf 9150539918246993887276) (lf 33538393350181) (lf 33538393350181)) (node (lf 184725470322766) (lf 90169349013516) (lf 184725470322766) (lf 184725470322766)) (lf 8389599349)) (node (node (lf 900812294652502150) (lf 98966515908636) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751766697) (lf 16577003528) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492372788973043740) (lf 129751902421006) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719037)) (node (node (lf 17044376608787) (lf 13423345728) (lf 17044376608787) (lf 17044376608787)) (node (lf 11585104751533025091634) (lf 13289021510) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7449927751) (lf 114360215797796) (lf 7449927751) (lf 7449927751)) (lf 3227913)) (node (node (lf 1017911383462019235) (lf 9150611967044938924060) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705601584) (lf 6936669400828223897608) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783)) (lf 3227975))) (node (node (node (lf 1089541) (lf 16912572540) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 7084387492795500675124) (lf 103915460010125) (lf 103915460010125)) (node (lf 981902380739747986) (lf 7305703363693911605260) (lf 981902380739747986) (lf 981902380739747986)) (lf 974951)) (node (node (lf 94567463469188) (lf 95668786282536) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466531) (lf 891811141905858572) (lf 1466531) (lf 1466531)) (node (lf 15101255839) (lf 8117504219226196017166) (lf 15101255839) (lf 15101255839)) (lf 141304358985967)) (node (node (lf 51129237069837) (lf 131955757547606) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 1112518862144634928) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098341) (lf 8707755005684329529380) (lf 8121098341) (lf 8121098341)) (lf 3195157)) (node (node (lf 95119098552453) (lf 8855211866882985787432) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595545776) (lf 103363220307976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584211025) (lf 8781713137456840015942) (lf 7584211025) (lf 7584211025)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 810742500255236140) (lf 2617319431) (lf 2617319431)) (node (lf 11142112670088899641358) (lf 1035951073020133472) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5839167513) (lf 8781587004781436207116) (lf 5839167513) (lf 5839167513)) (lf 8389615723)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 891811142040076302) (lf 1515687) (lf 1515687)) (node (lf 17248821469) (lf 103364428267546) (lf 17248821469) (lf 17248821469)) (lf 70926889394241)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 1153035865829670992) (lf 139101174472885) (lf 139101174472885)) (node (lf 1126030764565946594) (lf 129754184122416) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440943)) (node (node (lf 11342766215) (lf 9150449844055423057960) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 8707754990291166740488) (lf 127008023060679) (lf 127008023060679)) (lf 132507192107217) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 136352864755832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 9150621011627589025888) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 8781343811501069385742) (lf 16846135515) (lf 16846135515)) (lf 70926889492573)) (node (node (lf 14429659287) (lf 138550143057966) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 11006271524) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 8117459189826991996954) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 10671595673) (lf 8412471988117571960860) (lf 10671595673) (lf 10671595673)) (node (lf 8523341855) (lf 8781280757807751200776) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091565) (lf 130855843250256) (lf 139104396091565) (lf 139104396091565)) (lf 3211577)) (node (node (lf 3288670217) (lf 9298194933431208296488) (lf 3288670217) (lf 3288670217)) (node (lf 876611) (lf 6936615359831718608908) (lf 876611) (lf 876611)) (lf 2023669) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 8855464070661142249516) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353737) (lf 8117306059743079727116) (lf 132506252353737) (lf 132506252353737)) (lf 16980582645)) (node (node (lf 221195) (lf 116558702215196) (lf 221195) (lf 221195)) (node (lf 864788446912544936) (lf 936847137911209992) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053766813) (lf 7674638246268285353998) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527069)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221082) (lf 14765416540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143297191) (lf 140748495257636) (lf 131407143297191) (lf 131407143297191)) (lf 3178765)) (node (node (lf 55528357404707) (lf 7822176178857304195102) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575601) (lf 8781343808202534502408) (lf 12953575601) (lf 12953575601)) (node (lf 140203773485231) (lf 8707755018878469062716) (lf 140203773485231) (lf 140203773485231)) (lf 3162443))) (node (node (node (lf 106501) (lf 1008889888743620632) (lf 106501) (lf 106501)) (node (lf 846773498580074636) (lf 9150593965840568942644) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804051) (lf 8781442889593360089100) (lf 14832804051) (lf 14832804051)) (lf 2023655)) (node (node (lf 9961593097067773902854) (lf 13423149096) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4094074917) (lf 936825696293617676) (lf 4094074917) (lf 4094074917)) (node (lf 17114521759) (lf 8707854072781503954958) (lf 17114521759) (lf 17114521759)) (lf 17249067199)) (node (node (lf 6241624093) (lf 131956428636256) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977629) (lf 990900781685899334) (lf 35738221977629) (lf 35738221977629)) (node (lf 1621361844068073572) (lf 8707800041680603316260) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3162395)) (node (node (lf 125906229502117) (lf 900815594260381736) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295834757) (lf 129751499767816) (lf 14295834757) (lf 14295834757)) (node (lf 62129856716849) (lf 8781641085360360095824) (lf 62129856716849) (lf 62129856716849)) (lf 3195229))) (node (node (node (lf 4764852231) (lf 1035922481624170540) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221927) (lf 1117018065336205412) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967253) (lf 9445723834631716569100) (lf 8120967253) (lf 8120967253)) (lf 17114833147)) (node (node (lf 5704491033) (lf 131952938975276) (lf 5704491033) (lf 5704491033)) (node (lf 1466535) (lf 936826795805245454) (lf 1466535) (lf 1466535)) (node (lf 2105569) (lf 129752707727386) (lf 2105569) (lf 2105569)) (lf 70926084087873)) (node (node (lf 10671579287) (lf 7822194189957278826520) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697964) (lf 1153051258992459884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429734148749317144620) (lf 114361826410556) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3211569)) (node (node (lf 15503581351) (lf 1035937876733116456) (lf 15503581351) (lf 15503581351)) (node (lf 117661167575174) (lf 8707800026287440527368) (lf 117661167575174) (lf 117661167575174)) (lf 132507191877809) (lf 3342701))) (node (node (node (lf 1188963496369373188) (lf 1117015862219309152) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 9150621013826612281444) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794203) (lf 6936714440123032567822) (lf 1794203) (lf 1794203)) (lf 68727329366077)) (node (node (lf 14429708439) (lf 125356405981236) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 891811143516471332) (lf 12953526453) (lf 12953526453)) (node (lf 7315693605) (lf 8117504225823265783834) (lf 7315693605) (lf 7315693605)) (lf 9482770506746634698944)) (node (node (lf 15100780697) (lf 6862963500321660567580) (lf 15100780697) (lf 15100780697)) (node (lf 17114341567) (lf 78074452492296) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399415980) (lf 140752253354076) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3522875)) (node (node (lf 97318121824393) (lf 900815594528817196) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794187) (lf 8707502790911056789516) (lf 1794187) (lf 1794187)) (lf 2007219) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 14362435670) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 9150620983040286703660) (lf 59926403915789) (lf 59926403915789)) (node (lf 16107962577) (lf 96766418878476) (lf 16107962577) (lf 16107962577)) (lf 16980549861)) (node (node (lf 1155085) (lf 136349911810076) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880040) (lf 806222408020246540) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1135030266232520916) (lf 7305757407988951777294) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345131228)) (node (node (lf 8043618172539944263818) (lf 15436677222) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004372998078618) (lf 15972810803) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365720617126) (lf 8117360116132747804708) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293453)) (node (node (lf 88255274378863047984037892) (lf 9150539910550412492830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 6936714436824497684488) (lf 12953559225) (lf 12953559225)) (node (lf 1144046262788341934) (lf 8781641074365243818044) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 1080949681804935196) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 8855301948771138011194) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839151175) (lf 8781496932788888633356) (lf 5839151175) (lf 5839151175)) (lf 1056889)) (node (node (lf 86871016292486) (lf 126455112319016) (lf 86871016292486) (lf 86871016292486)) (node (lf 846777897163571364) (lf 1112519959240359948) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139653010866334) (lf 9445795893325266255886) (lf 139653010866334) (lf 139653010866334)) (lf 2105473)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311901) (lf 1071965574978715718) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 8781641061171104284708) (lf 1925227) (lf 1925227)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 9371729708147047514152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15302459524) (lf 7674638242969750470664) (lf 15302459524) (lf 15302459524)) (node (lf 70926084186193) (lf 8781713149551467921500) (lf 70926084186193) (lf 70926084186193)) (lf 3342685))) (node (node (node (lf 10134560903) (lf 109963243511860) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 1135039060915486832) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248285167640) (lf 6051225688587089690638) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 17114816747)) (node (node (lf 10182981059645553180690) (lf 98967723868206) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 2023615) (lf 1071955127135223822) (lf 2023615) (lf 2023615)) (node (lf 17248821457) (lf 7674638252865355120666) (lf 17248821457) (lf 17248821457)) (lf 141304359002361)) (node (node (lf 10671546511) (lf 1117002668952191000) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808193998979228) (lf 6051162634893771505672) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132507057873125) (lf 140750105870396) (lf 132507057873125) (lf 132507057873125)) (lf 3424565)) (node (node (lf 22542605918217) (lf 9150593959243499175976) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 8781641045777941495816) (lf 14027399367) (lf 14027399367)) (lf 141303419117745) (lf 3309935))) (node (node (node (lf 110511187370119) (lf 1135043454868357240) (lf 110511187370119) (lf 110511187370119)) (node (lf 11215908654132681343016) (lf 806221308240166920) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057755) (lf 8707601871202370748430) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672121417788)) (node (node (lf 204823) (lf 105565599039546) (lf 204823) (lf 204823)) (node (lf 12953526441) (lf 1062947929356861476) (lf 12953526441) (lf 12953526441)) (node (lf 15369789605) (lf 8781641055673546145818) (lf 15369789605) (lf 15369789605)) (lf 3195139)) (node (node (lf 123155906789528) (lf 7084360458003596869660) (lf 123155906789528) (lf 123155906789528)) (node (lf 12819226783) (lf 7674485120582419595272) (lf 12819226783) (lf 12819226783)) (node (lf 62129856897071) (lf 8707709976285125509168) (lf 62129856897071) (lf 62129856897071)) (lf 3350935)) (node (node (lf 101716705222793) (lf 8855247897879028072492) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449747535) (lf 84671790792716) (lf 7449747535) (lf 7449747535)) (lf 2056419) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 3309953) (lf 90119) (lf 90119)) (node (lf 828759099802173576) (lf 9298023798844391161900) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1712209) (lf 8117261023746805940236) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 900803497552822404) (lf 136349643374616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 738665109102297096) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 108861181181966) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180221)) (node (node (lf 10268893321) (lf 131953878499386) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 16577331248) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260004) (lf 96768029491236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3383707)) (node (node (lf 10699552943005363372067) (lf 8855446047466539712540) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 70922862567473) (lf 6051225685288554807304) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507192090855) (lf 8117504237917893689392) (lf 132507192090855) (lf 132507192090855)) (lf 3547567))) (node (node (node (lf 1335435) (lf 16107266160) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 1117002670428586030) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 129751768203276) (lf 14698586323) (lf 14698586323)) (lf 16443416757)) (node (node (lf 95118293049477) (lf 125354929586206) (lf 95118293049477) (lf 95118293049477)) (node (lf 417811) (lf 792710503654096908) (lf 417811) (lf 417811)) (node (lf 15101288663) (lf 8707754993589701623822) (lf 15101288663) (lf 15101288663)) (lf 9445872510601273245884)) (node (node (lf 4093878299) (lf 123159530176596) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 1112497971423395888) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121098343) (lf 8707709969688055742500) (lf 8121098343) (lf 8121098343)) (lf 3293455)) (node (node (lf 99517413499043) (lf 8264916056523206393896) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695665) (lf 8781388844198808289288) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856946257) (lf 8707854103567829532742) (lf 62129856946257) (lf 62129856946257)) (lf 3293521))) (node (node (node (lf 1105927) (lf 1008898684836642856) (lf 1105927) (lf 1105927)) (node (lf 61027123601455) (lf 8855473088855513284672) (lf 61027123601455) (lf 61027123601455)) (node (lf 1108003719927611542) (lf 9445624755439914237964) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905708437688)) (node (node (lf 188435) (lf 102266124582956) (lf 188435) (lf 188435)) (node (lf 93696104730989123072213014) (lf 12013649934) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010313297) (lf 8781388854094412939290) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187765) (lf 1071971067906097203) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846266603) (lf 108863462883376) (lf 16846266603) (lf 16846266603)) (lf 3309861)) (node (node (lf 6912532515) (lf 7822257249148155150376) (lf 6912532515) (lf 6912532515)) (node (lf 12027664488512300269574) (lf 8781496930589865377800) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7583965233) (lf 3228009))) (node (node (node (lf 13355835527) (lf 1135012668542779456) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731410574) (lf 9150593984532266614870) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107586587) (lf 7674539167076483022862) (lf 6107586587) (lf 6107586587)) (lf 2072701)) (node (node (lf 5838725143) (lf 126455514972206) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 936847139119169562) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 8117414153830718210074) (lf 15772475619) (lf 15772475619)) (lf 141304358969537)) (node (node (lf 10671579279) (lf 9150548914451132366872) (lf 10671579279) (lf 10671579279)) (node (lf 4228341791) (lf 7674476113383164837896) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639725) (lf 140750776959046) (lf 139104127639725) (lf 139104127639725)) (lf 3473719)) (node (node (lf 3825541157) (lf 9150611973642008690728) (lf 3825541157) (lf 3825541157)) (node (lf 745551) (lf 6051171644292049518604) (lf 745551) (lf 745551)) (lf 1153054011597390000) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 8486511174787770613804) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890756686) (lf 6493992581253686394892) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8121131061)) (node (node (lf 900812294652502148) (lf 102265050841116) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030833321) (lf 806241099449761800) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441811996) (lf 130851414065166) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 16577511494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 120957285662756) (lf 6912794663) (lf 6912794663)) (lf 3260681)) (node (node (lf 1351717) (lf 9150620974244193681436) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705568816) (lf 7305604282303086018568) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 132507192058031) (lf 8781641067768174051376) (lf 132507192058031) (lf 132507192058031)) (lf 3260743))) (node (node (node (lf 872488965) (lf 17046790270) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 8855274923874838855732) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 7674638245168773726220) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 94568470126730) (lf 98967321215016) (lf 94568470126730) (lf 94568470126730)) (node (lf 1466515) (lf 1112497969007476748) (lf 1466515) (lf 1466515)) (node (lf 17114603679) (lf 8707800029585975410702) (lf 17114603679) (lf 17114603679)) (lf 17249067259)) (node (node (lf 51131384569883) (lf 136353804124246) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 1112497972228702268) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584129065) (lf 8781541981979301953572) (lf 7584129065) (lf 7584129065)) (lf 3227925)) (node (node (lf 125905692598437) (lf 9150359772062875484200) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 108860778528776) (lf 581699) (lf 581699)) (node (lf 7584210993) (lf 9445795924111591833670) (lf 7584210993) (lf 7584210993)) (lf 3227993))) (node (node (node (lf 4764803079) (lf 864785695783780396) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567662002214) (lf 1080987069293920352) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967255) (lf 9445669791436188024844) (lf 8120967255) (lf 8120967255)) (lf 8389615707)) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 1112497969141694478) (lf 1515671) (lf 1515671)) (node (lf 1843421) (lf 108861986488346) (lf 1843421) (lf 1843421)) (lf 70926621089889)) (node (node (lf 17044242358287) (lf 139654620758136) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971869) (lf 1112518865097424988) (lf 139100905971869) (lf 139100905971869)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613)) (lf 3457327)) (node (node (lf 15503532199) (lf 9371810772940340330536) (lf 15503532199) (lf 15503532199)) (node (lf 118210990497927) (lf 8781541966586139164680) (lf 118210990497927) (lf 118210990497927)) (lf 132507192107185) (lf 3244397))) (node (node (node (lf 1122313) (lf 1008922874092453972) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 9298194964217533874272) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853147) (lf 9445426598155821203470) (lf 14832853147) (lf 14832853147)) (lf 70926889492541)) (node (node (lf 10671546515) (lf 139649654702126) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 12013830180) (lf 3825541145) (lf 3825541145)) (node (lf 7315693667) (lf 8707755000186771390490) (lf 7315693667) (lf 7315693667)) (lf 9482770506747171700960)) (node (node (lf 12953313437) (lf 8486258964412544385052) (lf 12953313437) (lf 12953313437)) (node (lf 12953575611) (lf 9445363544462503018504) (lf 12953575611) (lf 12953575611)) (node (lf 139104127590573) (lf 140751448047696) (lf 139104127590573) (lf 139104127590573)) (lf 3309881)) (node (node (lf 3825541129) (lf 9371981909726180720680) (lf 3825541129) (lf 3825541129)) (node (lf 876635) (lf 7305550241306580729868) (lf 876635) (lf 876635)) (lf 2056437) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 12886040640) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 9150611975841031946284) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429430984) (lf 8707601870102859120652) (lf 131956429430984) (lf 131956429430984)) (lf 16712114405)) (node (node (lf 1155211) (lf 123155772080156) (lf 1155211) (lf 1155211)) (node (lf 8855301943827497320616) (lf 1062947927477813256) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218709) (lf 8117360104038119899150) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527037)) (node (node (lf 120407194820755) (lf 139650862661696) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004373065261234) (lf 16577691740) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1108016365720846534) (lf 6936768495413189017636) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195149)) (node (node (lf 55528357437477) (lf 8264898036627138740254) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 9445426594857286320136) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144046262788374758) (lf 8781541995173441486908) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 1116976279800709144) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877965025444) (lf 8855473082258443518004) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16443482325) (lf 9445525676248111906828) (lf 16443482325) (lf 16443482325)) (lf 2023639)) (node (node (lf 9961593105863866925062) (lf 117659019165736) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 1062947927746248716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139653010899158) (lf 8781641049076476379150) (lf 139653010899158) (lf 139653010899158)) (lf 17114816751)) (node (node (lf 51131384569869) (lf 136354475212896) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 1112510067527876678) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621357445350457384) (lf 8781587017975575740452) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3195163)) (node (node (lf 125906229436549) (lf 8264925063722461151272) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369576581) (lf 130851011411976) (lf 15369576581) (lf 15369576581)) (node (lf 8657969261) (lf 9445723872015111913552) (lf 8657969261) (lf 8657969261)) (lf 3244381))) (node (node (node (lf 4764917767) (lf 1080958477897957420) (lf 4764917767) (lf 4764917767)) (node (lf 105015240155279) (lf 1080990367828803686) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510256153) (lf 8781713105571002810380) (lf 6510256153) (lf 6510256153)) (lf 16980599019)) (node (node (lf 5704687641) (lf 136350985551916) (lf 5704687641) (lf 5704687641)) (node (lf 1466519) (lf 1112503466699915278) (lf 1466519) (lf 1466519)) (node (lf 141302345474257) (lf 130852219371546) (lf 141302345474257) (lf 141302345474257)) (lf 116061638510497148659695712)) (node (node (lf 10671579279) (lf 8264916047727113371672) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401697948) (lf 1153057310131617900) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314407980) (lf 120958896275516) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244337)) (node (node (lf 15503515783) (lf 1080973873006903336) (lf 15503515783) (lf 15503515783)) (node (lf 126457260597382) (lf 8781587002582412951560) (lf 126457260597382) (lf 126457260597382)) (lf 141303419347153) (lf 3162479))) (node (node (node (lf 1188972292462395396) (lf 1135030260728823904) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695688745) (lf 9150666049822886068324) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569883) (lf 7305649321597894688782) (lf 14698569883) (lf 14698569883)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 131953475846196) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 1112497970618089508) (lf 12416622761) (lf 12416622761)) (node (lf 13134604257418382426148) (lf 8707800036183045177370) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 9482770504547611443392)) (node (node (lf 15101075613) (lf 7084324429206577840156) (lf 15101075613) (lf 15101075613)) (node (lf 12819325103) (lf 6493893499862860808200) (lf 12819325103) (lf 12819325103)) (node (lf 1135037413930598572) (lf 130857722298476) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195197)) (node (node (lf 101716705222821) (lf 6862999537914772619308) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925259) (lf 8781289767206029213708) (lf 1925259) (lf 1925259)) (lf 2056439) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 15033524320) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 9371981911925203976236) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429430984) (lf 103363488743436) (lf 131956429430984) (lf 131956429430984)) (lf 16980549845)) (node (node (lf 1206980094170578948) (lf 138548935098396) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1080969475564863656) (lf 806234502648332300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1008927827197329564) (lf 8117414147233648443406) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513900345131196)) (node (node (lf 8043618171440365453450) (lf 16107765872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 15973376110) (lf 1548349) (lf 1548349)) (node (lf 9076870067985174806694) (lf 8707655926492527198244) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326221)) (node (node (lf 88255274414894044026257412) (lf 8412724190796216795166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 7305649318299359805448) (lf 12953559217) (lf 12953559217)) (node (lf 1144045712696983726) (lf 8117504250012521594950) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178833))) (node (node (node (lf 1122437) (lf 774711504212951080) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 8412670162993851039802) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 7674737324360576057356) (lf 5839052823) (lf 5839052823)) (lf 991289)) (node (node (lf 95667109314694) (lf 131952670539816) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098981675520925874) (lf 1153019920293822476) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139652608213150) (lf 9445804900524521013262) (lf 139652608213150) (lf 139652608213150)) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 131956697071716) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 1112519963132674118) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449976939) (lf 9445723847825856102436) (lf 7449976939) (lf 7449976939)) (lf 3490079)) (node (node (lf 8412526037914533249156) (lf 6862999535715749363752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125358554284164) (lf 8117360100739585015816) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084186161) (lf 9445795936206219739228) (lf 70926084186161) (lf 70926084186161)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 1116991672963498036) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 1135043458961997944) (lf 131404458745999) (lf 131404458745999)) (node (lf 1549304248956256280) (lf 84671925010446) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 17114816699)) (node (node (lf 10182981059645284696068) (lf 102266258800686) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1368215) (lf 1112519959374577678) (lf 1368215) (lf 1368215)) (node (lf 7181475939) (lf 8117360110635189665818) (lf 7181475939) (lf 7181475939)) (lf 141304359002353)) (node (node (lf 1302679) (lf 7896161310237346398232) (lf 1302679) (lf 1302679)) (node (lf 4362592315) (lf 76974940848136) (lf 4362592315) (lf 4362592315)) (node (lf 139104396091627) (lf 114362497499206) (lf 139104396091627) (lf 139104396091627)) (lf 3522869)) (node (node (lf 2751782921) (lf 9298167911833444024360) (lf 2751782921) (lf 2751782921)) (node (lf 13490512009) (lf 8781713103371979554824) (lf 13490512009) (lf 13490512009)) (lf 1153054011731837136) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 1144050654123114616) (lf 110512261111943) (lf 110512261111943)) (node (lf 11216124826914795126824) (lf 1112466082901360648) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725987057749) (lf 8781388847497343172622) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 1677910025) (lf 116560715481146) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 1071955128611618852) (lf 12953526425) (lf 12953526425)) (node (lf 16443613413) (lf 9445723842328297963546) (lf 16443613413) (lf 16443613413)) (lf 3227907)) (node (node (lf 1008911880251736216) (lf 8412526031313100505116) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17114325167) (lf 8117206978352254140424) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 7674737344151785357360) (lf 69826438291503) (lf 69826438291503)) (lf 3375425)) (node (node (lf 6789194545579406164104) (lf 9297969755648862617644) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 6493947545257412608012) (lf 5436465167) (lf 5436465167)) (lf 2056403) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p28683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a4c2ab818303021f2c3e687cf01f6048c09c87ed0fde1fa467887350eaa1cbc064803101b20a0419081129dd3358c7668c209dcf3b947738ed91b5e3b346234ee79b5a3b346224ee581323b0400b80bc9dc71f446fc848a9dc311a425d4edf8fde1d54140823f01813b765e78bd11db311a43588ed89db711a476cc4cd09753b5e6a98ed5842a358a769c4cf028a11a425d849f09421adc768c61f0d3d3b1e04b8ec69d9f026476347a587d21e942ab87cd0fde1e847644ecd805e3aca3d2c3ff194e365404c83871d9a02f400b8ec11b4e131c3d24ecd813236541368c431d7a1fbc3aa8281050608fc0ed80c30042005c011805b179a00bc0f080a11a5a1c743df877b1d96048c09b812b1b4e1a9c6774ecb868a0ac411d81b89d9313242094ebd81323af4763c05b01791e966ca813507ce122c3dc87db0f4a104a762c71f0efa1ea42094ec39b321ac46cb4ec181323afe0a280aa9d7b1c5c3e683e90aae2f346218ebb805e028275cc4131d6f0a0c75ace8d0f4d3ace1f48e9c9d6318dc31984be9d5f18dc31984b69d5b0b5430285189d57027c38a87170fda1fbc39a870b0222002403b4ea9828e0612753c02f00ed1ce63ed87389d4b1ac425d4ea380c20f7c1eb4ea184c2167a74fc1e31c0d3a7674780a09d37088414a4e998cee087c09b8e978aae37340514e959d021eea749c39907520b8a748c2af055a00aa747cdcd0aad381601781ed1c093a363df87589d17058c25c4e898f521ef420583e709113a1e6e383d682bb05740b082e29d0b00fc1de4e83806a02946e685549d031efc3e94e3787e612e22c4c58907f10c16182820691030aa417c82be90fb15ac0da8236862b026c155831490d3174420e486790fa220443386bf10d1220636286cb110121de03a87218e421fb4384486590ca21dc71b88749caf395c4154e7f899e128273ec0491cf7028473cc7170fde1c2c03a4e77814239d62058e738e3e1df43d4431586f20c52738c375075939be3f4870c9cdb20ac364881e9c3f18c470f481d8c7a20aa324c6310c9120263f787cc861f20ac18788088c8b0c1c32240e9804e006400f80ed01d10c3e229881c85470a8c087830e9cd70a8c18747f98efe1fec3fc486590ee2192734c0c90221399e3c487ca9ccb04446e787149cc703d4730c425088d20c6429885908b620c272fc78d0fd21c923c2c7850f0e1fda3aec7eb0eb91dc63fd87709cbb0df4130482f902e20ac362882e90e70dc40e5828704c1190e318864290c30dfc2cc46d58daa21cc43d86d310c51b5636a8e5d0d9e218272ec6d10da621ca722c61d1c89391e04b8e469cb71b4c40b4e1385fa0dd414983ac90f321e47094e4d8c420b0270cc151058e386439e48799c9a21e2603c135180d395614a85cf04d51d7e1bd8e548e0b1c143af4e5985520d3417a8621057d395e41686cb102d395604d82ab0cbe0c72729c56d0d4521e643486d310f1394630e86a09c9f06fc11e42c385520b0a726c6c30d8a218271fc09b055638fa725c6550d3d392615482f5057d391e2b6823a9c8b15a434f48779c8a21dc36588609c8b1b2436988669c8718843504e418e0a1e1271fc36f06291f86318861b05f6190a383c7070fc217aa71ec4e30a351d863838761058d38ee31282c08dab219436a88749b8b0aac6e242c185520b0243fcd4d043a307243ec87d10fe1b044324e39843e3512186c2a30619371632f8dc49c6f1b3443e42678caa1aea132c26505b2099a4acc3031c6d25564ac845512a938de076810a9c6b06240ec47318fb61cc2353c46f02350af615482bc8d471a9c2f786a29c6718c430b89669c63187435285fd0a0d38be15583149c5718c47154ddd8c3e1a921c7c361071e0b1c6ee877e92c318c44b04e2d8c6a074c2748518939f17bc2ff8438939b273c4e586c3139938ae18286190c8d38a60a280430155389e18182069c4b01046fe47c982ca0b8a380c7010f9102b604b8231008202b2711c2fd040e388616c83ac9c3f0c043244e1d80860ef270dc2c70e9a38663f587649c2b18c470a4e17812e010c0564e15860a1922709c87f10ea1b1c4324e1185fa0c0c0c14e0f8a761f343f787c492d3088c056480190021d3e3ef874e8413073c28e420384060b341044967860a191a074c0eb01d212e44b1c3f50055112e225896312ce11244b44965860e19224b0c3070c8d112e4af8965089625824afc44f08aa257a706c099017d382e0ea84e30a31382630b86409c0f00dc1078e058142380e13f8e018e2e1fbc3aa4dff813202f405f8089010e03d41be83031b8d37f604b80ac9bf71c6c6fcc7db0f7137de21386089beb00cc0f480769be7150c1fc4df18bb610723a3c7bf0e8d37be23886089bdb17342a185729bd701546f4c249016d379e23a83f89b9700dc6e580a1812202826f2c1e11bc7013c03b46458c2a191205bc093016d378618182008fc71fd43f147898fda1e226efc5a90aa937763fd87609bb707e40444dd980aa02da6ebc5cd083537562868a089ba71fb43904dd1820e0b8a6e7c7ed0e6937363e987bf0e39372e0ce87458e321fa43a24dc989ea15526e3c635039e0b8a6e2c37b06390c661bd865f063129e618180ed088e042c030808307ad07262be81c9049d27c64f88a790a5e27aa4f8c5210a4a27c26e1c1cf0a3106b60d181ad0055) (ReplayFast.packedGroup 6 0x313409883e907f610046dc8215189a058c7678bd7005e028438e87bf0fa6155427687190fd21cbc38a87ed0e6a1d6476683eb1d3236d404c826d1dce0a04141823f03b6078406188d91a6d3c7621286089dcf10041fd84cf07d60f9c1c18327066e3b9c67c813d0d4e05fc06280fb01b13b8e77185569e3707b46f14f198cee35a23e0c02303791cfe3e0873e9e2f0fec2018c889e2b13b42aa4f1388661222788c4891e1f1ed43d04f0989da10bc1e043078f9a1fbc3d040b39aa602cc1838d610cee358a782c70b0e5b1fbc396470d8fd21c3403d4f01886e10d47254efd808a0f0276ec49d086e2cde21a8ee8860f0c1c0598667099611a42508145166d398e76c86b1096e33c631b8e62966f2cdc05983071de233c46b14e69896e18dc07a844699e319bc33384cb08d2127421784a102460fac1f3813d086a3b740a6873b083a0f8c678857b0ba23bf46238bd11dfe07b47554cf187d633c473480c90e6a1fb438a872b1dfe029406d810116c93bfe01a803116c93b76265846904da3ac425c8447059e0b6c0768edd075a060a77dc7e90e5d33c6632840519e13b9e06481129dbb132c23484b91d62199c24e8425088e03b425d841d0dd2060a752c1cb04c52f260f68b3b820201ee018807a966b026459a4b37860e02cc33384cb08d2127404c84690996058c59aceb1097202f42128ee6862f0aac18b43079abe2f2405983ff07fa3bec7528edd012e199c0b180c1017a01940318b350cee2cec59c8dad060e36ba59ac163166a2cdc6d48dab060f3a4c12f84d50d621bcc0c1830705c53bee5e480b30cce051473fc4691cfd3ba672583f89cc318dc7304e4b8a9615243044bc981660fac1f48bc91c96358474c8d629dbf058c46d4edd8cde3b5e3388da69dab02640604ea5994e19dc6524e4b988619dc6204bc981663bc433383eb07ce11a426784a1093a048c09e842f179230fc7528cea979311a477883eb07fe0ff47258ca717de32a4632866f014632ac38a88db0fda05345e44e4b87fa3bc41f583e71c9619bc6218cef1d4b028c01a80c90e2a1c643f687e90e6a1cbc7524e4b82c63b3c23483eb07ce392c76e80a3005e1c5438c87ed0fd21cd43978ed71db23b546794ed787d60f9c6788ed581923a96089832d01c1236600b802311b1392e62388db1889236611d81bc816702cc6a948c988d23b6472584ba81673b5405947a5898a121a39dc4d9083102ce3d284d3083a23243d2873b1d4a3b5c2028edf0ba21a8c46c809704da0fa411b80410156048c09c8ee90f961f343f687ef0e6a1d5477d80b31cd2333a77dc281070e359a76fc3e907ce36b46d48557026a3b7a76bc09704da051477f4ea587d20f9c65385570fa21f6c3dc8e291d4a32923d2c8c90f4a0fa41f38da10aae1f443ed87b91c52367c752c1351e0d38a604b8e2891b7135475248c98e761e9476b8efb1e0210147828f0f1191235635c84ba919309b411d8f09101e235446c88c90d7a1a8c26c88cf1c3e235c36188db08d21622787c7a50e763b5c7808405070e3c22782cf051e1b1364785c3e308313c26136823b11aa35942e88d669e07162c1fc4f01994e3c0c5f74efb9ac630847668bae9df31ac42cd4495892a0fe276bcc3f02623bea32dc65b062d3af601d80aa9b2b04e40554bc98e6a39a24e4c7550eef1fbc3bb49c393920c844e1473b813209b475e8f0117923af46ca83e91df205340ab8ce51cd23b5c39d85570efa1f5277cc09907d20f9c77280bd1b26005c6fe820b0aae3b7e3e88ec78fb61ee47834bc99d7a02641368f0102c62f22434c4dd10d12f263d28ebd1df202641f48ec71dca02f40608047047e2f2477483e70f9a1f443f787db0eaa1ee414083871dbe130426e848b1b553b7e3e687ef0eaa0a041c1818301f60f9c3e687d10fde1f6c38587b91dbe2f2c783c43309193b7e018807497933b947638ef907d60fa41f38da11dbe2f246cf855707061f2c3e787d10fda1fa43ed87350e5e1ee424584c10302060c09c80fb19d6032401881130642036275ecebd1b2a30e410b8f03806a3aca75ec7a51e06048c778809902c63af476787ef0eaa3c1c26980c1030208fc1c182809e0f368461f8ecd17913c161f583e91b5a311474c8da89e071e947788efb01320fac1f4816309a63af405e80c11d9e1fbc023823f0e161d54140827f0706060c07d8f030aae1f4c3df871d014607b45b24f0398862f3401780749e03048c77fc0ab015e010411b4efd99e217446794edf9df202641f48edf1b413bee1f583e91b423a5c61f4ef98416083410a8e251a593b7e2ab8edf0f993bde3aa81ed04fd3bd6268841c9de71f6c3bc4ef1842a084c6214eef8efa1c7a3d2c7a507fe321a3d2c1630f4939a61f583e71cd11ed63f787b49dd3155c6b14b3d802e008c76547a587fe0ff476b83e907ce1e9459e8ca9194e32ac64e8ed90d62155c65287d10fb61ee426a84bb08ea319409784c309153b0e0ed80849b3313b41e04b3d87fa3b5c3d28099167a36645978ec309aa3ba259ec09907fa3b5c3d28ecf167a2f3c5498bd109aa1ac4774c4bb097a11c405e8ee780c6111a59ecb3d07fa3b5c3d28ee7080e09b435185e712952cf61fe8ed70132135477480bd01820194031823f167a1ac425d8eed897a3bae2388b3f8c6e111a59ec3eb07d20f9c59f8dad167a)) (q (ReplayFast.packedGroup 6 0x44a790c50d07913c7e1e485831e371f743c84ead807a3ab278cc04900e93ab60fc80849d2f19b426289889d0700bc04f4e6584b638326ffc0490169365610b8eba94f3085c3fd496984b63b524afc049016d201e5a287fb806a02823fac65f06f60c5a3f9c2491bb11fbe29f82490b091fb62678ee083fb07d40fe82e28fd701541e347e980ce02f23f3c43b078d1f2607587c88fcb016c6ff44478bee111a3efc0911d051f6e2128a788faf00d473247c787f63a5a3dfc3fb08191ec610a8d948f2f025c4b4478788b6257a355c62b0d550f2e1d783ca8227025408943c5875e0f121e4c3af0791044604a81108173024c05c42b785420ada05dc093017502d604980b4878f0ebc1e3409f8122027a051c0910145029604880a48cb70aac32d47758f0e1dd23bec7eb0f2d1bf63f586fc8e071df438147498efa1d22399c77d0e651ca63be872888471fbc211476d8fde1db200ac7ef00291d0e3f78742830f1f7c0c347af8fea1fca3b9c7f50ee51d2e3fd874a85e71efc17947ad8f7e201a3bdc7bf0ef51e563ed87948f571f6c3d846ff8fd21bfa3cec7e90f8d1e6e3f487ae8f1b1fa43c647678fda1d9a37dc7ed0df51e663f687d68bd71f9c2f547978fca17aa211c7ab08451e563d6842287e31e6c1f8476f8f320fc23b6c79707e11da63ce83f08ecf1e541f842f38ede0bca3b2c76d05e50b1e3b482c68e831d9c16346fd8eca0b1a0c3c741030d005637e80148e071c0c00a46ff8dfe005237dc6fb002938f609c80aa9bb3100c0498dd88c8b18c432242678c66099a709c6351c791ba63748e128d4f026c35349658c622592704c6311c11259e31889669c1718d470542098c6a082208ec09b0239046604d8118823f026c08f412181360482061c09901850c76155831c86370aac18d46bb8c661aea08dc09b023502be04b80ae8153025c05446478c62191a320c6310c81034e15780d2857f0aa415f451b8c6a146a28fc6350a3d145e31a85169b8718d46e145198c6a146228ec6350a390636156818c817b026405e40ab812e02aa2fdc5fb1d5939960488125019239940524f17808a10dc28283c09b7711b46dd4ef78c7a2522773c10903fa02123eec7bf0fb93b961f283bc9d1711a42678e8a9dc701747714e9781223a5a771c05f05c53afe04b8ebe9da714fc2c24ecd8a1a14d2765c469099e12e23b1c0310ec53af604b81451d793a5e0178e969d5704043d480750e271df43894e97813e1c7e38f877d0f5210323f1c17312251c5e38b87ef0e161d8e0808074811f0874684408d811a005c047461d8c3a1a7a26bc4d70839097633b848a8387013c75341bb858e17ac3f18762803b070c00e81ba817f0264032825d017d36ee23586088ed70b1c3c3876a9b3317046b147378fde1cda6cac217183d2f663858b458fde1c5a59ec0311bc5243e10b8d58920f01141de4905805e3c6a463c135024e31a218cc2ab063121f6234849e8fa7115c24647cd8cee155a3e2c02f03da028470082828f7300bc7554759900a1b6a0d1c1a304011cbe1f483e70cee3b8a223c5fd0a96146c2cf43eb922e243c3618912818319bc33b8cb8816702cc1fd8d550166030478b433d9db23b4a060c16301660fec7678bb101660fec2008d6d07d602cc1fd8ee701320cf4060823f1dca0fa414087550fde1f346b585570cde19dc3978db687d7026419e80bd002e3654060825f01660fec773838707d6111a397c099017a018c26a86b11dda3b7a1f5ce2f047e09b41f483eb0e5e155a223c099017a018c5a28dbb09aa1ac476f84bd08e2111a397c7cd0fde3bda1f5c327066e231c48388f1046e163c0d5887d120a22c42928902867b058c059872f07f63b3c1f58735067a04c45b34735826204d4624433d867a1ee42348ed90eb21cd23dcc13118951d6677383e90cde155c76687d50eb21d6e3be875a8ef306040be82ff07591d660918ee701320a0411f80c30042046c0938c048e6b04c4627433d9d9e0e1c19e8b6717b204dc76c8bd2867b0cf41c38ee70e6a1d6476681371b651d666248c4f025e3b7c23a8c048e6b3b646278ecd1b750fae76780b307f61cbc77383eb07d21cd45b38bd50eb23a645e947599d9e0fac1f48ed917b219bc74b473581661ee439a83fb1dce026413683eb0ef2312c051871d0f7e1d643bd8281050608fc0ed81e1018634d400b80231e3e3b2a3bcc0b30f721cd41fd8ee7013209b41f4877907f63c6239ac3fb0e5e3b9c04c826d07d6133c2348ed91d621f145a18c4b01461c743df87590ef60a04141823f03b607840618d35002e008c39a8eca8f8b0fec773809904da0fa43e287799d9a155c3e687d10fde1f6c3aa877905020a0c11f81db03c2030c59e8c128f8b0fec04c86670cde2d3476e47b99d9e02cc1fd872f1dce02641f583e90fa61ee45b38bd31d322f523dcc0b301321cbc1fd8ee71d9e1f4c1c383831e3e35ac05983fb07d20f9c2ab87cd0fa21fbc3ed870b0f8a1ee47668c49091a10bc62784d50d623b7c2398d990d4a18740f68de3005a0f026ccc6f30c7207b46f1853b005a366278fc3fb07d63c8433b8f1f18953c861fd83eb18923c7e01780a30e2e1fbc3858f1a8fa70e1c1fd87d31db22f62773c2151ad5236607d80da8fa70e1c1fd84cf08d23b647588dbb189e2d3476687358cce3b72397c40107f6) (ReplayFast.packedGroup 6 0x1dc43f84a598a6614a452c50bf87fe324a85ec3f3217718d43198596a17301540248bbaa16f00cc85ac04900ed299e09580a294c701248374a6187ea0b5c0368e908f0f0a043a98dd88897112c3c38a6108a211345324a6194c6115c533478788b21e1c2298a60a167171c3df50b18ba2105a857c433214542b629f83fd0ecd42ae2e0840ea153085c2d48556a14f053425c50a5825a119408850a38266421c6fd8488a1430ffc6ff509f80aa0f2284ec37d04c5426e261840aa13300ec7fc4e8f9d1e029284bc13d0d4d425623a815b09711f9601f83df0fc93d562328f54a1270f8420c509182ae02f2847c1571d9d4236739840ea1171e84844cb45210f00d4099809ea10b013c1e3508383aa1462840c475023919660158e9103a20b8a32bc6570cb20fe212fc017004607020b0c25f02c23b52719c145093d0efe7198e2b077d41fe37b86f50c2a259a80fc03709ea407a83ec4d9083941ee0338e0c8dbf1b7c1bf859104cd41e63608365071541de1b1838aa0eb162435d50738c42220252aca5513b2275429189d294ab2954298852b14a5295652c852514a941c62e087bea0df0ffc20687a9016d41b62a18574a0d711a41fc4ee5808a3b92834c037043a0282833c5cf0b3141961fe85ad08191dbe1d7876ea0c7143482e5061809e417e79085ad20b1417629b905b8e021e4282cd0290f7d16c626385b10811415e71b84b707021aea82ac4690971414e09e846f093d41462668f56a09f3bbc744504da056102a825c4650f6e1222824ce6f0ec5411e02787629ea73d4c3844fb58af215cc32b8fb4a08b00d409280c9013e1c5438c90438f123bec8205039827a40e2820c3c71fe2114406d503f82c602f281ec163030140ee301854ca073056c0c05037893a40d62a38545086e40ce21a86089d5700c475550318202036a817c3ab053d1ea639487a88e931d243ea502d8b7240b23b7cf210a7e1dba816c0331f961efc815c7130f51409e35884bc8f8f0fec81387c6a04b1a3c24e4fdd8a063f72772c5031dc9407638e87150e8e1e241e485290a4206727dcc3fb005e40747dc9024a0531e343d15025809e1c2c3c59024a02739940329012a04f013c04f87150e321e247379025879214a40e1502390121552810c02f203f15546e680a0a03b00bc80dc7bf203339cc050501788ca1db280ac16312d1404e4b4825b02ba0e940fb8294a0231034403c8070f411d4e6e98752a01f138c1eb500d9ba63ffa805c021011540262a1859aa00f0f9470e416982d202f2802c4e30c11400e23984711fe51da67408768a00307440c64fff80aa100c05a476f8f1a1dba3f2c0610fc937a62028de89ffb0b7c1314fed9fda036a7fdc4a1093e187c32b86089fdb002403a465f8cc23fb21bdc65f06f61aea7fcc22b1bf93fde21284389feb273c2a64ff389f213fc3044ff188920f1a3cbc0430f2d1f961ea87e507ad377e29f8dde9fdf1ccc3de4fed86ee0c5a7f5c42b167d3fa600480da9fcf08fc7064fe5806a027a7f1c46909393f860c482e29fbf018c03282e29e4310047904fdd844a00727edcfb707f13f663fa81209faf008c0df4fd59c963f3a7e9c06b05c53f462a18fcf8136379a7e6c5031ee13f2e0f48de29f9300ec0554fc7846201040544fc5845602ba7e1c20f01413a1e30d82be9497143452543d99d0e0f627e0c1631d9d3efe05f815d1d9d3ef626d84a09f77100428683c49f732d140504fb78a8e3ed62a286089f67189416140df8562037a7d8c3c9047e14242cc4f67807e140c11281f9078200740de862700463d9a7d7c78d0f6d3eb66dd86090a8e0fe27d5c5730aee1a3c2f24fa98c7a1b5a7d3c20311693e9601481bc9f47140c4834f8f841e07847c781c29f430bec15f4f9f8792397c6ec4f9d9d762f6475347178e2e3aea7cdc00b1b9511de23b86089f332f640504f978ae21a546dd83f89f2b3e3c4824f93809e39e60178133020239e404f4f9197b2027a7b8c543044a3dc27c7cbd91d753e363c58b4501493d6e01f8f5a9f171a3c2b84f8987be140c7424e878b9e150c030803f07be3d6c0448109020e3a1c35c82590b350f66030803f07be3d6c74283bb011213e40fa851907b13e1e0f0810100f13e1617b8627057d3e0e1158e169f0305341c181829eff199c2b84f7d808a140c1e04f7b89c614627bcc20311553dde05e806305c53dd638c8e6f16753dce2a18f718b9e15ca7b7c03b1bf93ce62028f389edb189c4404dd1821237427b5c44501f1064e0c986fa8fb73bbc04f43d98fb60f627b4c6271ecf22040424f6589fe15dc30f83c0832f14e40cb853490071cfc40186aa9ec7187c3504f618f121c227afc57709360f027aec42901a53d6e1ef8f5980c2021a7abc6b1096d3d560648129022103ce07780f300553d4e6e980b49ea305140574f4f8cda16fc2ad4f4d89da0ef27a5c3bb1e93188c2834f478072068478480e09e8b01840154f4387e6236a7a0c66d0b7e155a79fcee301093cf602180aa9e771aac3be87fe8e0703840c987029e7301246f447818bfe2cfa3b9c38b0ee61e0279bc59f097a0f2e284843b07953cd60c4802a9e670eac2e9829c9e6314442754f2f87de122a796c4fd0a0a1822795c47511b5390672085ea9e531ac437a4f27820e07f2792c03f00c20f7c0444f238266028a089c4650192))) (q (q (ReplayFast.packedGroup 6 0xc7c86e4d17842e345a530c2171c71023e10f808e89af0b5453044238bba135a034c0691ed50ec61d88422830f0a940c3479587621e52893c03d224d43561b29196a13f100c84f4f2b89b64352693c15b1e55044e094811292a3010c1dd494f85f2349a076c0ed1cc1245e4a789170d9625428f6c39f053d47ae23783f8a3d3134c6f851e788de04f425051d38d36474a430c8610b2d466601e9198a3cb0f8439d40879dc6021a8f1c4e31b854786398870f0ec5477e23484cf093d47762dc840ca3b70f7c74251d987c63a128ebc46d1fe547561fd9112a3a711bc0a084a2a3a304ec188815902313c9e8e880871e4e02228e8c05f00ba37440fe808ca39f056c23a813b023547361198dfca2df087405243c780160f1a6f5c055080645bc6f54ddb807a376a8e5c7a123930ffc84d4e898a1a2512383c2371c2d19ee38387f10cf524b611885768e673a2438987331fd922162918945079a073c4968e2708a622128e3c6190c8147163da880909120fbc2aa51c39f621c228e0c00b033946fe1fe85a708192f66017890517b244428dec3fb237739bc3d1909aa37311a426787eaa093412438c51b7a0562cea827c4c3210e04cc219904ea36b0f7420d51b3807e0f7c1dd51b183d200cc89c5159809245646f451af812601543b751ad8a7e168c2aa51ab8b721efa8d4c3e308353cd60358f348b2b16541fc51a78ca219ea8d2c125025231428d1cc2b043a35e23c2c27b0da2354233cc2ed0c1a0c9c328838b0f0a19e28d0c09b1c5e0c6c16585ef0c8d467e04d8099024a31aa8cec21d1a19466e0a39190a33307e40de46158c2a19028bfc09b22fd465e360864b0d5546561bb859aa327009c00c87e11c2a06fa8a1c40522851d163a2819e82ff133c0bf51918d2612824fbc5cf13ed463e17b862503620b028c5c61b2315014e02880530df9463624d89cf1bb9462e17d86469f63100c7d851898baa41f28c3c6fd0e9a093a8c2c6271c91460e2ec86910ae946061fa84d9093d45fe1bb8e2ea0e7026c04b817520e6052a8bec69b0ae941ce1fa82f9028e0afc8398627093939c640f802a81ef03dc1e78e608dcf0c043738e70a2f716d42094e018502380405251798c7a24da8bbc43b096d45d630c8960a2e7075413451718d6a059425d516f9cbe3c828b6c4c1097544a601d9128a2d709fc1748280a2ab05248aa5169842604dc05151678986103a7e1c0371f8545961ff804903da44d28b1c0a1168a1e8487551618d3218228aec46922b92f2638c8e6f17911ee604887b8a2bf019c015515d899612ea8adc1310149456682487248ea71d4c13f5155808245528abce4b20d508b6020822d1bf9455611680a8a2a701941315151a056104a89bc04f226d453e2698418a26f44dc3df42bd85f20af28a1d143016d453602a8f209e1f3c3c245514b84b641ea8a4c61b11013d4e7a98074a28f0124017840d0f421e7c3d18b451ba639bc74180b500ea048c0a680fb02fd4516080895294a318f42628a508f83005c3e051438e4e1f742c24023804638b41eb4fcb80663f2a8a0c401222544fe2718516a27b01e489dcf0501b13d867b08078a2730ffc024840d226f40ac03b5135881a40ac75341c38f7e40ac0e15133802e37f26f1c04f1bc63d8479051319c06028a897d0890e453aa61cf8ea8a25b050c11380a882ab03340aa811aa2570bdc15e5129828602a2893c1f3031206e2892d08d210d448e1d1839f0bc9448633b853f1d1d447e17c810aa23b0ff42d3840ea237171c20947eb88061faa88cc3fd08191ffe3ff86aa9f6301546e987891f6202da15dc1bd003a062c15d8608a22f08cc05751158992102a853c3dd07711fae3c48dd300aa1fac05a843b214d444e02783c8a223085c050510f9b761272886c3e9043a1552759c2171d65442e05e818300c60194749510987ba0eea3edc48b0fb61ef2883c0d10859441626885d7082d440e30f8438a203058c3f450ff8d2215e287ec469204b133481250fb8b8e381287cc02f21d93f4e0348fd2a1ef00d404f8e730f7d43d62e184128823132420850f380860f02505ca1108b2282a73ace75013d43c60248762a1df03b459f50ed80920ffc826d04d00e93f5e00b8fd6a1d70ff42da840ca1d3012473dc02f1cf5439e44e8455112d43961e490290819438e01481bea1c33f5c04250df807e0f0252cc4030fd528b61ff840a93f31c3438c4977826225ce10c80a4867f052405442f18c520bc407286fc8673020c1f243359e5a3bf2197c339067e0cbc516432b866a0c944b9832112ed0c9619a8325065627e2501c21f1405280652c89d90a4e27524fbc22520d925d60248f5300ed0cd64ba89f7066a280286ec2131c7235321abc2ab05520d5a503c14706b1280e10c8d1093ff437450389ff0642280a86ed0dd14020cb44fc50dd864e0cdc4fb47838e9e1e0a86dc3ff016d21de0248877016d436645d8533127d435e5628049151143560a3869309490d5e0a383a30d260d5a869c79f081943460f182b50341433e2e5906ca19b012402a8b64a19701548374d7d8c6a18cc2cf4d278c4e0b0268bc21f043a345a3fec7fd1afa086468f47fd8426083c69347af8cf61ebc3fe438f84ea07141c740b987fe02e2864c3ff194d02ee02a84030175431e1ff840ca18b0fcc861c5cb0ae11c1638287f6a183) (ReplayFast.packedGroup 6 0x140c0e052ed83f24bb299ec1e916754cee10c8b08a673141c1e0533784b6419e2a190669ceb00d473a4f45855a0abc7a251f588ea47d28fbc05b260542b623791f6801b07a403d4007800e003485646db8c7a1b6a99ac4fd0a9948c610f9230a6670f941dd53318cba1822273c4e70a314cbe2a683f8a65b18943044dfb9bf6123a995c46107f14ca601791eea64f082489f8e2d03794c9610e91eea5cb4b943c853238f4246fa990cf831ae14c7e7e08bb2a63b089c70b531b8f121caa922c2f924894c661f28906a62f013c98ac1011cf54a9e1e18ee4a4031a3c9004195832a1bea2d8c5b1060e4a9a8ebc46b23ad4c4e3b1902b237d4c466dd84cd093a1bd421a86af0c114c3e18581209bc700cc6f1530d8bba10728a0c04f0edf10043b74de383d2378a2d2c66d0b49417628685a303d213d482e91409ec3013c0f48f611e41399e7908e670aa94c2e09a848ea61304d433b848ea60f188416153059f6e4aea3a4c7490aa94c0e01f8e9092e700dc4b953018f96155297fc4e50a9a17bc28352fd8c7a30aa97dce7320c94be61fe85ad20214bde27a89a8a5eb17fc34f47df89ea1f7a0cfc2b5033d1d1609882b50e8a0292979c30724f54bc629b879d8f3a1e8a977caa515460b8a976c03d256d284e15e808c9353284c4d4852b142d4bae0928ce69b3704cc6cd52e98756136c0c252e78a8e1aea972c7dd0b014b8e2d690f6a5c3048408d813b062d4b7e34d926e8fbf087429f85a30fbd45863449160a11b358c10e8d0a94074234050408f811e280a2b1c5630939275e5008a5b14ae14ac4eb52dd826204945c652dba59e3e9222fc4c908bd4b668a68d769407280c6ac52d7898a117a950c1f90f82007475682b125414b5606291cea5a7170c5f052d1880a3d4a967c1f703e20b8a966c1590622071a965c14d1ea54b26232848ca427484c6aa40718332002403880d8a58f2eb410c8b98a58b232c148890ca587133c49b4d9b8262366a951c14d25454a4e2659292a583132c6f852bf87e6128a95ec671091d21f6265887ca5771a6c2bb51158f3e44525c3cba3025a2e1a95cc3750b354ace12a92b287430e8414f52b785520ab40dc52b5829a3ffa959c25905c54ac610f8bac823f047c0688608a4c30aa493052af899a3ca2363c22102823e9435343eb8d520fac36286c7126d4ab60a58184a55704dc0958cf4a46319bc91851f9844247e2954c21d1a253a6e1cf8e9a9c9b0d647268352a54f19b491852a59bf21232951c23f01754a8607d80e2a53f16e486345a58a7e16942a9529d89b2128294dc53f0b46154a94cc1311aa93d4e0248f52a52f0494633529587de121a949c4690fd54a462de9284a51f087c64252318b4a48c2946c23f052949d61cf9274a51701846ed5289856a3552943c6310c661bda942c3ff203103ae0c280eb03014a0e33386f8883f177420f5175a2ea1be2940c66724ff1aa437a527d8a7e169c2ab527b8a7e169c2aa441f89ba107a93cc14d017549de6e88f3ea4eb088414f4b35826e2cd2939c2cd021549c6315862d0b0149be237814109413f8e2658fe2a4db049404f526b8b7a3b228f7c5a723dd1f9e3c487e71d1527e60f089f91f853efe02d84791f7d071e09e921c830f071c0c35269826619b4747526783da378a932c18b00550f2600483c89c07380c8885263841e34b2930c2f505c5497e1078d10a123424471e525d820204a406d525b899e11a446a4e959d2a156a7a8c2371ea1424600b9090a4b32cfc25f5257860e102292ac6370c6612f2929c2150cee156a928c1631db1493e2868536a49b19dc097848aa4971b8c133524982ae425a923c625057d49167b682bf0c42129223cc03d021211e2921c3070ab549061b883aca47f14fc2008766a47b14fc200876ca477198418d52398a2a0f6a91bc18b09d548be04a922ea46b130c20952338cee48c629f8556848f1adc33241bb848e06ea917c46521593ff616d8ffca45b1ac426686f6a4570aa415681be9d6b052411b4e898b5a3a220c8c40d1d6a09fa00ac191002948a676c8c58a44f07ec0f982e2a44b0ddc1315223805206e2910c2150f9947d60b391f50241487e11f907aa2db003c07045858a7e1e843ec911d0b0a1aa48b6521d88de047290dcffb07f142763f4909d20f5486604c805b007a3a4290bc2571daa0dcc14d4fa580363e9290ac2a9055a070249ec93d127e149c4a05213843234320b4c06302d14846232812d0915483e1cf835ca41b0fcc2ba4d9d8c6a18dc03383da99fb3674095813719f93676674812d1b39482e9058d12979f0ff41fd8bcea41708646ad52098262355a903c2290d3615e280cd0190819481631a83daa40708a48be52018ae20fcc24e51ff87fa16b420451fd803a097c1448e0ca3f7013c79051f983ee3dda8fbc2af0556047a8fac021017911e60fd808488ef11e423b51f387e615da22fc63d08bd47c631082bea3df02841fe871ea35f058c76a4f77857200720aec15d1eed465e0238fe6a32718dc07a82e2a31b0a6414d82fd0409448634d81471cfd434620091ae966b087c890438f80724342174c2e9071d19e63f48b34865f1b2c33c4325865e0c923e3c02f0f8d407e10e901e8b630ff42d847ef8b521fba74cc0911d3145c61a7918ca2cb171c8b250dd9c12464a7b5c4d522e1299e10f8a669c73)) (q (ReplayFast.packedGroup 6 0x2d148e553c394c235629e0c40f085e3c423cec5b503c61efc27a879d249d47162618a2d238a1e827c3c0331f0d4efe0c584eb8a2213aa9dec5d90d1e48347de50b783c242da9ddc24920dd4ee6206902b1e314ede0179018a09b0fec82647338062130c0808732a76b180c28353b3842206729d8c4c5127142a629f90a8a75f16bc9d6c2491d3d4eae30185f108714ea602a8e788b27164c8fd53a787ba1cea9d2c49912a10bfe0be82ff030138661b48e18a74719dc6ae5263842e498a92fc21724bd296e31e8a5aa743397c52c539f8c7a131436b4f1ba29a3c6c68bc5a30a1a14fc20085828b2316441bf86ba8ffb345c3fe539d841e085c69d539ba6ea098a726c37106fa060a143c28705fa49021bbc2cb07260ddc72647538ea602da2c9c7930e261d8a273c59303aa139a9ccd1db07be01848079272a72f049473a539588261e8c73790f09f7b1a3c7de539389da43ca9c8c59f0b321ac42f3538f8a8e01848d99379084a0f529c6c09b07f11cce2198732a71701841eb91e301114e261f1914ea70f005c0358f7b07794e1629f85a924414e0e0ad9096a703011c73250cf82ce12ea794c4d51e514016238847307e61ac42e590cf0ae6165c3459004a6ff00d474e4f019e0241aa9bec691219d4dee26890b0a4e7476c7a491b285ff0bfc08549838b9a10724bec12d1d0525ee1fe909a89d300bc052432b83a613a428d43298c323fda192c6410c9217c4166851886470cac192832912f60c8c4be432986660ca44c14c018432351249dcc3b025230021f5c3eb127513ae2a284ea9ebb0b7c939411581de04547ae53799fe6476a9bbc5c31ab9398e2348e62a6eb38341be80bc895312a41fc53738a064dc602281bca6db1a3c8675365825a027a99dc12b2517084c052442b885603c40695059806e4a12571d05923a9299e1ef928a8e2f4cec9b68ac726e2299c38b8aee94cf431c3d08b4501ee2c245338ae326c94dc62dc80f6a6df00d4747471781ee153c30085f505560aa41cf87170442051c34e8354a6db2b1c07b93510f422d149b2835715c6299c5844ae3916e2b8a9b2cb45210e2c529a8d29f01ed4cee07b915f8b7200dc10e901f07d2406288bc06707ad044639b811092bf0ffc4af50ad88ea0aac157936c9cab1e9c88c4b2583da44e257ac143222d2afe04c82ad055e457a45bc13d2159220e2a1906a8e2f0aac154839f04420d4a14bc2ab0552089c9b841ff82723f2207bcb190e2e03dc0ff88b71106063c545804907fe37d40f487091cde374c3d180b7047e2afc7ce9065052e4cea55fd365116f220c5458b050b8e46c2441caef0ad30b54164933f26a20894103445383c609fa0ffc71708a607fc57744538e2e15a455f82d50592063c1008b0503c60f7c30382d7167e17d41648647055a0abc40688b7118200ac03e845311052afe2b483df0c0e0b5c59f85f50592191c30282d50a363e0c5928aad15ea395431e9369157e17644a2852b117d39564a388c10a1a14a455d85cf12912c962fa82c90ad2191c30282d507be146c07b83ff016200dc5928e5520324da44a3852911814da629385331179395616a82d304164cec8f6839f1ca94d161358294964b0f7c30382d7167e2bd603f8083061e4c0a2b4c0f70e2e18142fa82d505920aac1548e8515ea2c9401b88191e8a146c48e86471242149c2959285123e22d4105933b052615a41aa4b259f0618142fa82d5059220647a2851b155a24742868abb0b9e247c293864712412bd60c782d50592080458281e311692a3e2b588be81ef4da407b8ac683ff181416a85031efa3e8c9a88f8900fe38ac28d930310562094291882281ef1c5c58c82ad055e026401591f70bea0b541648607151e03dc0ff4a8f951e4d1415682af013200ac02391f726a24d9c7ce8a8a951f4d1415682af013200ac03391f703b64d449b38af51f722a240f18a8e95eb2bd45925351855a0aa428181bea68b4d149b7935115dd4dbe9a282ad055e026401585f50c0e2a7c07bcf7d1f4603dc7458438a68b47dc9a182c905aa063c0ff91cd160a2a2c0f082a9268a22ba9b5c43921e54da65638717055a0abc04c802b00ce3f0480a8b1f26d22a2a9b2cf8326851c5e9b28ac70e2e4dac9b78b18a6e30e7c1a9536f808a00fc9b8936e852f0b54164820504520e7c14b85a10b9e2a648d88afea6e308fc16a82c915162bbc102916523622c142d08229073e0a5a9b7c3ff008a00fc5458aef0092257c3928e6f1be94dae02193429597131c247471780860b5416982c905ae4bbc9b59365008a00fc38b90d715e604c48248e828e2f4dac9b2802d2676028438e87190e8e39bc77d871715960ad409880710ec54db60ad812080e3002c0384717a6764dac024802d0e2d4dae01f8a8aa6d341845865367960a083c5775365802e40fa4fcc10113f14d8e11c88aaa3ef02648fb5361a0de0004942535f963e0924563535d845e0d529adc51b0b3d4d662e38e9ea6af0114117933ea6ab083458453538416385a89bc031122b171c0f6913691fb23cc47e832d12292bd654881e115e928be19b8327145d4d460218231267d4d3e1f7848ca68f025c9a3534d812e010c748534b843a2c629a4c22325d9067e01c819ea68f00ec7a25345856a2c229a1c2d305920b5c16a92eea6830894976500da01a1c5299fc2ad0552) (ReplayFast.packedGroup 6 0xac840842a8363463c012801f01120ecc0d846c9a57e45f2309cc251a96083c687447f930a261c23f89908693085c6a540818102447a198cc370cda30ca040c0a9069202044a7862706620aa415185518726374415ec5f908710a8e01e861284ef09dc1088c0c810305e430580a906921dd4054834b069a1204305808106620af4054834b069a2464449892302e20d1c18f82a30aa235c2151c9411206229c364860d0ca20a8c860896c8fe3469467d460b8c3602a417c860a810302a417c80810c36182e1d1864283130ffc9dc4081810205e40c483310c16352a0c4c0a906960d34240408185f2042c054839302e205e41a4808301021fc40c4925524c11fc60548349225205e419882bd06960d343ba8481273a31441088c148eeb233c46b845511991dc6237846b01a50cc60bc83308cfb497c13b4331a23e02a41a5834d094a253c1a4803d0662184e0f98188866302a41548171072649546e842bd81520d341a48331110205e40b882bc8c170e7c054448596c207a4607448189024fc2241c129024a3152198c0a9069a0d240bc82d90af205c41d1857707ee0fcc2a3907509750af68f984ba81530be44e980a9057a07cc08541b19ce220ac22a881a8153396417c8e87015206c49f9890902f24fcc22a8900836302a417c81b113a60b640bc8897075a1af40b88483090a184c198865112da1fc43b882bf0c4a0a8c3058455132e14c44cf460b82e222a2151c3670545120e0bc893914a602a67b6892b02e605e47b684a5124e225c17c81b113a60b641d686bd02e24fcc7b68483015226745208367021e0cc43288e6b0eea1fdc15f860b12d902a644b848305f206c44e982d9075a1af40b8817905c24fcc7b682a90c1a19f4298896f066235140f181ed1a4a2f14771803d127a02a24b7cf6d05f2491c51f496d8662469a33ec995138e0d9c08783310ca219f48d34897a29205cc0bc8f6d112b225444b452b8a5625c44c6452b8a5625b4291896e8a5714ac298898a912b466444a46bf913e228435f889c942326c42988a1893a7274c7b68a1102f205cc44a87e121cd466622a889c94230aa450882dd1d25274e0bc89d293c7062c30440a98246491415e908113c624ec05481a70055274e0918a1106e64fcc8408123248a0af49f6893a8903048c4e98480a1b304d46aa4c3b82623512603c131193d29de6a28137025e2ffa53ac63d19fd294e22a894c94230be4508926093c70be44f149f180d648e20c4c189037924ee4f8893b02664baa49dc9f11275269e26490f8927b026c04b89f119ce049461d46318c6218cc37741b1a3160be492381b0910318cc1ba926083630be408582f9057e17b40d88291057a46640c4839524c106c649e82bd03620a644d381b521b2220249ec88103620a2c49e8a530a6614ac4a24a53a6d222fa49ec3710c6a07549304881934e2204312894083630af40d88293134e0be415483951b8e24f2508c5ed057d27c60988127180d279649085311169278e15f85f301a5269e27682bd1eda3bf24c7c9a70a6228424b8c98f0a4a25c24eac9e313e229dc4f28a7493a7121424189268a4314844e9852914a5274e4e985218a4214bc4ea406580ca02f2129c06504a6030a9f9c2f906de0afc2f78316a7e3120444b847f1129120644f892b090224e29f7c3cd167d4976018843324b94fb602080aaa7d704cc3e353e98f7e40a452c53e78a960fe232fd1f50cbe3b523e9c4650fa648429f2c4c50cda48429f1c04f1d554f8675591dc8ac740d42b190f2a72f41149cb49b380aa3c842d689b2a7bf100c52c8f9f08761b7e1f98f568cf3132c234816320fa46bc8ae86790dbe3f8a9ecc54304b63b54257859aa7870fec7cf8fb11aba1e7c2e187be9c37173420b4a739e5a0cd43048627038127a670d824c86fb02646f941a18d6a0df425d419b806601ca002c1a1000a066a4f3c9e71a3a07b45d149e783c607a45df429da0fe0a724f2c52913cd278e4f18a7313ca148c4f44a738a6214ac53949e38a66149c29689e29fb7400c7ed4565a00615941fc53bf8abe0fe2979c15f02ca489a2c8c4d302c605a476a841d0cfe164459f4dd787c6375a826c373075926ce81490c690ff0ad46ae48578192119401893d890934bcc88e4841809e413241fc7eb07e63ec22c8c5ff08e2164425d467f897212f423985908cfb430473545e9879a147416f8e60872319f42f4867e871b0aa417b82e2858b0e44162838c8dcb1b942c8427986c20d7c4d9427790fe341a139c27704f22104139884884f309e4137885a84ef215c41f8277109537960198de4a67f00fc1ef8061011538e671c93c28ad301142b4507785d641da600c20f180149b601a926ca3d7026c8f54a638b72298a197c35f065d1fbe20287ee9c67133c719525b89f64efa14bc143052d3fae022933e8fcb47dc3f244e182ca496a0c3c4e1030d03c60788fea968703dc5a1513d806244f27f6c0311fd90aee91582ba9ff70fcc7fd53dd8cba0fe29edc7010e211c360f6870c9ec300cc7b053d988663c4c7f7925c9e27130c78953d782723cf29eacf3d02461cca9e9cb450f42446a9e8c623087143b601884c3020243b29e7c7090ec54f363fa84bc9c6711a47194f9f80aa1ac42cd8597047e14247cf53cb89a610729e4c0bf02c205729e3c3af247d4f167e08c62a397)))) (q (q (q (ReplayFast.packedGroup 6 0x49ea1a5c1490bf60c1c7e0875b069637549948a9086970d2c18383b59f820f92144c269060e0d2c0a485fb0bea0b241da8b31157e41ec88b804505120edc57c864725ed0ed613483071f822a543ad853f0b4247ec82e878b15f2202478a87748697385c18381490bf61d6c2a78fc10132168430286010bea0d2c2768507008a0be495b81db0a9a0fe423083b50a7e29f45488091075e48fc98043b5876a2ab483191fa876b02448a08b0c86970b242fa82690bba190c18381490bf63f0416a82a923fa08141da834b25ee2c0a1daca17135e149450e434b84d20c1c7e082d505920aa48fe820505a618040a485dd0d76284413483071f820b5416482a923fa08142fa85dd0c8605242fd86c30696295420a898e86970b242fa864313510c1e13486050bea0c1c40385db06964bb4454434b900e09a42ed8b1904d2201c18385f50bb618144548269100e0c1c2fa85dd0bb61804110869f07c62c8c584866f12450c1e1a58b1111024d0c5458269060e1dd4276875b076a14fc2d09020876b0c1c0228269059217d42ee864305a618040a486bb0bb62d541da82d505ae0f74036881d1d210ed696289210d8a2492183c2d504d20b2410285db0bea181428385dd0c860b4c30081490d7617ec4498a550592181c16b841507ba0ed459f8306912717d4302850705ae0ef41e0841507ba398426b84b6910309a430285f505aa0b5c9a6806d0f2e201c1ee8e1d0bb6141a403c34b1621112654a85db152d0d2e403875b01ee09a42d08717089213b41a5927a8893112454f8775808a1dd41479214889338a4224480784d21c5c0c787ff81ee153c30285f5154638a444b475b82922c7a1b2c02f24cd09a613482d302920b5413191ae860f042c22542f987ba445a134cb0502920d9417c935f05aa0b4c13483e311c10be6440875b05aa0b4c0a4826906ca18042fa82c905f20c1c56c8a830bae07b435d864315c2201c4de87ff1376105436189b6860f1d6c16a82d3029209a418381ed100e22b2183c2f911020b54169814904d20d9430085f505922a6454b82490bae1aec3218a9b0ffe105447188eb0d8623ba17cc75b0292168417c830711262a644528a7d0a7e15543e587d51ba63bbc6f480010141224e0f680490ea62aec9af8e04860f2b7454188a3153a3aec6e68dde85f305243ad82d505a609a41b285a105ae0c1c17c84ed100e4d34023806d07ba224c54181ed1369224e54581ed114d0c1e0a485a1060e224c44a84f515fe435c3a948958292153c2fa86050a0e0c1c9af89b89127153c2fa86050a0e2b745418ac520ba12045664881829217ea403d35f16091ffe51189f5144e15ac2918a208eb7052416482d504020b4c134875b160a06bc0a4935f11891d6e1b282c905aa47641034753849210143a946cb8f464462352c35103090d960a48b1101ee153c2f1405387fa14fc3e5879924e21f543ad8dd304921fbc6f4828122d60d9400380530ca61ffa325c3fd0a7e49c46e982490fde37a4140916b0c960d9402987fe8aa31e8488c434b9d02395214bc2ab0552270419689c4846f0aac15489c305560aa41938337137d052644081490bea0b54164823716860d2c2ea85d1040e190c5aa8b2b03da18f44604237859217d411b85d30c8605242a886050c020b5414b87970d3e081428386cb09ea1a945818af30cde230a365c2ab055223d448188d112862504148832d0d962442352c2ab055214c427a890911f225341968af2846f0524545855102922c1416482d5040e07b445581ed0d4a02a411b46a5855622c415488af0c0217d4020822d1d7e1a94461832d16111b2e3658d5c89030f7470e41498aa212040a485511126201c9a48b04900f18142fa85071d7a11220a4c5510b42201c44a8149117b153c40d41499c2e052445e88cd09da3cf40918b4316223af458a8433238923369a68e1d00fe1dd245ec26d046d052630285f51e7a08b40a488978a0e112244ac551090317d430383e312a2120421c4807a3ee2b1a2a8c551158e22545889343100e4d4244ac8950b9a18142fa88971153141c8ec4897807a17d430383e307761cec21c48958ba217342ea85a1112a2c6416482d5040e225c54582c90bea190c0f68b23154636543e2871d1d02156c7a786cb0d9a2c5426c89dc914f1d4c13f83e920461d52452c4ed09ea1dd454448a389da13d43ba8ac4912f13b427a877515dd22562ea8b048aa3154480a8b049127153c2e780f7165115462a888818a9e173440dc0f716211fde7f38e048eeb01149154625a43e3812305c8c1117a148c45d4551859209b416a91f7040e182c02285508c1747dc58c8abf15162a8c5ec8b0c8aa30c1c9b144819f923c2c1f193a4889317d4303936a869703dc54a85cd152d0c1e0f681e315110be6020922a836f04040c441b1806a406a0d4c8fb0642242a087c307215502a60a18f3c811313246a8408189fe3f6a02fd11f02f20204054834b069a0be40b883931c76463c0db805f011201f42244089894a06dc8c783b30111017e04082f91c7606dc8c7862501520aa408785510766017c044410f81520204305817907460be471d81a9036e06c48c7839302e20d2c1a3834d09021124087889488930aa404492551dc5043e03e8449114624a408788fe8893112449b8901114a043e087908114e911262248455125e) (ReplayFast.packedGroup 6 0x249e01f8923124e17044928eb30cce39fa493cd030b8e3bda492c5c1042e4062491ce09238e0f0248cc3a31e5124460928131199a448447a490b824a332a2fbc1330bee049406f8f0d1711240628692e523f519e68f984a081bf23d406f81250cf233449d38101006a3c643849293199d23fe6dd921a91df18dc31a83d28d97475c8f94679824a037c66886cb020223d40928131024623bc33c84d900de318c630839f231206140758c6d02163d8462e914f10fa0ecc8fc48ef8cf24e9c63246cb91ea049409888ef0d9619e48908c628d9723d447781250d9600d40f680770e162d14888867918d523be06f812519a11b2e47a812502621b2a386c66721511b2e01a86cb17924442365c047207e318c8908c6a8bef049466945ef841e406206fc12511de049447f8cd7120204c409288ff0e1a08140918ccb199a082c080839f12161a6c9078a070d96037c04c829504ae0c742fb85ff0bde17f47d640df820200d483285ad0f421e8c0c4872d1cde1d8c006800901be3172485c101006a242c4888c6b0b5a0622488c75b18bd242e66a93131213011c81f46cb83b6463c03d92071cde16843654901824a23fc97c8cd68e1b335c08090eb0e1a1e8a06fcf7d0a0610bc06f801c91ff04040928035026223fc73e80a11cf61c645a280471cde1e8403d81ed1201240e6dd8b36920324047328c63099e4484466890924d631ba480cc61013211a470685958b2a0d2a47fc101024a00d409888ff1202240a484cc6b1cca3382481cccb202a317a480c3ff21f23d4c264814d1db2336247fc20b13f2085c6608cd5199a150c28192ba91eb0494477c13319a51b2634d86c891c7400c6f948e188d21334731849c91af0bd417e81be91a3082c80c48cf83c200cc390464d8cae3b422f5c2d90596081a26fc6110c9a137c2f548cd88d2466a45ec475023522a602780770a524752302c53f0c091f5610b8ddf0f961f546e98eef1bd2000488848a7a75e3512452c5430b9e4f0a451c03f2715225e81a8f8a8f533ffc3d491aa912b11cc35784ba82230444391489388e20fe2440c1ed115920961ee8fa280d701ac28a83d6903b10ec81343e98e3a2d1474087a1081a0fa478a91da900f187c21384388e43012485a87211bd11ffe0988e748eeb3aac206475b80924c4a361c5b923611a7e2a185cf2405190e01b8f991f95186e29f85a31ccd181e10e8eba8c0b168c80f46018bb64f646f845fb898e43d22bfc5a10825157e93286088a3f033496d45078b963be214cce0d00c60a6490b92ce89330c04321449588e612da224c34f1c850ede30d8fa085f7186c17d82c0839b07340d64355885e4e4a1a9ce171d6a3cf2191c3ab1e5108165828205055b0c8c5888fc105590c8e0a491a8860f119485142f988ca42ba156c71705110aae01782a9a6ca09a638c8efb046f032492e4205960a081411b82d505ae05248da806d0c0a146c2fa82c90c8e09a47488827104a149c4154237846e0a2438b8a9516822b4c14bc0491cf108de14488b70e2e2a545698ae7005e04040928f911e3108165829015040a44040a493cb07c9081688085fb0292106c1028569168608dc5988b490a1a168c52b423782920a2a102c5fb029217d416a82c9040a08da145c5b9123d09a630282d50a3617d416486470292011410289d704d20f92144c28905160a5c559426987c60b541648045076e0814134429782924f2a145c5f50c0e010c5888f830f2e02ac1458297093210e214bc14908390a2e30285f526710a263ff8797154509a60a486050bea0b5416483dd0c8e146c4ea42378c8e275a0a4c14904160a2411b82691fd64d9a144c237160a09a40a48217163109a616a82d305920b5c13492ef029208dc10582d505923dbc103828b15dd09a6134823702924d54582426984d22bd49a14269963208dc0a48211160908de1448aa3029208dc2ed934b046e176c58c8297046e1a7c0a4820b0bb6177413442978512052410582ab05522bbc145829306aa2a8c10f8b0885170ab4154804503710a269a98148846f22f40a49353046e2bbc0a48b43043a2a8a134c39f06a508de11b814904164bb454542379622052410582d505a60b2416b8045256e1e5c0ed92ef0b421c5c0e1877482930c1c7e08289052e2d0c2b48297051203dc1348b430bb22d3416485f50c860b4c30081490d7617ec11b8d5504520c1c7e084490eb60b541028af903d226ac4d889af0afe1b144d0828b13450a5e18381490bf60a5c17c8806852f09a416485f50bba190c169860102921aec11b82890bb635645aa85fb01ee0c1c7e084490eb61814286829705220a3c110850715fa29540f48415139a27bc36289ea852f282450f8a1d082a1b0c507423784d20a2411b85db163108de11b8289060e3f042b48b42846f0c7c134828901ee0c1c7e084490eb6052430282d505920c8c28f8807092a176c34f820515fa07a42868237135627b41488296892b0a2440d4323863e0a24183809904d218042fa82ab055241ec145828513fe0c8c34f8b430bb2157c24a86a08d3f18042fa85db0bba1a7a403c28901ee09a459885db16710d4e30085f505560aa41aa8353028e1a723bacabf16190d2e26781631dc10a26183826905120a148d74289860e0a2488082691c2e3f043ad834b14fa2ab48fd905d0f162a7c404877509da)) (q (ReplayFast.packedGroup 6 0x3aba586c01b20152a661158a9896130ad40014b03a1762bfe6f783f895fb083415a867106892be604a901695e70ffc8084aef89864492573c5cf15cd2bae01f81f9054d154e1d98896874308841d0435f86be154a153c2251efa140c21a90350aee1a141534ae784521a1c8364ae587f6028473b8715098220fa3c1c14d047e3cda128c38b0f060942570ce7326c9284e8958a1295bb16e46e44ad98656167a569c4f50c352b362da93ba959719dc1f64749847e168483743ed8b7246ac27a9242833b4eac1e0401380260fb43a4819c958b1e843da898a9587130c78891c8957f3544559c54315652aee33884c71e1e28b2559c5cb138d28fe27a81e3147d2ab604b8882953f198c18d4a9d8e5a1d0c7a34a9b9e2e02641de83bb09fa240a05ac04f08d23b642668f57029a10ec05a8e5f21092a668998e64867f089c19f4a978b8646c2454c5430b9e3ec2178c79f0f461e2473788a883df298c3d4836915c6143c027905f0f7e1e8c73787a70e0218b44ff824f03de1d3403d82f10a751b7e36f89c6952b11a48284a899d5641c2541c387050529d60278eab0f7d294e7b989f58132238a12ec13704b9079633b85570e5e495a0eec04907fe00cc89c8189081a41bc0ee81e50f3e374c05a80e513e929062d691b0947f156c00283370505289e2e385fb070e3ada511d1971f3928860c581c0943f1ed456546fb8b7206da153c1bd003a062c3138608854b0a9415386fa874f13042a780f70bb21a3c27c84ff0c6236ec24e84351fe618c498883a70d5e191c3774a1d9df645b250ccf4b1d09038e3118f1c81bb44941f390a28007038c00180dc942f220c1bd4a1189ea4bc48d54a0f87f64392506c93f0a622522504c0d50149281e0f18ba6924f476449383e894072a9c4ffc5b90f524fa486580e713e927e611f90ca93d30dac4f443d387ba0f549c383d293eb0da48c349f387461be24f7c11b01a91dce1fd87eb21a5072e0e585988edb1db46c685af1b791db62dd85a31b1d0d461a88e5288fb482c614435f88fa1db2186c35f0ee60c324f6cd49049232224f5c2cf05be081a07acb3f01ea12ea328c15b09750c36328835f064e0c323a2c0390e89275e1f9905683fb051c0fe43238ba60c8a4e9c2292305233626688cc90af04a442b43e987c60fa24e6c375249516162d38584938f100c7cf4071800201c23a2c2190e89271601a92689387133473149c18b5a493a4dfc037264926f61d7923c871f08341c7434786de0bd41a383ac93770dc495c49b986e209824dac6551c890e061c0826693630b3471049af8b8224424d5c465278d26a62da901890ef00bc43b49a3864235724d0c63505ba0b843198ea0933f003c0cc472183da1c824cec1430155265e5ab9160932b02640d9c47327cd069e0d381b300550176030805d167d23fe01f84711d0a4f441dd42af855e133c4ca42af855e0094083803f1d0a0eec4ca8437085211a41fc80d31d5e139409e88fe932b00fc74283bb0c4626462148438931f026c2378df2931b17cc97a449599e212524c5c46502523c4a4c3c15b2101261626392bc92ef175c77a4971859a0afc893496f8b8635424b6c6451c26165a4aad0890f1521866ae82131aa10b6616c851b10c1254647183bc929f254470e842f09da3a5424649438b52085c3a982490002380a49ec8090f6a131c33692951e8124a62008f1e80a716a4029927c8c57255422b845b141918a6315862913e51d8623a90ce8e0b0f7c28d436381ca0d8c3b0439187221c1415b4927a7563d2248bc49b1bb90a3617e828d0759244e23484a092231c7c05148f5898a302a452c1291b011a667e983da8cfb4f7483a40c39fbe030a322c59703aa166a2fbc5030ae50b8e01b897683a70cac01541b985c64b3c71a81d303710fae13b867d184d09de33e827687d300fc1dd410f898e043c7a74377845e15e2092c22f2609037e1ff8a0281ab037c09280d5171107f626d919081ab035409285f719a1035609283e903fa3d6c091813111ea09b410288a51226245c7e08ccd073e1a64754817b092e19040a680d50c7a340c63787a919e5035649480d5110d07f60988125199a244c098812511ea0fa4091826d040a229448b8645073e07f43198aeb0992133c1f541fd87d204941cf826d040a0ddc4888913026223d409188a5122e1914083803f1f8207f479383df18be333c47a8125006a01544938d03099218f496149278b724064837820b2519244601f8fc107fe0fec5618c6507be3c9a1bbc131024a23d47e08ccd06ee13844884377824a17dc1f48123026223d41368205114a00d44898917124e0e54322893d1a06132431e8e771242082c0418377052924f649e80a1168a1e842dc840f09923362493c39503f20884493493d872a082c10e8cc103f2249e93a829504b2177a48bc4db0d260eac0c08d59029a059401f93c515ca3c9c1ef87a919c9244e0918e7f11e924461ff83fd18d9229689088a4921718f448b894d0d82244a452cae5278a0f64672805520be229467443e99216244447a85f7024a00d40988123124e136c1f4893d024a00d44a180a1168a1e848594943842e335249ec4db119a33921f4c3f509421a4c6ac85c1042e0fa488843f5a36610d421b91db00c20f7c01f83f508da23bc7a2900f0c11249e2f38926925f1e84495c4c92235) (ReplayFast.packedGroup 6 0x16840fa8521266e3a1c6454521a2be0fec8308fb903d23f2c0e185c31cde1e8c20585a10f8e048c10580f71ae64ef473586c883eb33c47458c8c832b080c50085210c2e25842288952801f413c8af80f7001e06540fa8b391af62b941058f730b9e150c58b8b5511c6170c4134d7ba63e322a59ccb39136635ca59ccb3920be011c81f8c8a83eb06541fd85ef1a95065600781f5032a35ec2a185cf24062b9410c93c295cb173c01b8ae49af706542a185cf240600dc6bd8219202a32126bdc3fb203639dc2e18897202a324244bc5cf074e2caa0cad15f01ee06542d085ad0b86225c10582190aea44849bb45758d1e136c9068631206e15d244bd15f01ee00dc1fd8e771af62c8444b4de59d16398487e46c995be225c65f419587f617bc01b8091075e1efc80c87a10f4e1e7c10c8b450e02374c3c4809f02461b2402a89b3163a432c9f48fff213e0da431780e70a1e093c3a687510dfa1cfc0f3863f02a214ec08681948d93082c9de87bf0f4e1c04364863d032e14348908bc71f823282364d1211ab907d600781f522be03dc1fd85ef0d9216842e18d510d1e2cac26d84ff09f218c46dd849d0ddf10d47f986ad0dde1bd41d486468d930fec2f7803720320864176d1211a8907d600783fb0bde07d414dc5ad1a9d07d68af80f707f617bc01b84070f7e40643d0820b04322d146a2809f02460a6c0fa85e4853745f46f286c883eb3a5406a400fa2be35c4750915f05da16842e1800f1cfa2ed48af80f7006e067c572820b043235640a3839f23da0a6c0fa82591636468c6e892e8921b41fc817400f8b5a457c5ef8fc1197601542d685c322be370401b83fb119a356410c82e3026239dc80e87150e32003c82142ed9d420fec2f7803722be024420383af07861efc80c87a10f3e082c10c8b451ba61e246ac809f02463acc2bd8e7d00aa432c9f48fff213e0a9411f83690c5e0534073850f049e1d3437e839f05360a540bd85d31c2a0ce449082ed121939f68af8e7d17693ace01b87bf22be0fec80c879f0f121e9c38092d904323564759863d032e14345ef8fc119753ace1e18e67119a32f2750c3fb0bde457c6a64e87841608647434e9589b64b7a748c5cb21fd3a1e2a1936d2406357259ccb39196d39f67e08c8c8bdf00dc2e385ee89471b2c251411182223ffa73dc0c9024e0382738c0c5270539ae2348099202a46bc1a583f904ae4b9a733c469013240540b48e8b06960fe459f865d2075398e7e08be89cbf035404d8736912f0e9c44b90fc9cab13245f14e4588de07f2710c2b50262000a70ec21919093816852814d097937be84591189bcb2c1c81a430d864e0c326eac677269e3a626e4c6270871349640487b50cee488409a934e99cf067c1f58fb899ab067c5f441b18b82085c0d84cd388d2133c3b943cb80aa374c3c480b71ffe08fc0a6859907963b2a54ec19f1819141e2a1850681bf083c01b85c9098e037a54dcf431df11e0e02a8dd30f1202dc3c18ffe935f085c4d74a8f833e2d7a503c3e5153523e60f68a068eef4e0c267815b210203c49e64737a70641ac267815b01e238da0cfd3d7033d113631e88f8878f2a3c70b419f9c520f1c70b8737033e088c6a5419f8e6e067c68743c7953a1cdc3bb8e1704163cf40a18b4d07f61704206879f0f12374c3d0880904da153c2038055159a37647ff909f1aae35cc11f814d0a124e4429e83f30aae236c3378d74833f1cdc6698a9d0eee385c1058f3d0286048c39b80c919aa067c6ab8fc1191601541f6905f0cce19bc6b983231ae9067e01c8e1704160fec6a282b523ba13d43d0879f0e5a1d0c3c480e101b2067c22683c699ab063c54e8b418a9e2b2e1368706953b1cdc54e8b411a1d2a7639b8cd30eee1cdc54e90991ae12a7639b8d4b01921ddc39b8e1704163cf40a18123008635c46ab82b503c62a7439187a1125635d47e08c8b0fe62acc6b9477780861cdc3bb912d0f2e343c79e81230e6e0fec01c8bb3009e2b2c67382b50ec60404385870910821cb43c48ff100052b2e02780c900723cf40918d57056a1d8c080913a8eef1cdc3bb8d4b17664f8c838477780861cdc3bb8ff91ae11dde39b8cd30e6e010c6a58bb31ae203248e68d57024e1ddc0568d0e8eef07846f2820d1b911cde0218def1baa385c896820b1a4a33543cb8cc1159633321a2c0c90e5a1cdc3bb80d91eaa0d1407d8f809bdf3e0c6eacdd51bdd07be29281ee9bab37547028d25045a42cc3d088090f6a171c79e812319aa333491083ef1e2538166ea8407078608c47d18f6f07c9380e09a87329bab37546f7cd25199537a62dc85ad1b2137563838dd51a4a330401d90b30f421d0c39681e31b9a00ec8e68ccc9bab44dc6ea8b889b9b00e409a820d056a267c6e64dd5a26e2e6485987a10252032402191370e861cb40f18dcd239a2eb26e6c20d056a3d1a6e4c2b5153a1c2a692c3fb158b2b1484d4cfb958a1032383c0a90e0d278e2a181b30aee0fe41a7869708e2278c0e04cf38b963542678cd711a1e40b45d94c378b8e22fa60ac12f158524f64048f4f1e1224f25e4c677252a48825e2c47307f12d5e2618bb296ab271c6ba4b4d9f82322a5a0c0ad1ae12ce67e08bdc966f02644414b2b8a863e2a1a9c54f04da0d4a594ceaf20692c8e04b906a963f03c40904b198c5a18bc1e24b15a17a))) (q (q (ReplayFast.packedGroup 6 0x16002800f15390016007819f07f600148168fcb0e12374c3c49085087603fc7ff814d03ce043c7658c50821f043c0028fcb0e12374c07f8dd9047e0fec3c491130a12419c0ae41e7800a46f47e5415d801e00146f1819f185103fe00283fb1f961c243c490850876444c2848e6f0f4640b4007819f01fe426c082810f02ba4cdc6288a9518b105765f98a9517f1043e002806f0786101c1f281e91f4d04162e18ec881ff00147e583fb0e121e24842843b1cde1e8c6f1800f033e2fdc84d8e8b18a500161fd8005021e130c205879f01fe05742a185cf1f6204140f3415d821e0fec261840b0f3e1e240ae914d033e003c614415d83ce03fc7e0810f098611ec002800f033e0f0c5fb850d0b5a417c023803f1f823b9c0ae8bf90c9218f44a3913f0a2e4eac86f415d8bb2135449a40ff800a03fc08783fb001e067c0f7815d049a3f445628bfe849b001408783fb0986102c3cf8789213e143c2848a59087a10fc317843b1ba6376411f8fff06d205343d387ad0e021e84007819f075e078c7e88ab3016a1aa45fe8aa118562be431e853b0db21b5c26f83890ed507be07f800503ce043c1fd800f033e3f047e88ac517c906c627681b081ff043c1fd84c308161e7c3c4800f033e03fc0f3810f07f6130c20587a70e0211ec007819f078607bc5fb8beb0a1a16b40f189c10a7213b431e90df17f2135449993ab0a2d07be7e081e7821e0fec002800f033e079c5b68fd1158a2d6a0f3c3fb0986102c3cf8789001e067c8a6905f12122d620aec5c70b862afa087c10f001e2a3a087c005020a003c0cf8c25001e067c0ae810f0b862acc615410f821e05742e788271105039e3478b2b09b6039a0aec10f0a9e03dc007819f02ba16842d685c318b61a3c2ba83ab09b608a437a86f9187a1fd48c582b511e223ec19388f282bb043c01f854f01ee003c0cf84cf02ba248c0e189b318b5070e264917882bb176434790fd123e18c42a9410f801e067c66985ad0b8e170c55f8c3481ff453461440e789fe13e41d9910e8197248c77b4005800a032a05ac4bf07e6167a02cc5d309aa20fa002c0b5001e067c2dc91ab09ea1e9c3cf87010f1203fc002826d00b2057202bc66d1f5100168d587a70e0216e427a80ff016a1e7c3c4800f033e015c07393e9213e18bc2878a0323561e7c3c4909f0a1616e49f4843d0c5e015483787a906d21e9c38084f501fe3a343d0874310120fec0f18211021e28fc29d83ed0506001431d866907160a8472040e7a3561e9c38085b909ea03fc05a800f033e015c60e85b909ea46ac3d088090f4e3a343a183fb03c608440878a3f142209fc141850f06c2094202cd1ab0f3e1e243d387dd0f4220242dc83fb0a1a453429f905f2536169468b858100b219a41b586ab1002093202bc00f033e1e745538aa900ad02d6007819f016a039c5b58c511f822fd40e185ad0b86315c62c81df9db22a540a6843b27423ffa0e1c00f033e3f046698bf481cf039c2dc84f523561e9c38080ff0f3e1e24136800f033e05760ae93e9213e18bc2878aa113fd0576007819f16be0416007819f1cc503fe0f3863f0a75039e8d587a70e021f743d088090f3e13d42dc83fb0a1a14fc82f91ad2536345c7668581000e086c31e863b0ca60dac3d786aa816b003c0cf80b51839015e2dc84f523561e7c3c487a70e021f741fd850d229a14fc82f89c11a2e160402c805703ce27a205ac0b50197003c0cf8c26816b078c2e391ab09ea08441f68a110f421e9c316850b10121d0c7468701147e1554002853b07de1504150860f0c7a19ec21e843101960ec2007c0e702ba003c3e3812d005e013c04883fb075e130c84d88410f3e0bc408280ff1ba60a940e18ae321963ffc0ef862d1c31003e0ae80e7005e24541e1840700de0f94027800f016a094c2a181ef0b9e3ec49e741ef9a3a206444140b582ba039c0178915001e094c05a8afb1a7616e40e181ef15c502d60ae80e7001e0fec05a8469099e1dcc2dc85c31a81094e1e180e70f8e41840078e5f1a79057607393eb01ce00bc48a87c7040a048c830800f02ba0bcc1298c73166e3472179c0e719ce039c007802f122a1f1c102906102460574129d01518e1057669e8d2118fe2c042678163207a094c1ca83a502b907d62e18ef683274484086c13d0eed039e086819301ce07d42e78543001e0fec5598fb1222a34520fac00f03e9039e0078d11032626cc086805504da16e43d4906f141e0da4287824f0ea21cfc0c985b927d2015483787a906d2039c1fd939702a107d64d98d128393084c48841b1885e437a086d04f032604340078d070a9e26cc02a800f0b8e42cc86593e9141e1e9c11f8241048a18bc21f85090a161c043d681b11a7a2bec2a18ab31a7e167c264863d0d521b5c36c838904ea1dac29d87c30c2213da0d8d0b30f3e374c7ff814d0b8e4fa421d8eca832b16e48084193801e31c47e08b98821b003c683800f03623442007c3fb001e3f2c73787a32136003c0f481c307f63f2c38487892226149c287862d1cde1e8c20590850b86013c0488037075e0a946e987110f8e3ee410c85ef087e11440ca89751bb20da40e4874d0ea21d2c37e873f0efe0544162810d03260bca0cac3c3001e457c1fd8fb903d23f2c38481c30b8639bc3d1840b080e01bc1f28789210a444c28481950876) (ReplayFast.packedGroup 6 0x3dc0ef824d03f204c406a8d59013611bc93a8f031d35072612680f7024a077c02b81c9026636f20e4c05701ee04940ef824d000a366c0fc8e9b047e08848f685a10f7e1e7c6e98dd9039109360928fc101ee077c1268cbb00aa015c1fd8035013e1c5438c8b450f123bec3d0830f1b7a4e5c73a90411ce23402187c0f7024a077c7e091c91975093609280f703be3f0402b83fb191a00d473a90f70a16027a0fad04f00ad077e7e08005080e0f0c7e681df04a2093456f41df83be00140fc8fdd1efa189c11285030f820a8c7d2803d00ae10e42fc8f67010a37448e880d483bf001411281f900ae3d9c1bb91ec824b03dc0928d77061e03dc0928005007a015c20381f5086204cc0ef443183ea0c3c07b8125087e001478b80f700ae171c9f48b1b087610c406a443f83ea03dc0928d710266015a0fac30f01ee0494002803d080e10fc28781df9b1a077c49185e703ea3542287c05707f639d487b90870a1713042d0838b907e1c52187c0f7024a0c3c6c88c99000a03dc5968fbe861f03dc0928057087e03548478c8c839303dc0998cb5169e3efa092c05707f60f0c187805503920e2c09293970326338a092c125087e015c0988d5a887f10fc02b4125800a094c78b8503164204921c5c30f03920e2a21fc5c721ed0e2e02b904f1ae50726002850300ae0e2c21f83ed039235146a881310a4e015a0e4c0050a060fb402b81c9026235742e48cd2887f0e2c02b843f1a8a142c09b812b1fa2337a285c38b087e35146a58543000a015c28585a10bee082c8e580a28a17150c0028f7d085e015c1fd87bf12221e8410587b50bee2614679443f871600147be89cf087e015c0999208887f150c0028f7d0a06015c1fd83390c3e1a842e585208717150c0028503007a08bc1c585f71eca16843df879f1ba63ffc0a680051efa015c21c8427085210fc09189ee887f43dc02b430f800a140c02b830f0a82142c2878c3b07f6001402b830f0a061504285843f006a171c80c450f87f6001402b830f0a061504285850f1f82326a287c43f0a1d142e1298f170a0608bc09282a30a162b7a2a0c057000a0fec2a183ed071615046a88d4509921ffa2a0c05703923f4406a41c98b8e015c1fd81c900ae3574293c5c321ed0c3e18780571f82413c64b430f80ae0fec1878527087e143c67e908f196e04dc6504527861e00142818057045e0a8c285904f196d142e02d939b1c190dde2d090f6861f0c3c7e0837700ae413c6034377800a140c18783fb00ae142c33385431efa10bc1bb85218bee082c287c5c712210dde02b83fb0b42172c3df89110f420ddc50f88608a17150c02b83fb0ae215dc2d0820b20210ce62b885770b42082c488430f800a3e8c2a1822f0a063a447be91c7007a3d9420383c30872109c212850b06720c3c6f9450b845e4dcc0138df289ef10e4213837c89bf04c4488443f8426356a1bbc2131aad050634d8376805311bc022822102821b1c353811d09fa00a4068831314e510c6234809b1faa3c0488343b188d22a5426686930c6e3b721b0c54306c10e2e11792ba86c31a6c11785030aed0bc62a185cb0b2d01661178e9080af01648d593e300ad067e80a8be880af01641b0826d040a0014178819f00ae2a3c21f838a80af067c612800506c20bc402c83b1151e07e421891c909861e9c3cf87ad1ba61e246ec8fff14b2427c11f814d0876142405a86a909be16f402b44df833e30aa218c36105e20fec2e98f33047e37643928dd30f1a1e7c52c840b0876130436f4059833e0014178836100b210c47e68045099e077c62c892303850166218819f00b2137c8768c5089bf0d841788fcd00090166218836105e200140cf8fcd16d631440fc84c323921e843cf80590f6a374c62c8dd9047e3a6c6ac867108664c2a218c36105e200147e6836105e2067c80a8bf487db172c595436186c210c41f6843f88d2133c2dc8772887b3c5c02283c1246e40ca1f6c43106c20bc40cf80f707da30cc23484cf03be1fac62c879f12550fb61b0843105e200140cf8fa307da2aac0738d51020a46e43cf43ed85e2067c8dc879f12560fb45598ac087db00147d182f1033e30ac073c5cb01cd0d860cf836107da013c21e8a8917d510f61b083ed0786101c218800500de0114178819f27c641c45828aab140d0fb60cf8be9000a067c1f6921914f90fb61788431078600140cf84070716011453f8a0686c310c400283c3080e0fb40378ee5033e0d845fa43ed81ee0bc41e18005033e101c1c583ec886310c400283c3080e01bc1f28fa3009e10f475591aa887b067c89b8c328863067c1d88c2500aa067c17884310a9e10f48d587a90b724fa48658a0f09861e9c0a6843b047e14243d680b50d521ac46a883311f5110f602a819f05e20fec2e0840d20de1e9c3cf823f0f5a374c3c48fff14b2427c0a6843b0a12130c05a86a90d62015c6154431833e309c0cf83fb1fa22b145fe43ed87ca3e8c5b543b1833e00141788b5f17d248641c5cbe9154a3efa1c4c46524990bc60cf82f118510d860cf83fb16d6013c3b187e70e110bce09d831302390bc64d98cd51f8241845474253886a3df2128caeb1dc9093600282251ece07e48f68e9b0b4227e20f7c01b21c5079e2a38bc482bb151491b410f800a03fe20392a6801f1a3c26d83ab0dea1acc01f80e71e4d)) (q (ReplayFast.packedGroup 6 0x3d942b985770b960dda0fac0b5040a153c0148543000a03fc2e789d3045241b40e28cb30cce421c38d8df91fa2319c092c4c5242103fe05a80050a9e00a484387191cde03fc8238bbc81ff02d40028fc1192902d60028d69051202d40928005086203fc6aa824d000a07d45598d6e81ff010c2a182331eca00145888b1301fd0a26092824f000a10cc5598fd11ade33442628306816b02b40928005049e0a246aa8213026e028c38e87150f5a374c3c48dd91ffe296484f823f029a10ec2848ab3016a35bc354867106d10a2612785030a860014117937d0aee199c7be842f1ade13140998dfb210d09be0028d68824b001464481250a9e00a41378fc109ed09be2a1828906f904962e5854f005200141378cad19661314092426f84de153c014800509ee35a42e585a1076a016c69c8fe71d3d0ed62a1809907f2118426290ae84df0ed41374125a15e119409243b587860ed47d144f7800a10fc0028f95176110fe1078d0c88630014686440ba002258a1b4c5c5273d0d260868f631ef909ee406882704f6205a14cc72d0e8637320fac1e3026a07d41c389c915f900a60148c8d00520a6413740e58a0e1ac432280e4854b440c2b8426f800a3222092cfd118cd039672e8261097a0b6c7304029805203941e1812483eb171454140e5800a35aa066c1bf06562752014c0291532180412740298a8603941e182a506fa03342e6826f1306150c2e680990051033600281f5019a0da41be8fc1040600142a182ef069209be13790f2871722fc45d852d11810d261e18e170a8600146aa84ff0ade25b416187f50692230a1bbc6570d410da67e083c31c2e15ac8034349915e0cb445840cd846203320fac2331ede0f0c7728203000a0d240fa83e513490d260028bb085df07d45d842a5849e0a662e693ca8513140c7be826f900e15c2127c005184509361068d0c83eb07b40f48d1a839307b4242410f85920b5410392b681cb082c00280e5021e07240fa8e1717e907d67c18be883930a2470b8fc104b6071462585d5017e46320e2d3370c6a294a087c0051f9a07147e68e17021d07163cb8bf4821f096c6258ab71572175414c40e581ca043c1058e1717d1043e1058e1707d6082c0028e170a8602641058c230b9a37b485d8aa311c503fe04b8df3036611c44718609275643ca072c20b000a043c07f80e51c4a2fd2087c3c3021e04964348590821f082c0028e17184503fe1058e1717e103962818dec819b015c70b8c4a80af01147be85431eca13da014c4a912d9001600285b90549001607f810f00ae00a41fd80cd038a039420584c1081a3a0c07b8005008a049420383c30b860f941de83bb09fa10d409880d51ab2093c93740ff83ea043c6b840cd81fe015c08782a50392033409880d51ab211bc0fe802920c2170c6e041c981ee07d4014824d0ed903fe0e480f703ea00a40928057000a101c1e180ff0f8e467c06a82ef0e6e09ba177c0451b1a32645968a06854b29d4014426f81ee07d4014824d849a32d2127c693132d072689b8028821b150c11785f6819b0724014c24f05de03341a48055024a015c1fd83c300521efc8df85bd17c64e5c5ca88cd021900a612782ef069202c402b826f0e2e00a400240cd86ee46ac00282a506ee09bc1a480b100ae1c5c014c1250f421e7c5a28dd31ffe05343fd926d25622e245469097259a00a406692ce854b049402b836907f60a9420584c10f7e16841c5834886ef00141378fcd024a2ed21b4d08717650d260928b7505de093c2a7826f0786399a177c24f23560a960928bb30f422d14843805684df09bc5a287a1235609bc5a287a1024a043c8598bc084df093c02b87fb024a015c10b8baa849f04945da810f824a043a0e2c057009e0fec38a8719168a1e2473787a122263a9c294840c81cb015c75d802f009e02441fd83af0f3e1e8c6e98789054a39bc6ec8fff16323a9c03a826f038a03941b482ef0e8241843a7824e852b2d14991424d969e015c00290611f7236f4105901283931f1c02b4125869201540e4824d000a049402b85b92356432c50787a1047e14245a287fb04da08140fc803d0416087c14a83a5072a2c2c79f8ee31c6a37421a4c057039204948d587a1168a1fec7e0928e8393001412681f90442072402a91ed0e920c3e0fc8e9a8393001412681c9024a015c8d587a70fba08847e081f923da3a6c11f8d17191e04cc06a858b23d6322a126c1c9024a015c01a813301aa093404d83c30e6d093602b83fb0b720d2480c41c9824a07245a287a1235507267f2805682830fcc3c14125861e3f0400281f90282049402b81c9049a03dc02b800513662b6c1bb424d93660932187c141024a15ec20385e3061e26cc7e08c98861f0494002803d0af6015c00283fb0786417c7448001264e082c4d4424d826632d20efc1371a890506092857b01ee001420383c303be05040fc8fc1044a3f7428182511e2e0a8c16882dd04d63a6c15f414183be04942bd8057000a101c281824d039204c406a8d451d2a17940a0424d80ae00d40028f7d0a0604942bd80f707f6101c2da90eb135243dc3cf820b01aa374c7d587f3206a423c56441df83be049402b813313662d320efc12503934b8c02b4125849a015c09280f703be00140fc81c9061e2d4c1bbc13101aa35640ad8028861f07240028057024a) (ReplayFast.packedGroup 6 0xbc34f81071d762d143d08b3718ee4a1451685c3112e34c2073c0b7181a02dc0078b99016e0714007854309d6080c59b80e70b42172c263820b1106006440681ed1aa23d9431e86411055131e0178ebb250a2d14639892f1901039e2a780f70a8642ec2638c7301ce082c9b68573049e13e4413850a81cf00bc2a780f7250a039c12744c783da30da05bc00f016e00a42638bae8a17150c6f98f9709fe36ea263c0b7098e071428588832242300411a880e8a170714275c54f01ee173c34f85432176220c23484eb0a1600948bf84ff09f20bc43428246816f145405b854681cf0fb427f84f901ce36ec00c8df2816f155428a81c5001e02dc10181c90afd02de2a780f70b9e07a45f483ff009200cc85a87091ba602dc11f850a8c5b171c59245fb967640ac0824599820243a228ac1c5001e166428a8033038a00a434f81071d761c647378b3703d242d46434515838a14540078599840607a42bfc80d1105155659b81c48a2b153c07b914b0b9e13ac276869f0b9e07a428a8e87152e387228acf9b1f39142e2758883004a150c85d90090b321adc28884ff05e113ae4418027004a150c85d85710d2a1a1427582f188d2182422084350859071600781c51732071468781c5209e150c7e7885717f507160078555176615542858037038a150c0f482f1009246c485a8f9d0b421c241058dd312be08fc2cc85150c26003c8c642f18a1615540e2800f0afe07a410185fb192e171c17888bf0b96132465c45fb8a1615540e2907b047e4d646a5457fa296322a2aad04f0a1512d625a83da8a173094261850b0132150c0e2800f098e07a48a5820307f23674033854f01ee238c83d823f0aaa171c88d87a71d1a09fc105820d0ae614a42bb8c1f0b1e30ac34b83db0c7a190425389dc8aab3f4442b8bfe8a17131c2858fd110ae2f92285c1e900660ffc8dd90b4898f003c5af41c5838a00a46b041c58a8e003c2aa81c50bf602642a780f7005207a42bf84c70a16083c51193588a1702642a18b271aa20fe42858235200915fe01b82f10a9e03dc0148543164e0fe44718fd108c2336c452897d0fb62d1433387a10afe15c22fdc02917763f0c5a287a10c5a17ec5e841c58c5e07a42a780f7038a082c9c08f9c8c5f00a45d7462d8a0e08fc9ac460187fe426c81590b68aab00a46b0800f0052413c2aa45f9809237d22aacb6517de43b4620444d825a3342007cfc1001d0f661c1927e862b342c6a9820d1a8d075623a8df2820f342c2fc8c20801f003c75e8107268e1552083c0291abe00a468581070052003c75e803b239a321c7e48123012e150c1fc84610a9e03dc01d8dfd0a420a942b590f3085e471c5618d931b560ad42264107801e42647e480970a86135435881d507f2041c0b68eec80d3057c03442f1a7a63f0a139cc0118ea084c639424f8b8e25ba100c2b50262093a007c2f1001e0f7c8d98ea307ea01ac47784351be60f6489084e1046a0c54130937905920524582820104e50c563428543046a41b42c68665062a1fb21ecc2ad07b1003e1788029001e357c610860115ee2c9c5678037041e171c9424601a24200fc2a780f701ce308429086011a3231dc6988d230b86184601a860f84264a12300cc011106133c11a8853109a132443f40e787da172c07384db0d1e13fc37783ba801f0bc401482ad0b9e150c9018521007e220c26790bb103e209c409800f124620ac367887f1a6117e610c8d5285e30bc42c5c3df00c246cc8ed83d509fe3fda2aad1db23660f7c03083d509f223bc4e780e285e30bc42a9c0291abd0bc60148d6100520bc46858c211fa200dc2a98fc3168a1e84261911a8aa7324c66d8ae12391151e0148c208a830f7c7ad8f2500d63782178c029055a0bc46af83df11de0f62178c2ad0b9e00a42a190bb07b20bc46b04397829624ec40542a58a8642ec1fc88e305490bc615685cf0a8600a485d83d9209e308214ec2590d660e5c14e41d589aa150c2e58ef90d620bc40ea8e4d04c103962a185cb09aa0392294c543200a0fe2293c137025a318a152c471054a0f02290c2c30c4e13fc86f450f856a0b8c3a28a1d0e31142e2e58691123113de11f9279097911e61178f768797195c721424f933e0382014c24f012e150c8358028849f093c7e6824f0a86173c1e5920300510f2e014898f005200146aa8479180a331410c8037049e173c2a1901518ce0f2c38a8a0888f300a40028c230a8641ac04c80051aaa093c2e7812b2426028c38a8c890797100c1e54307825e3012127c0290a860c1c591824e886300d48ad430781fe0c1c014809d000a0f0c2a1906b09c244842678d55042610c411a8f7d1386471c00f881f08f220ac6b783ad1cb510c62a1880f20d50ed686e886c86ef04b43e94307805200141e1854307ca3b9410182ef108641aa137c16511a907d60d98b02816b0324080925d1e0a01ea014c26f016a00a40fa80ff210e22a438a41f58052150c00281f50b9e3f341838f8318262d9c8e18fca860f001484c8c2283eb02d407fc0051a9100a62a78029000a07d46aa80ff1f9a0ddc1da800518f20c1c5be43b581fe173c2a78029000a07d46aa8137016a08142a181c506fa082c23080a30e3637e41da85710cce123421783c1002e39921dac5cf0a8642ec4fa4377800a0da67e08c88860f086432142898a86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b400786571c86097c17a8e151c46039c7e8893b1122227436288a081cf35740738891111a0ccc445411980be150c025800f0ad217ac0e582cd022e013408c814b02b61fa40078261201219541a4411980be012c2f581170cb6046208dc7351aa9046602f85430096003c2b485eb03960bdc0268e151c463f4449d889b11222274446888f0da2268a08bc3cf0096013402f8e151c460e5c007854f0232242c3fa811712760c9a08ccd5d01ce0464448889f03560cdc4464117822e420208ccd5d01ce224444f833b1115045e00785430aee388c0d58df30352045c2598d5d039a0c14485405f80960e5c026800f04fa046c4b2834706e605cc0b881790ef20b6c1b7805f06b607bc08c4373879e046c026854f1fa224ec4b2880b064e2a7c6f9411b879e0f2c007804b009a0dcc08d8e1f06b5046e23a811a86e7012c0268373075a0c040ad835b92760d6a1e5c3cb079f3f440a5439781360e5a1e5c18502f60f2c0ad893a8797202c2558df2868f15b41e5801c84fb0d1c026896504f90d1e1e7804d1c3e09f208dc11b023a0d1c0f743cf8a860f3c215cfcf02950f3e0258543030a05ec25786450b36440472e404d809a05f67c4800e809b05f42e5804b0a86013471383030bd60b540e5404d8096172c0be8543009a05c41cc87e908b21b8c13c404d801e172c0be85432176496c026814b02ea05b404d856908561a2c1e7442b8b96431437c86f5076e1acc35681ef25c1013600785cb24b6150c22c868b0ad201341cb81f482fb003c7c4845902fa052c04d868b0a86172c85d800f24b615a41e7417d88b2172c025854308ee06140be86e30c8a10ac2cd447788b2172c2a186e10dda19142cd817b009610ae2158e5c88b3150c861422b845628f4518832d149102de03580b6823f006401381bc809b150c85d868b0d0211dc026811e8857026432b854307f2003c92d90bb06921a2c2b48df71ef9102e7d1800e879f11dc1fc438b885600aa1b8c17d209a06121adc889113214c444e4327911e227444f832f11210c86437887508b220d218ac44108e20f6c2c684be848f11cc123430793ca246a17ac58d09620f6a177c58d09690b1e31b9204854b36744d042a19046209c296882a84fb0e2c50685330a5e250213cc64504c2166a115ca2f14760c8452141a991fa06a4193833711e107560ea8d54839727ac0e5820681e703cc6ae41cb9b8e072a079c22b01e63152115c137025633fa0ead2ab060e31220e2c503001d063635884d50ded03ce0978c0a81cf04c409a8c54816f464c7e983d480973f34007c04b0052003c6af407780ee0b2c1b78e3b06b901de1ad835905ea38ea007c0b7155a003c0258bb101e6012c68691010096003c07382ef016e010c019804b1aaa322485a870b1ad20a646a4404b816e025c44180f30052012c03b8d0a8113198c18b40778096003c5cc804b1a1e012c88080b70a9e03dc0c68077012e37cc2a780f7031a11c40d985431342071203bc0971be611c40d98fd108c2153c07b854304162684044807703da3fcc879842f1a12289c6408c15199101de6a28c7300ee330a0e2c09700863fcc1444199806218b2079caf5016d012e05b8af5009503968db84128097012c0728029001e2eba072c04b0052358405b854f01ee06340258029038a02dc014804b01e6025c0d9854f01ee063401981990a860fe42388acf19263fcc0f0820d144e43cc0728caa838b00cc3168d46833332743168d44831b150c04b83f90366173c11590bb0a0d03ce014804b001e2ebc07980b706fa3f4454f802900962a6418a800f0406351c0f091af207e22c411f8047038a09f43ab8e6f1f0d03ce05b80430a9e03dc0258097001e00a459783e512a1012e88080b70096039c0078fd1012e37cc230854f01ee150c4d088e31766025c0218289041643cc2178203175a2eac0f185c7117e289c2e58b97182a2e12044c5cb06e101de6a8812f157501363fa9195062d012e05b80971be6039c0ea910108e2153c07b800f0a86268402188e312a2080c8798289054a10e49d58619009a27c40c681e913e2172c2b6820b012e37cc54f84710066150c2a7804b0a2a098403b84bd0b3e03cc1e880d312c501de2d0820b0b1a0f6c02380770e2239bc74687a30826022414188b111860cbc460404d879e0f34258842b0816167a025c5a10066025c6f985430a9e130425584a9094e104c31487a10f461d0c737807700f642d40058047009601340cc83db054213ac173858f1d7209e4163873f02a6264c4cd832f133114560b286b90979142e36683271ab9141e294850a86e3150c85d80971be611c40d985070d62165c322851104c218241b8868b0de2185c2b8442d885a272a285c5731ca248320eac0b7012e0752275c2b51a89039e7c180b7816e343405b8553016e039c611442d93be1b044f041c586420c9c45793071185039e0e280b709d610b407344eb841e3522216c00f038a02dc17780371eea0282092c6710249071605b8c23016e003c5d880b70a86173c85d826d040a071410582191aaa3dcc57388e320063fcc012801f08820f541d9842c838b02dc0e244c78e3239bc85a41c5806e028438c8e6f0e3a1d1c0f48df50016372c0cc84ed1ee608a494440e7801e2ec405bc029016e039c608800f173e07142638d1922ca2cdc63b44c79822) (ReplayFast.packedGroup 6 0xcce15a8d328623136c34989f282b317cc9da411d82b20c4408e432fa366476c70b8f2500fe06bc2a0432b8cce4842193c1310a1d0c56108821718250c162178fec8603298480842fd9eea365217acf4d0fa90bc69e98d948357273c07140c39ffa030a029c7a70f3e014c74687dd03550bbe2d4853f049210143ea89430a4a160a175c26514510b661c48ff109190b5607082b99fde1232046c08d0efd0a963498f17008a0e8c0fe8f2b09b611b42358dbb0df23cb40c5918b1c5606fa150c26d040a089478b850304a63ed2146cd2f056a365a144d1db00fe46ca00ec5031efa461400e428789fe15c213ec00f1ad909ee5d581ff1995022e315808a84ef093c13b411d8276047213bc5ab0b8a362a130c963005638fc332408981124e34717425fa6822baa103c4011201073623488fe82e338240b840e38c6e038a0e2c75f142d057627d815c835716a43254179808a29ca086c3fd0b0903e62a7827681e70fcc2b140cf801e4e42066c00f1f550236175836280ff0ecc4514057a2021642025c3df271d00a60ba808c801f003c2a78029009603e407980570b9607140668179019e150c345868f1efa3e8c2fb807f054226440d640cf819a153c014804b01f203cc02b868b12cd0336086800f00ae172c0e2854f0052012c07c80f30d221a3c0678f7d1f4600f44ea80cd275647c41668704821b07142a78029009603e407980570d22172c00785430dba033c01e859706560edc0df40cf8096015c2e581c507ca097a02bc0570a9e00a402580f901e6003c7e68f7d019e02641be865709260d242b68fc10355033e0078fa30a0601147be8fcd00ae153c014804b01f203cc0678ee50d36126c24b88831cb209840bd40cf8a86003c7e689a10a06011402b854f0052012c07c80f3021a15b410381ab0546033c0e6426185fa020c1b841ab8a06011472c801d03820bf40e589eb0bd63f82086cfcd069204342fe86551362146c0d541cd8ada0a1c37484471c860732067c03d0d2e1a1c1a683931442033a0bdc027037d015e00780ad0a9e00a402580f901e6003c0bd8099132a220c1a4856d00ad05ee0078f7d238e3f342a78029009603e4079817b0d36220c24b817d04c215b440742618daa359a0bdc543001e3f344d0802900963df48e381c50a9e03e407982610ada05ec13d8d6682f7003c7d1854f0052012c07c80f3038a3f3402282610ada081c0bc80830a862684979817a84f7011413d8027105e070435b844884f701144f1828884c33f342a183490bfa195416c8278840f150c00e81bd0c422684013818b03ce2bfa0e5c2d105c2081a08bc42707f103e607b8b3081e7012c007854301f203cc2e586b1137625b4862827b1dbe09e2079c0f90706012c00780290a8605e47e889f7038a24b42b885770b42082c11781cb1f823df413081db03f60a34374811705b603cc7308515098205dc35f81df1d72075213dc5cf044a15e20e5c9b109321b9c18085f124824d6a07cc04b0a8603e42e586b112da15c207cc1791f8203e42e78543038a05e4130840b0106268470a800f0a8615dc1178fd1125a012c01481cb25e603cc0c1890b1cae12a2067c0cf0c11098600781c50a8615dc1178f7d238e05e401e804b04c2007c0138f69037d03ce6d28cab188e03cc1ff833884c3150c2bb822f1fa23df401e892d11060fe423881ef04c237247eb426183a624ec0f9c14b0a5507be6e481ee81f3150c13040cf83f607cc91392f31dc6374422180cf01f109d60b1925884c307142b8425f923622d4297891e83bf30b40ef8d80848f03546208129180507362a181c110e62b620becd5302fa351a0d5c9b90b3905f61098c2082f3012c1f2840a823f183431f8390822f1384890800f13ee0eb40e5404b82fa153c40d81170096220c0d5801f058e009c00c8025001e496c2a1817906c238fc12382f10a020fb446b84e10759045e0d5804b110607340bc81170b964aba08bc04b001e3c5c0d5811f0096220c00781cd02f2007c1638027004a263c92d854305e2091c71785eb0c82045c9b941cb9106448426784e1103e38bc0e58814839b0b2416a8149040a081c13d41cb902e20b428585cb1e5105e60258883003e0b1c012800f24b61a540bc41ab8096220c00f82c7004a003c92d826d1ee227dc102850102f31a14178411f80960d840074117801e012c4c7811724b636ec08f8df3063245fc4338811101a205c13a8d50823f003c025925b0a9e36ec3208df31056205440688170f0a0cbc413856d1059045e16e854305c2367485d8d7d0b9e0982025c00f1f12012a045ca0b12ad016603082c700d63744045404d83f60ae41ce81090611012e007804d045e496c2a1804b0356071402c81710ae615dc0a486970d0e047c0bc8116823f072c220847113e20fe4103811e822f150c007822f0aee1a1c34b857302923f4492d82d10572182412f8471062a0fe408b84af105d06ae025800f009a08bc92d8543038a15cc2bb81490d2e1a1c0d581cb854a18220d5c44108e212e41fc84b7003e0bba0bcc2fd08f105c63f08e1500390466736882c822f150c007822f0aee4df41fc8019004e025c0e08117069e202a08bc48301aa302a026c00f015a0132073c81510260cb4416404d801e140c026405f8036488a026c17d0a8610ac08c804b00be0e5c08b8df3009a)) (q (ReplayFast.packedGroup 6 0x46cc31184e31ef63d2411d897085cf3a8c7e0917307be17041b78c2885cb0f7c26a84c3079509e602c8fc104f2324402c82790b820acc16c8035042e3f048b18c8e85b3018416383df016e21ac98142b78b820372159c0050b823f0401a80dd194a2334059892481bb10cc26180dc84fb45cc1b74279842e1704579424587fe26ba121c4c3126904a6124936080b3352402c8129015a00ec8e68d55001e3af4197846a84570f54011838a825335bc02c8ebd1ad235ac0548d551e7a048c0ff8ebd0cee04a487984ed19a21194219848d0f763a042dd92528253355433b812309aa3f0421789cf1bba3344232848d0f761ecc7408dcf270a3d540a68d6d0252236c358839907e609e2094d1750305044e0948cf680b3352402c8c2282071bd437c8319231608aa02cc0590206044c89092988227040c08981331b6d044e08d84d50746054c06a410380b2040c6b791211aaa133c0078fc121fa1a3c31891e70512003c0a780352676032401a842f0e2a1c646e98efb01c20ad40898d5f0fe63222089c00f169234dc81a85031f15040e6b7810300b2003c7e084d50d220e8c37c80fd0b16462c0a7800f007e162c0ce8113195a07ee2238db48227003c0f58cb11946421c2d7850d0e2a291c51b8a7b1b9e0b94186811283d7003c0f5912f037507ae2328da3080601540eac433208a428a081cd6f1aaa01647e084d5001e00fc2c5819d042609f4081803508621c5438c8dd30f123bec0dd8cad194610cc2d7850d14d60f1479084511fd106ee3f98d5e830f4eb4694414f99d6112467c4103880a1004651405980b2352207ec3a309aa054a071c677075e119457c87670f161ecc16c40b789aa0f7c05b806b1ba20734137405980b2308a05bc6b100c213541ef933f07aa01ac83f84451d2501666b78d6b00b23f0405b80e301fa32b465888cd1aaa04c410b80a30e3a3a046ef84ed23b503f602c80b709aa03f40a780d502061c7453c414f8746038c10b84d501461c7474087dd030e23346da40fd9aaa04c405b80e3042e1354051871d1d023a343ee80fd0b52092485487ef06720a0207ec0a30e323bec6da80fd19f200d406483df1d463a148d991e3085e236499f40fd82b604f490e87f51db5038e7e0814f1962038c09980fc82a7056c09d818081fb35541d185a91f822b4456a821709aa028c38e87150e321c6c7408dcf1df642a46ef86670ce619a437c81bb18ce119401a843301923d5408990af01c2036c1b382e708a203f40a987950e7a1d743be84f1056d06ee23d813b212a0ca423f414f8266038c6aa83a3042e1354051871d1d021f74081814f030f42a494087ee829f085c051871b1bf21c6477d80e31aaa0e8c26a8cf908ca00d421980c9091a036c33380fb0df200fc1ef83bf267d040e3ee847502b612ec35487ef1ad9038e10b813701461c6c6fc84330b76375205bcfc1016e040c6aa814f01c6233465640e381aa038a0a7c4d5239e11d40ad80f10971038e1d1821709aa028c0718483085636d40a684691e56051c0bf80ed0971040e7e08103195a04c426a8fc115a22b546518cb1042e0244051871d0e2a1c6474087dd278e3bec8548ddf0cce19ac33a84ed23ce319c23390df085e00d406480e101b6345c27782b301fa090c0dd41038262085c04880a30e3a1c5438c8b451d023a343a38dd30f123bec07183af00aa10ac3f98dd91b6a090412281d519f2053c01a80c90dfe2d2c5a385bb06c6427c0c387410c7e0acc1c281eb02061d920eac4d508ea056c01a9383027a031407884bd1226127c371842f11b205fa071c71d0fba038a05bc0b7026613547e081fb0b7607520fdc21701460e8c23c8d6c83ab04ec1328d6d13da25e2071c2ef1b4502de7e08d55026e085c23b80a280b3135458a81d501c62d0c6d98ed909c20fdc01f83df1d4602dc02c851103f628621fbced9029a3f046578da113863ffc79587231aaa125c01a8b452515038e0ea849900c21ac47e0803f07be3a8c1ea85111ad21384742827907760fdc2a5930301c512667e0849706d30da464444979a4e03521b4c2170282357a0eac6b109aa07541b483a3031a3ca483f868d12c24cfa1b4cd550426075411d83df119507566b58d27042e07541d18f290cce0da42268ceb08ca04b40518ec70e35113610b8d27089a05020eacd5f08f6349c0ea82171f8232240a0c6b109aa100c21580a3029a1c540a088da8907092429f85a900aa1fcc8a187230d52202438686f488ef11dc6b644798e3a1f747408715012242a433386f50d521fbc65189ab18cd11de38a8dd30e3a3a049c28caf0fe63682236c0051ac911ae290819d1ada357c2d7850d146e0ad468644598b8e00142a780f71b6200d44688574833b44fc0ce8516889337ac63344479bd6367a221c0051acd10ae80680a2881736241f6c0051b050f668768c82879f001468c43cb8b72293a1dbc0051a8d0eb60028c2c873b457c68c43978b462cd21c9c7dd05dd0e469138058871300145f7437d847237141ac42eb84920baa1b9cc430bde34b21b8c0051ac50dbe1248a2486c7085451f42bd8bda0af21b0d3c121e50d6e27a8c7a86af18046894355a4a60d545e4434f83c613d49d9434d88662f221a4c4f5238237d21a3c1e1236d0cee0028c208673199c1ec433783da3dd427442a586ae0e8c26d92870549) (ReplayFast.packedGroup 6 0x52413b8ea3058e136c2c385110b1a3ba43048025004e1a0c332826123421bca01ec3df00c20f5422281cd1ed600f202ec0230b4209dc02e85e30376037c75e868f09b6479c126828d0046168402e85e30376037c75e827709b61a3c8f3824d025232a45f7803505490936002824d1872339418cd26d055f39cc863424d8c220cea06fc1bb004601742f180df049a0a360028c9c849b008c02e85e30376037c2d08129194a32a44bd83fd0f4233ec5a28c6522d207fc5f74129800a06ea06fc5a107fe001406f8d9319f6037467281ff1871037e00285a1025207fc0568e170a4215ac2b6826501be43cc46e88ed139e0cb418d88de82530cec0028213025203746d441bb804601742f182771aaa06ec75e868f09b6479c6448c231abe084c01a80d5014a1c546e987f31ad906ee6448d55004601742f185a103760a340ff80ad1c2e14842b5856d21e6273c18d8d5f049a35b40d4824907061e1a146cc3f1bd631320ddc1fb1aaa084c09b80a30e2a374c0dd8d6c80bb008c13b800f00ba0abc75e8005051a068a157c05d055e008c2d0800f01660c6419c81ff06c60d3464f8cfb18c50d8e65a8cfb18d50d3670b820b1e7a048c0f28b4c8673008c2d0800f01660abc02e83890633001418c8f3d03fe385c091834d0672364c67d8ce4869b369c67d8cee8673082c0028d6103cb19dc26181e4863300146208c391886472426187a10f6a20241a6405d855e003c01182771aaa017475e8c4b042a068e26d84691db223844e1849f02da1bac11d808a82231ecc26a86b1010b374c3c4909f14b2142421d84f7019d0176157800f004609dc01f8319189632bc6d98da11e7a07fc70b812319ee1194064811109aa1ac40a688db097a11c407890ef167e01744b182cf05be068c04243199abe322401185a11aaa09dc6b484331a4a1c8c3c58fff14b2053426a881c862b1ca495a42af8046168400780b305b20c540028319193a00d415743198b42137a18ac02304ee0c6418a432f89ea0e3a18cc00f07ee35540988368862b35a40078d5505b2008c13b85a1026e028c38d8df9062a10cc6ea4315801e32bc0a08da0861b0fec85f42ef8cde19c46c642eb87fa326a173c56107f10b66109890e855f0ffc49282d8807b0184163803d0721090e212849c8143085c12180a0854b084c8b1429b849230a2146cef11ab2085c61c42778bce003c2f2424387261c72065c315041e34d202cc3fd0bdd008e02c800f00461af413b803f019508ae1098035026238020b9cdeb1abd037e1248d6480b3008c11580591b1205cc1ef86bd01be093c52d41738456102c02cc03f00461af402c83df0486248c2e48a5a81bf0f7c0b9405980b2008c12185c90992133c49a405980b2008c12185c9007e1af413c8ef680b3008c12185c90456037c054805881bf008c121822b1f8200146218ca71a5a037c6d342439ad608ae01186bd007e090c13c822b0b7a3bda115c22b1a9109f60028d6082e725940b9933e8457008c35e803f048608ac13cc9650fc2385470490e084871c1c12141e583ca1cbc1f78f0f0811090e1218c1d004609e4121827d0fca0a34639803501f24a42146d1db09da16f4834871d168a3a043d0910d082109f613c8243079e008c13c8243006e087400292911f82324a13ccd49048700fc01186bd124608ae2df8ef682e700fc1df40598d7a1a8c6ac80051dae252a025c1330cda3c8c4e2871b07de4a92011c05900460cbc221804b004601647e0832f016d012e26a80231d7a01640b9804b001e352c14d82428097008c0b98ebd1a96008c02c817307fe135419781ff0456360c670898b19f61ecc0258de8845701642dc805909aa090a0b9c059004602a41978fc1000a05cc00780ad04ca171c29088e911ee09241464173800a135475e8d99126a130c6b040b7800a321a043c2491ae5012e3c493de80570e8c6a2402380b23f04011800f0056354400285c700962fe46238c5b07be3a8c8ed82491c162892025c005009632ac65f8f8907fa17bc640404b8b8e00142a780f707fe021c1248d6700c23a8c8ed82c72006382c025885b07f1021e6d88f890bde350a015c0590046003c0158289075a0164011800f0a9e03dc144802b000a361483287a1168a413c6c091210aea351410584308057008c007828900b2008c00780050a9e03dc01f84d51f82171c0158aaf016e130c620912108d243f43478fbd206a30e48f381030ae20e641d481730766021a05bcc4505d62fba015c0590046003c00285c70a9e03dc7e0802b22321e845a28035210e1fec04f820b042603542ba80fd1b2500ae0028ca907fe413c22c8da8804709e46a6827900b23544582800504562aac61685b900c200fc1ef8ea3016e008c435802b055e2c348f18e8484572c146a88fc1076e018416380b70b7208ac64d803501ba0ff43028c97203231cc1528a6084570edc5828061058e02dc1ef85b9007e00d44359285045603f4530427980b23f0413c8b43000a0b9c6218bf5157231642e383df1d4602dc0e68c571ed609f2173c2e51af20f7c0308ea3039a0b1c7e080b71ed645cc64685c707fe03741b785c71b7a00d44668d5904264062172c0051b5e171c01a80051f82329c06e8da7119a0b663078d5884f3016413c833b18560f7c0e68ea30b823f047b582d905ca0b9c5f988cd1d0a))) (q (q (ReplayFast.packedGroup 6 0x73623484cf1d5e07c401885ad048e07320f8c4cf008a08947be8503054e0a8481a8f5f052607c40fb81810f920612088cc290b5a04440188247899e11a4264810125a2053425d8c2718561a3c2ec83ab22421fd460f81c702050916017928f23dd089e01781b683ab41240ea41fb8e3239bc2fc41df83be19e20f5d1d3062610dc21a82c105a23fcc98241e589821a3c2ec83a71f1618c481a920083bf128425286cb076623ba0eac0d51d05049e0648127056a44f20e6d39517e9044620987a31cde1d8c0248110830f43c45fa405b80b6061c5d540bda39e02f20c3c05b039a061c0ea80052122215c66d41d5800a413c61641cda202061a0ddcf2d057506c62f58ea4834708fc0a68a9a830f016c1ec408587fe0baa02dc05b010a05f60028bae82e70874791414f875e1194048853f07e21ce44de87d90f1614343b78fbb0b02002421d86a91c09021602d9101010903761fe8b5b0b5a33ea067c1670fd1021604280cf176e037402193d70152385c10580ab0246053c1ff8b74829f16e40f28cfb17190376203800f1769033e04280cf01ba053c0c3817d0b7205ca0c3c0cf0b722f7a06ec0dd16bd05f62dc8b8082e7170c26191c917c21e8469383230f6a0cac5c9414f8b722daa067c407001e2eda042c085263a02147c180cf1c2e082c2d683fd0986103c3d087b5029e262c5c6414f8f4220249198bb4819f4f5c042d04f16bd016e067805b2202021208ec933126e148c4984089862e19840444085823a43b49eb8084823b413c08e41418b4e37ba094c9bf18e104768768be882234cf45f3405b8252044402180ab1c2e089c3cb840700b6169c2a7809908f64f5c8d780ff07ca0474142867714b90446094805b0b4e14fc0888c21009e46bc11f850d1251047642b8ccc80b7016c08e40bd82c602f4010816908ea47d497087f50bfe09d208ec111023904a609480050eb6321a094c1110251016e261805a8253001408ecd6302273e0c6104111a5f6421a067c0cf202a413c61493d710ae335a07fc657122e38c487940cfa1da033a07ec15b08ea473c75880df85e60344796822108ea047428f91ce819f4f5406f80cf080e003c8278bf481bf033c82785b9246a1e843da87a30f36262c080843317ca117c6938bf8819f413c5fb408590ae317a03fd0652056003202ec8bd2102034402f8fa506264cb202dd1fb205247fa01ec53f0b4e3a62012c14708d239fc2678eaf22c1008e012802304ee233401e805d004609dc01280a90b423f0407e805b0b16008c2d080250152017401e8fc104ee03f402d814900fe178a02dc00518822fbc60183ff19f500f60118025007a178c8908023007a178c2c5805d000a008c13b80250b423f0407e80b707fe10343d08b4524da333a01ec05d004609dc01285a1119a00f406e8d4a807b016c0118277029200f402e8005001e008c13b86bd004a02a469382e5048e0914159405b804a02a40118277001e02149cc805b00ba00141ce8d82810b0e8c042405b80ba0014007926300460094054803f0b42033c02d908f047238347678247111608fc0b68ec32261033e02e8005001e498c012802304ee02a42d080cf01be0acc1ff8aee81bf34ac82c8ca4819f43241b940cb847e1424067405d81963f0402e802304ee009407f8d7f0226037c07f802304ee01746bf8149007a0442089c3f503f9044602e80ff1afe003c9cc40ff80ba008c07f85e302223e246d1817319450446011802501fe178c890802301fe178c02e85a10b16368c0c38ca281ff03fc02e802304ee052401e8d5e810b051c34984db23ce021207fc05d0a82357a065c0250152308a02ec0250152308c7e08d49004a008c02e85e322423224011805d0bc6032c1e1814f03d607ea02ec02304ee0094466805c8197008c13b80fd004902161be82390de60bec1ae405d9f82003c012802304ee0e8c0a4808501fa1354358805d195e32b456b929718ce085c2328f2308661f5c38d814d1bf2236c25e848d08e611c419a866706521bca02ec00f00aa100c02e82171b6633dc23281d480bb017407f4085801e0274065808501ff349c65680d502810216007809d0196322402ecd27001e05042268112804b3f0402e802500ba008c04280df8b16178a042c02304ee01740a4800f00fd017606f8ebd010a017401185a104ee178c26d868f23ce352407f8c93185a0c6466d40ff80ba03fa06fc08500ba008c2d0806f0bc6352418680df1e7a385c091856b000a3604261836108ca09ea06fc05d1a920c3401185a1000a30b40ef817d122102160428ebd001e017401180df07da037c18685a1000a0c0461640df84ee003c6c48c2f14c2068a042c00f00ba351401185a104ee021479e81ff0246037c18681111b1a33ec67041119c2e037c6a5820b03c9037e0078c951b0e35fc6c48cdd0126015433b840308661194071848d0a7a0442042c05d004609dc0078d450b42102c6938085061a037c6188bff22ce19dc53b84c308ca3c3a06fca61000a35146c081df03c902160118277001e01743588d2709aa102c6a285a1192a361c6bf811b185e337404980550cee100c530846501c614f404287cb0f66156c0d8848c80bb0174012805d01be162c2f1802281bf01740118149001e09dc03fc03d273100961ef8e85236601fc8d98435086e0fd4030803f0046) (ReplayFast.packedGroup 6 0x82c2b6926500be06a4408829b17d907767be8503008a4eac0ee860b23160ca47eb83da82f7003413688bf127e38ac4428948820b0ffc0249135053503e6203800d04da4404007826503da080c45685c702f6179426a88b90472448c459827100be07b408280f917e508e613682351156130c30942278d623be42ce83f3079a3d5a111c26d07d608e40f68f7883bb38b46e18519037e06f41668627045e0afa0e6c00d01cb07b42e384c301c9062684590ea82f311040bc417b84da07b410188be820b01245668c190c02314a07cc4c309aa22e202fcebb168a1e842e393b70826130c02f40a780ce367404c80a720f61fa484e937502d20454166865881e7159c50240ef801e08a49a240858a1a2eba015c02b1e51016e0a28e7f1c66133c23480971d5e193402d89c280d335c40078d7280bf0ffc1fe8cb6801b017c0068baa80b7025c8358549028a38cc2678e7f1ff619342208a94801b01a4006805b00863b0202dc00d00be016c00291011b0101a6034805f001a05ec1db807f813211a42ca907a80d3017c1db805f001a05ec034807f0109030e6ce80671e2e011404c8f7d04a640d47d683f924ca1dc416782db01de030a042c0451b3a019c78b8099040a11a483d83f909ce0f6c22081b11f6e30cc6c88de9005e0ff480c820b1c7206ec0a386571cfd01fe02f817b00d20034033809908d241ec1fc84e707b611040d881dd1a9e3674022820526520a541058a611d0606ec09180d50bfa059c02e406982f6003402f83b700d2081407e8d1f020201fc6c84069800a01a40c48c2c80d30264234907b07f2139c101854f080e178c6f480f904724bfc4d68a1b0a4a2852006c05f00d205ec6418407001a003c1ff8227010a347c8aa803102023d4c0a6833c810b01241ff803303d237d44ba8e6f029a1e8c0828ed91aa100366418085001a02b46a6400d812e11a41fc8d4d040a353c5838d0701e60404260800c810b0124042854f1bd21dd2034c05f02f601a46418407001e001410282271b0630cc0e6824d1c7216620e6c407001e081461980491a3e080c8d881e9039a093c40683b11a89077602f8c1c831336144df8d1880d3017c641805f183a01a46a7417d828e477a0bdc05b1a96017e02f817d02f6016c02f8e29176505ee02f805b040a06248a58b7517662d7c1118407001e13840bd824d0112071c96e81dd006a0abc04f4223880e003c5da915f173107762dc92d28313017c0c4910116e906de10f84308313081402f805b176606dc5db8b5f176a062489092c725f106de02f805b176608145af8bb70b72153c1ff84070c0a2a3401a8b9923ba1e849428b4504164ac4936839f028e2e2423781551c8a4b342ef92cf053d068e10f8b9c811f04c45ce405f80b6017c0d1808f00be016c0db8e29080e003c6b841b79c5206da0dcca9f24760fe20dbce172296088c01881b70df631ea0dbc6c31915023e02f805b0346440404741a39c5209f2047c05f00b6023c7149320833f07a409340bf860a3df2047ce290b72385c1058223011e2c7465b8b5103ba34f2047d1bf0f42202493d875b06b5017e02f808f040a016c203914b07ca399400b80bf2296001413e83bb077a10dc21a8e13048a2c3c725408f80b6017c0cf808f000a09f46438407000a00bc00783ff044e040487c8f530992053476c8dae811f08140d181b7080e003c6468407001e023c0bd81b8849b3c5c23484cf1d5e051c8ef8e7f086a3c0434491611c963cb40138f30837306e46bc408f87fe133c0178407001e023c2e182479af204049658ed8836f08140d184cf036e01140bd8923044e133c0e18c90844f0124755929e836f16e48af8407001e31c4047c02f07fe4a148a3839f011d068e203800f036e32d4203800f044e16842e18dbf1a4e068c3918b450fe23a0a0d1c3ff12be068c6ff41b78b7200bc0db8c8a833f016c02f819f22960cea122c96904b602641fc84b30b3d07de31e8a2a833f07dc0cf8407001e2fd41ff8187020200c47378f530f4605340829228833f09141ff819e848b16e420687a31cde1d8c024819e82f73c5c0228469099e3abc2e9832307562a543588683245a110483f8f2d231605ec8ab41f797e601241ff8407001e4f8462841cd83d208647ce405f80b6017c0e6827d048a07da006c5ad001909160b48de51cd507de733827c839b440402f411184521a6c0a384a281fb026423483f91b3a40d42a284691b3a019c04c907b0fd2139c1ed8441095a3eb434a849c816f13b42988efd085e1172006d1510019017e02f80b7000a03f46b28005080e04447728d62822300145208d0a81fb00143ad8d6480bf016c102805f01fa322c6478c8d03120442094c0d510150446638810100fd03f602d805f0222081407e8069025206246bb41b98202269a0c4c469099e3abc0f841299aee448423e859881fb04446b98069805e16b40db405f8222081402f8069191e46fc3d08b451d06091407e80d480d304a4647405f822208140e6824707fe133c02f8599043e356c2dc81f680bf11a42678eaf1e2e01142d3804907fe00bc8f79147227241bc0c4820b073e0e541d28e4903b608fc07d8fd30372017c03442478eb60124954931483ef0e7c8a341cd8eb635ca088cbe9040a04443ad8c28822304445f441c782b6071a088cc250222073462b8abd03e1)) (q (ReplayFast.packedGroup 6 0x8b478b8a8b019901ee029805900be00742a7807b045a2a2c02d405980be2d5c046822d010e029c09a8058814f017c5d94059803a003410a85c100b10236029805f16ae01ee02f800d003a02341ff90ab17321e843d388091d1a1c0403d408d80be2dd2029c09700be007400685c100a611a40a28e7f07f202bc333853d0416155c74087a721d60374206408780be2eb2029c00d04da101c79e81231c2e082c02f801d0b82153c2f18053045a0994474808d010e130c02cc72f00b1021e0438b7e811b2de41248bc680a7101c00e854f001a09b42f18e170416017c2e08203117e279c47c81e3098616c45b98a8700a603f203dc01d001a17041368407042213d40f1807b0a6e09fc29e80ca80f70034053801c80bf0034002805f00f602348b28c86811b023402f833a80f7003400e81ed00f6085c51190fa80f7003402f81ed011a00140e68c410bf62cec6238e6f0f4641949288c4480bf00340f6801d05fa017c03d846901863c5c046800d04da440400e854f099e039c7578149049a08ec3d8880f019901ee006910103da00742e080d7042e36543e293b722ca0bc438c838307ce1304737807b01f6060c0c2814d02b6048c3dc84c318d1039e00681ed003a170414588bf01ce1ac426a822710e641fa073c08d001a07b400e85c1117e385497e894880bf030c203800d04da44040f6801d0b82153c2f18827117e017c2348f1707f2259c29e894901ce085c01787c522ca0bc48f78e9d07061b4c2609283197d039e88080e680bf4404073801d001a085c02f40e7811a003400e854f01ce2fa206bc08d039a3092061c08d001a00742a78222811b38a40068199011a0034002801d0b82153c20381ed018608b4059840d0f421e8c737807b1ac2101c00e800d0b82153c04680b3000a321c6a99091042a19dc02c8d25006204d466784c101ae0d12061c00d16820072046ce29001a06648808c8b22020234006801d0b8248d426187a10f6a20241aa8c84811b00340f68043220200742e0831f045a050c057820b01860ffc53191b1081a09046878af115da1e843d3879f0f4624f47468dd31cde0a0c850807b011a41da061c00d003a17046458c71018648d2066c46922ae3b742208a951319030e3d18e6f0f421d0c0f6821100660d22053c21115b901a64e784390a9a045a02cc01d001a170485587a10f6a20241aa401d800a016400e8bae80b3001400e8d6300b238a40534059803a01a4006801d080e3b9402c40a7800a0074203800f018636a40538407001e00140548e031b2d030e06180ad014d030e00e800d000a342c1a39064814f00740028c21000a413c6b04069880e003c2364059800a308402c8d0a803b030c053801d00d2101c0078bb7015a2e640068b750492101c007800d04da09940f180cc80d303dc00e80a7023a101c006826d001e11a413280f91efa01a45db8b750492204447483f90bca40d42668eae81f3101c0078bb7001a03e4203800f04da099423485b516ea092440888e905ce231208ec11d015a029c00e811d080e003c02191cd00d22edc1fe800d16ea09240068b99175a078c1068190823b00745d98407001e2edc5af8189001903f6006840f22f603761ff8b82814f029c061c01d1769029e06180f7080e003c006826d1b3a026479e8e170aca029c87940c3803a03dc5da809900ce0374203800f008a3df4281800d04da030c83d81b12756420c1ed844103de3cd484e40dd81fa0372082c8ab0a4a234a07cc10516bd0376203800f00d20034136907b047e034c06780f90c260374082c20f173103e600680f916ba078c0c840f99222406401b8b8681cb4b7448840dd81ba2db2069c069001a0ff45b68ba711f2381a034c5c7001900760069101003a01a464680d307fe07b401885fb048d034e8ac8d7680d30074880800d01ca034c2bd840721da01a2069c04901a60032072c0e51969039e136840704ca178c2e388e922ca0a6a069cacd1aed007600e8e2901f10336006826d015a080c456401d820a03e407b84cf003a051c117869b03bd0076203800d04da03dc88080f9020a003c1328fa303da05e426785c71e2e094c7be8503003a072c4f585eb1c5640d406980cc803b00340f6817b003a22ac13888b281a7070c7c2818f08f603dc08e856d23ce034c71780e7035a0f440ae8fac81cf20ac409882d01ce047a08ec407001e3e2c2b8811d0926099c1e684b682f700340f685c7101a22fc2b0906a82f33e8c7be8503001a09b42038811115a072c4f58e2b206a08e406683d107f21dc40d64105880e0034136910101f2003c13281ed0406171c45f88ad020a05e4006826d080e23342f24179846a22ac1398be881f3440400680f902f23f1c09181990e66322a0bcc0f9001a09b410181ed2202101c04b800f04ca171c79e8e17078e22fc456812321e6158421781791916130c91a87a10f6a4cac2444179810e09241ab411d927e2524291894481f3101c006826d2202003c07b80f9008a140c7be8fa30b8e07b40bd85e509aa07740e585eb023a08bc34891232756273c0a98dc3063a4d7417b81a502f21a6208ece2b001a09b42f5817b080e003c1328089039e08e40828c8b0986047211cc8e511d6148c47341cf801a09b42f589eb0396101c00785e504ca38b40e783d11b86371c713838d1d2638440c281c1022a) (ReplayFast.packedGroup 6 0x2fa460e915916bd04360868b59020e2fba086c10d022730b48ac8b64821b37ac0838b6082073c3407e40b781fa040c05b4107809e164a05bd3a7016d041689f8209064a0c1a05bcc2109b237c483e8423016d040e07e91e50af6476401f83e3227e107c48e89230a1a248431e8c4681fb039471480b881f300145d8407b8ea609fc005807b0ea903be8da814901dd03de2ee8ef481df12041e980432212039e9d581aa81cb00146b440dd870212da06bc63d01a707a427a807927b614ea066cbb320ba343a065c101024d02de61585a1099611a405b8c268187132c234915d096e057c7308b3f02fa26347f140b78a7e143431e80c301962d648fd820702021e443c786a90e021eac25b85350a7210ec05b40cb8a1a14fc8a687910f1e2d7c38087ab040e040429a85390d5245dc05b40c396be417460640b9800a308a059d2250241029e2ec902e811b09246a8407f9a8a0bbc6a8407b8e860d3a030c4332611014615a846501920b52006c22103f23f0416682cb07364d12003c4cf20710016203800d004600340038407001e00f40028370803b174c1cf8323031a01ec3468960800b01fc0288061001a0ab40038005044207e47e0803f061e029c12c825504f201345649276800b014400e800d1f8200148af8c7680a30014030800d055a001c046803f03f20c3c028825904aa09e40268b0f24ed023600e8407000e003c002908d07fe065203fc08d000d0186006807f00c2001a03fc005001a3f0403f8c86814f174c817407f8b720074002807e803b001c00e808d801a0186751851100c20f7c203800f1bb649ca03dc059073e0c8c26a86a4803b007498e833a803b101c003800f001a007401eca671d461444939401d800a101c003800f1ac60014006833b003a07fc3cb8fc90246358401e8d0a80ef07e42e98d27075613547998b15053a09546e892ac80b3174c1d586b109aa243200ec00d003a299c00e8797067501462e983a0803b101c003800f001a4e64006803f003a0cfc19d401d801a001c0298005001a3af4203800f188616e40068ebd182230e415a8407001e310c10d801d00ee08f42e989fc803b133c11e82b513f6086c6134007880e0034011800700b244840068059003a0ab47e08051000e3d9c03d80051b2e32a4697803507fe086473b84c903ca36c2043c2e30e323bec38a87890e3a1d1c09882b5043200dc193820101c214941e4407b801a001c02c8f670a4242641568051007e2af461e8c19056a01ec27c84ff1b76021c8128c5b1246170c31e8a3910be15741fc4087801a0ab402c807b09fe42640288abd000e13e46dd9035076621741fc407b801a016484c8051000e2af4156803f21be40d403d8c5b1246132431e8a3510be12441fc407b8bb23e2a02cc005001a00fc003807b067e0164028800d2732021a03dc00d011a299c0038ebd1f8201440028ca91b5a31146cb85b900f50236003800d1d7a01449cc8005010f36b4622915f1a5d0146002805080bf479c08140539f660b0c21b90de80a3014c00680511f82001c02f825f1e2e07e416882dd05c23f74135830f057d01de2648c4680bf0144003801d00be16b4043405f80be00347e084070d3608a40a3839f241e01dc71d918f059a03ba02fc5ad00be021e00690990aa2041c5a287fb1841017e00690df0a9e03dc34d82290aee2c3c81a405180a2014e2038023001901460068007003a3af40288c430b5a44643d08b4500a634b402c8d5902623f92029cebd00a5014600e800700a2016402f800d1f82321c2d3807f9aa601ee10f8af280bf0074003800d1d7a308202cc00d03f2001c2039275119a177a028c00d1d7a46fc02f87a0800f001c7e0800c800f007413e8059000a16b41fe8007003a2bbc203800d0226008a003c01d000a3594002801d1ac6001400e800d080e008c0038f3d03fe02a43cb8d0b024600f66a98ccf0cee00e615a84650072032421982d4800f001400e800702822fba003c4c3003a00342038023007e44743d087a70f3e1f7403d820b00fe017c00380051aa600f46104007801a07e46e985a707fa101c18791ed047e177c76990db01721af4028800706da0544231880280ff44743cf85a7080e48bc414882109aa177a03dd11d0f422024002800d109249f433b805f1aa607e411093270209017e5a2800500a6342a02cc01d08d9014e6b1906918410076144800d80be007400685c10a9e101c002805900f60ffc03f8a91152602cc5bd809900a62f2c780817c80ff01ec04383ff00b2017c03f8b74810f017c5d98053801a014c15b801c80f7003400e85c10e3e00340298a790039016602f808d00b20ff406e405980b201ec053805909820034029801d0b82021a053c05f16ad021e0538123010d029e29f82171226199c9bf4087810e014a046c059001a014c04e805f04da00742a78099011a0ff45e78e5520f6130c11f8bdd069611a446686b50d5e0fe411d82631d4a153406981d109ca4dc2046c059001a014c002801d042e017c2e0808d098613245e58bd11d162334078924901c9023603d800d00a600740b1907b047e021c53c80d5168a11d40864087801a26bc00e407b80be2eda02cc00d00a6007410b87fb001a00742e08ec480a7014c002805f175d014e880805f16be014c04b805f003a00342a7805908d201ec2608eaf06a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e62016c02d052e4ebc9c48605178100b69c48297173602ec02f8ba5005a0f7417a4001a712080c2698001020a05cc467938904060004269810502e612146f18c2d03af0f7488281a593a213146a84173a712134c5b0824903c637ac5b283dd220a105c5b784c50c7a277442389b70c2a387c0f386e5085904161018c0f16ba07b415683dd220a27442628c1a80034e240828001119e4e2408280010092080c269840501261214619905d0a7e13d42d18c2d07ba27444228df50e1620241af4001a7122d840008b6a820b303c8ac8b5c800f001c157810502e6233c6a54173a75e2efa082cd1d174600bc390407980f2021c00381a5271247a40e98105279504f64a48615129504162d085dd020a04f4108829702e62f32082c1d7041215ec28681051239075e20a81d684230a5c5e841738a7e08744e2413da29a14343c587910f262d1438087130bf204f40b98be083af15ec0eb850d04130a5c5cf41d783ae18f426281eb064a24ca0f5ca6d0a2e147430193ab05be3d749f7844a83af0a5c5d441a5a712075c2ed91b5034a07ac6f18d6083d74e245d941d783a606940eb86051bc6369a0ebcbcb05a22f6a0d2cba3020e34aa069c5a30c7a383c2d24079810e47a40038079010d01ee84a82a1097501e615781a5124e074c866807b16ca310c77f81e909ea168c080807901a61c2c31c863d1012311c94d84dd07561774941407ba19a45343c987131f9601ec07b8210834b47a49c48b5d182e069460881d387ba453a0d2c5a30a7e4344103846108ca1aa45fd84d30ca1068e96481de802714fc0198405012613d42d181e90ab2004c3b44197804603e20c9c37700e90386219813304fe064c10c82b50e3a1c643bd8efb01b239ec070810103be031412f84750cee056c987834282bf0a5c07c410b82a20a5c0af4087800e02e40ae810b01ca0a5c01a808701c9064e08d897304fd021e043858b01f104f60888f22810f07342198133080a024c1d78055229a021c3c5879304fe2d143968f230e06031406491cf041d04462d5863d032d042e0ae810b02661f7c126410b8c0a08d206cc11b161209fa050cbbb01422f32047cdeb1799017e5cd8deb173d00560178f52800f001c00a847b016e036402f804922b21d8c3858b451a0e0b8c176405f88f602dc0038015011e036402f9121114e3004171871d1d1a2eac12485af08a5017e5cd82490b5e448426c8b9d04560e0c1c38ba90d1e175c02f40d981b2456468386051a99036601a80bb0c0a2ed205dcb9b01422e92047c40501f200de080829310ed005604792c1011e001c00a826d040a11ec05b803701f201246fa81010e162d1439682e304fe051c114839f0d360d74158835903d6035400180d9085e03241418110811f001c00a808f08f602dc9d380bb1bc618146b140bb976a087427a91ad0f961e248a68bae811f11ec05b86050499005623d80b7002a4e9c0ae40159a1600548a6878b0f262d1439480bb021600d4083808f0149042e26c8147073e4ad40c040bba29a1e4c394801509b2082c05d8df1027902ee26c8147073e3aa40c080eb02160534181928d017504f608381a3174900560af81070349001e0038f0d0045001e1638015073e001a029c7cb0f1245340e64015858e0b0423d80b7002a15ec1448192802b4e64029803f013604f4786827f006e024c2bd8131056a1f7c41d824f00aa4534286878b130244fc104851d03ae074c4bf896b018a0052163c2c108f602dc163912105950b4602a821d15a50b2e9cc803701aa1f7c786820d049e03248a6878b0e5a05f4267842f11b23aa2163c2c108f602dc786827f0af60a2406a81cd043200dc7c6914c85833c340ae42bb843e029215bc50d053e293422d895a856701141e983dd221211049e88906855f309405c93a71e1a2d7c0838c20855b30446f58c0e854f1c249498c2085430dec58f40d78066035a108cb6b16de3c8427a863d054101ee2d18b6a8003078c2d7821100f600043a9407b83c609242d7821100f50a96265891285431e443808ecc853f3b3482d914c81bb037425c429da5264f3a14dc4d9253a0e044e68180800b0014199411b800a046a14ac005087d0a4e00289ec851b001486c428b800a4672142c0051b710a0e0028ae884ff00146aa427d800a2ac213dc005189909e60028ab484eb00146254273800a2c42138c00516cd099e0028c0484c30014627425f800a2f5212dc0051a69093e0028da0849b00146b54247800a3622122c0051b1509060028d86847300146244235800a36ca113c0051b6d088e0028bd684370014589420f800a3342106c00519ed08060028cf883ff001466241e5800a33d20efc005172107760028cea83a3001466e41cf800a35220e6c0051abd072e0028d6e8387001464441ad800a35b20d5c0051b4506960028d288333001461f4195800a367a0c8c0051afd063e0028b32831b00146d24189800a2f4a0bdc005177905e60028d1a82bf00145d0415d800a34320a8c0051a6505060028c12823f001469b4117800a30ba07ec00516f903360028cae816f02dc07e8117184a15ec07780cd023a2f2c65291591b01047608e8deb020e2dfa08ec107177d03363cb80a91f064f5c0668bcb1a56364c6768101033e012465240cd819a041c5ed4117a71203f2081c101033d02de71480b70206) (ReplayFast.packedGroup 6 0x130423084650976056c0ef4085846e083a009c00100a6021400984d32796033c05485a10162027405b847b0af6021c71287970416351407780d31a99021e2d080b1013a02dc0438d4508f615ec0778e170416034c68f8de31b05034e29f86770aae1f2c3e787891df6453411b8cda810f03dc04340cf89a6056c23a813902aa0bfa043c0b1013a02dc23d86a30af6010c077819d019e35646b180871af1033e79e8123009202c404e80b7019e13d482e81e901a6359a067c53f27ae02c404e80b7080a024c6848d0b01c63302009c001015200040098797039d004e13f808500920004009825b27ae040c1064013800202c404e80b71c2e4f5c10586770a7e168c2ab87cf1df6033c0098465041d033e11b81fe810b000402980850f2e2eaa042c00100a602c404e80b701f24f2c23d87071c2e3cf407b8351176a000407b914f09a602c404e80b708f6014c2bd80ef17322ee427a866d098a02147048a68800302c40004053a71202c400080b1013a02dc0119099007644b413f857b0512385c105824d0a7e168c33b80530aad030e04b80fe817b033c05e40bb806240c2050cdd7001d023e70d800e811b260c00740698b9a003a02fc4371205005621481ee800713140fb40018002017c001801500d101b62d1814e80d315ec9c4806908f60acc14b8bab1bd62eba034d38909a615ec0368079011e3e8c1ee8265014202ec9c485691efa3e8c28184d3008a15ec78b846904a644847578fb707f2009c03480c30ada204408c808c814315ec1328fa307ba036c2b48f1708d2094c7578fb701420fe2061c5710d0a03742f4843c81432eac1248810811f01e42bd84d30bc2105c1ee9389011e02ec06186a922b211a42bd85e11aa216ac31e887b07f214f41038d46811f2eac6f58035014101b69c484d300da140c7d18f7d0ad2175c1ee808f0176036e08e8bca811f11a45948f8a80db4e242698045011e0b242fa8149021e191c20b823b07ba0c44036408fa29e023c2bd82652712134c02283dd017611a44668e3904764c9c06d8efd1fc6477c27684fd0cce1a0c091854d09d20fe438e8715109621547409293049215f42ad8d8281b711a475788cd1e2e01141d980da811f453c9c484d3008a0f745d9808f1e2e11a446684ed1d5e08ec77e80db886a01a4013818b07f2182432e8495112902ee8ac811d1b01023e05d87d5011d02ee85c8bc1177e2eec4668a610c350056001805f000209b41028014814f195c34e40378a1a29b200ac015006d01e68e38e091df9005623d857b09a64e248f493cb229e0acc2d085dd00f600540b8829708f6101403c84c5010b15ec31e808503d500562d0847b080a08841488e53029603540c08185029a03ec00a80791d2e2ed203ccbe117a2053c5cb4037a71247a49e5914f0bba0f7401b83b300da3f8c061817d0caa1872034c1bd1f0a070201bcefd229e0f749e585dd23d24e24022857b00d201b40618469006e0a6c0de81c1028e3e12036cbb3020e3582034d3cb0bba453c77e91c707ba47a42699389008a0884147829100d206fc3138f6d057e060c0c282cf059a04548b8806d034e21946b38107177101a62bd84d300f6035477e8e2d03e600de0c580271e2e030c21a84690c664cc41fc400380be000c01b4055842e093201bc405006e065a006c101043e43a2001c00304da081402f80010af60154006815f01ca086c0f8400d9efa10bc1128503008a299c0fc8f670546029c0c78fa5001a49dc0c6825123a2065401a8133254207742628efb20950156001826d040a017c000806902be093403481cd01ca15ec02a84cf08d23abc0228221073e07f40a3817d1cfe10d434480dd037611144ac92cf02ca05fa034ca670399015613f821f0b3203e2001c3c304da081402f80010af6015428182251f463df41f2842f03f23d9c1518fdd1d361f0413582b11d5a0b7407d8251229a1e2c39680e50266000a02ac05f000201a41e183e5008a015403c829704bd01e68a687910fba1e2c404850d078609b4202857b0a7e3c6c2d190d100f2092c2c0846304fe08841cf9327148a295c2ef86bd0d561fe41624055a29a1e4c389805501b602ec2d1876304bd036e3b18188817714341e183e5008a15ec98c84cf077613b489f829f149a0adc22780ed149501a68a6878b168a01a412640798a7e168c10f87cc80d33c6c11f830f036e09fa02fc0010172017c157847b00d215ec9c482b3022501a69c483c30219017e8f482af00f20e7c110805f00de11ec2bd84d32796453c0a985dd07ba05c405d8c4300d2316205dc0bb1806311c003c433098a19b400340bba29a3c6c3c9823f0e263a6c0ed8b3c80f3017c23d80450af6134c9e5914f0bba0f74351819d00f235646218c59010f143433884c514dd01e62bd807b0092308429f8405012601e460f407b82b611d403d40798cee11ec49d814b01c623d44c4405f80be088423d857b09a64e249e5914f0bba0f745b7817116ca01a6262863d0a1a07aa02fc04500bd007e00f806880bf11ec2bd84d327124f2c8a78b6b16c617741ee867716de1a8c5b2819d098a1434537402d88ea037c8e740118cee04d424687b30f6e1d9c77d801101b5001e23282371fde121a000c087271201e41018007000200b402f80bb119e134c6f181e903ae351a05dd3af27122eaa02fd389052e)) (q (ReplayFast.packedGroup 6 0x178420d405f801a00046b2401f80be016c00683e307d2476431193ab124e007c6ed405f9e1a016e00680d2809700340008d4e807300340874029820a0036006808d001a134c007401586420054438845b1065005607d8455106d00360068015007221a40218e291e7a02a471e8d5900b200a4269803d00b61a8c6ac8bb51a9a012c33893b08097012c681405b9b7e2f6c6c68387020218f43f18886805338a44938e171e7a47641f18f0b035e00a202cd1c71c1243ca01cc24d002b003400a8039007a1c1a020c03b1f9203fc0ba90928073005400688690f2e010471293ed045a38f475f820b024601e401c805900b6017c9e593890b4201ae2328677086603242468d250f6e201477d80bb17720e1c26286da80bf19dc66c8433070e16fc262863d1a4a1d6202dcd5d0cda16fc2628ccd08ca122c4a787b707c63bec11b8bac80b3354403f84c5199611942db80cf129e0f8c5d540398d46355c6ba863d0125005600680151596003402c820500b6039402c827f0cee005401c800d27ae0a340ae820f0062014202cc0a900190056006803900de38a40728015045a09fc33b828d041e014e2328433057208da00ac797045a025c0d9813902b642b423a89871d6222f418b80d11e5a0cd42f58014809707b405a4039807209b40cb4039801a059405493d71e7a048c3cb827f1c52030c191804b01ca057401c820e80a310cc028404b8cde19dc113400d8096017c029800c8097017c006804b00b200fc01e8c331812310c0f6806b016a3142035c0b10299017e006804b27122ed202cc1d30019012e006803f0096016402f806b00fa00f4269813d1aa218f40a78d4a80fb012401e85d101be04f40178cdb1b0200ac9b287190e3601de7378df9032501ae006804b27120164269803d007e017c035807700fa020c5d940938cde2532041c21701aa19b426280a30e3a1c6c7408df91e5e3d0203ed38900d62ee203bc0931aa22e2c5dd8bbf0b6e18f49f28465075e100c33684c50f761ecc3b387ad1ba61e2429e86d714b2427c354843b0a1212f4951859e80d74e240a18bae80bf01ac00684d30096017c31e814f184901ae615805f801a01640a18c2080b3003401f805902260164006804b271200fc1ee806b1766017c5c4406ba6f62ee202fc4c505f1016600684d307ba4dec025803d2712016402f83dd26f60554035803d271230ac080863d03da2764713895c80bf029c618405987ba4dec0aa8b6916de18f4219866d098a299453888750c3e0472025c00d007e012c02c8113007a4e245d58a790e2a4a4c5d74059801a012c9c490cd00b20a9c3b14059801a4e245af4053809200fc0ea404ba74e003201fc4d30136056c8568475212a06cc758826f25c2017c00d805301e100f62ea93ca804b0aa4106400d801a093200ec133086637ec791400d803a003405c8025007a09dc09e824101c6354201ecd27022500b61348d94801b007402480b903aa11d40ad8eb1003a009403780af021600b4006827e805b056c13682050059009600e8049017211a42678eaf02be075200ec197004a02e407c803f003a00f4025404d8cee087c15d8e8f0e360fbc6fc825c807b00f4136820504160a2c0b8821b03f20c3c026825504b249da025c27f043e00f6072804b03950076136820500b2007403b823c804b00f405c80f908d2133c757815f004a09fc10f80d501461c543f581cc804b11a42678eaf04da0814270803f1e4e0e7c0be81471d523c0421a80eb021201f46e88083004e0094959851303b100f60cb803d01f1012e219804a82cb008c0bd405f89b2017a053c47b1aa20cc431e80a7040607244ed861513b1029e03c8907076a297c28280a682bf22dc02f4155a38e3824853405f8136414c8f5854900bd053e262866d1272185449b414da5261c240c3402b8cce19dc015414b8cda1e920a1c5d101bd04f60178d9503da131a08ec1b30d39012e2db804a822b175420e41138092075207dc0fb085e115c19040a1808602842a1800f012e0fe403490bb08d20434879910909ae238a086c4270219043e0008c28821b440c1438438820f00045db4105800235ca07fc3e11eb103be10b80b881cf132c2348e6922b9038e33685b70c7a04f206bc5b701ad037e35884d1138e4f7c1f98793062a12ea06dd3ab1fe9034e00081ac815f07ec303400387a60f74220800280a70f7488480e70779004e7d982c30c4e43ca001cf2d120d0006058857b00a6000404e80b7002602bc26993cb23d202b44bb820301a6092413288810af6010c70b856b04ca2ee41e091c70005034e0588001013a02dc00980af23d22bd46a289771aa219c42628053175610cc0808135091e1edc3cd92d6819f10cc11b8fef091d02be057915900a603e2057c0530002004c05780490162027405b80cf01a604e47e281ce81a73e0c0e840cf815e08dc398870f0ec602be7c1817a810f04d405d401380a6004c04380af22b22ed2057c0b10002027405b914f00a6033c0548f3d07ba048c8ac8249015e3c6c5e140afa70a19dc3e587d10f1237e47838465229a2e3a043c0130002014c043827f028602bc10580f91e721c8c39388091d1a1f7412682490a7e16a43f7855722d60a0483c87f921a9021e8ac80b10002027405b805304be4e143e587d10f3237e43f786a90cee10cc09a8061091a) (ReplayFast.packedGroup 6 0x432068c0ad016e0c7c00980971c2e15ac20e8043015615bc06881b9025f05dc0d440d1a12200ea05bc043239a09fc05b89771ab902de01d827f0d7a015a050c37f1da9010602b803b8142030c70b809d016e08c4068803b0072453c01c83dd014e378c05d403b846203441198231007215ec02080e1007611ec1f18a130176143415a819d1465025605a80e480134f5c07d800901520382004c1370cee14fc70b820b001204dc09786770086119404a87cb0fa24f1c6fc848d085e442405d4137813a02da086c10d07f1049e8e386151fc5048610b803280ab01540e7411f88ea059c04c813f0cbe0fe2000c001251d047600085268237000446340c18002030208bc00118dd044e0008b80821f00045c1410b800232d2084c001194d041e0008c98820b00045bb4103800232a207fc001194103f60008c6281f7000462f40f5800231b2077c00118c103ae0008b7081cb000463240e380023172070c0011909037e0008b7a81b3000463940d780022de2069c001150903460008c70819b00045b940cb800231aa064c00117d1031e0008c9a818b000465f40c38002323a05fc001193902ee0008c868173000464940b3800232aa058c001197502be0008c90814f00045ba4093800231fa043c00118f902160008c8080ff000463b407d800232f2039c001191901c60008b8480df000407e40618002033202fc001158d01760008a80800b0004002405b9f8200e2028c11701de09d2025c1b70e2a1e2438e87dd1d0200d4098821f012214fc68b84010a1a48c42d193c7235a3eec74785810c9e108427784f306d63cea01cc001038500ce0008c8280630004645402380460fe2014c53f0b46081a011c9d7004612da012c5ff08e6008c07a84b6804711cc9ee401d8c06153444940058386039400e8004803f119411b93c70e55007600f8fc101f206b410782372636007200fd1af207e095c01080bc803b44048fd81cc8013168c2ab400581ca001400480a9017100260048005004603e40e7801d050a365421981330e323bec11b80bb25aa080200ec24d0092085c2d48624802300bc0124009800a002457a80b88013001400480231efa0af49d580f926ae08bc15580230092083c83d8157027606c402e4009839e008c07c82951d761c6477d8e6f02ba078408084330266066c00480ba800b00a400280e5035a09fc00e8023003e045c0b282472122040421980310a7e0744880809508ca06442008010803f09fc1268677270a1f446fc801f04e2424421981350345007e13f93850fa237e477987cf1df639bc3e587990b52085433b80852122055c13c827d02360404219803100c2021c24684c1098a031400480c707ce11843b081210d520c2c769801f0681007613f8023013204dc00e8223048a0a1433b8d95008a1c6438d8efb1bf210cc7c98237010e12340d58201018a11840b1803320f5007613f8137007205941238433036e298433b87190e36007477d8df9098208dc043848d02c6074406284611fb21d8201cc27f026e008c16c803904be14fc33b85a926dd00e604c8ebb0e3a1c647408efb270a01142198f93046e021c127820d018a058c83d847500673cd4059400584fe008c00280390066088c08f827b050a00c48488677026a014410040398e0e08e2019c27f0072045c0bc8165048e424401981350cee01440e8403980461c1c13f8275028209c49c2810108661f3c77d80d8800b09fc011809d0ffa00d408d80050072038408f4005806a09040c48151000a02940f081010e3a1c643a38e6f1df601c40394039813a046c01a87fd04fe008c052871d1d0200e49c280e102f100e601a809d01c2096a014c029015a02e4056827f004600e412081890426046c08084e90e3239bc77d80be807309fc011803901f101267c981cc8073073c09b8213066d00a60d6802902ba440413f8023007208e41208189032a42440f0804f0196079201cd101004603e413f8039212207340e7820f009e04040f081268073045c0cc81e1020210cc59e8f0501b100a6011802902ba073c07c8f8f039900a6033802301f2073c14a85af0fed007e1748072801b05149f6400180020034025801f009239e46b9804b00fe012402d87630e124a4c02f401f8052012c024801f001a000401c8f83008602b40548e3d006201bc0f690b50e16344c14c8d5a80df34846a2810319c500a601c8e290051012e000800d176e4e2402d401f801a000403e8043009638f47148d011b7a007c5ef80490125012e037804900fa016c9e585a1008602ac0918e291c7a26740068001020200a4053804b015e17746718d45033e3482057c433020202bc23282371df61edc0a593a3091902be66380d71a09012e03e804300b6267471e93cb0b4201bc7148029014e1e5c02540a78866012400680010ec61c2c3968d25046e33a2049d1e1046d01f60068001003e01f462b8bdf00fe36b404993a91b79024e00f8001001a01f45ef807f1b5a012414e805a80ff074c02d407d8072016c03e84d300de01fc024800d000204f414b859903aa363c5308e4500f501fe037805b007201f4269800d07ba105c2f0800d00fe0acc2cc88cd14c101fe0068001027a02bc690407d8072016c8a793cb0bba01bc024800d07ba134c03d81d480df0034083801f80b6007c1f1806f09ba1062037c3e3001a))) (q (q (ReplayFast.packedGroup 6 0x400182170159003e008809b1bce134c84a800108f6473c06d801b221203c2001c001000e003c00281330022134c23a815b09761aa404d8de70cba3abc85687df0052036400180b8801f00bc0008007000a003c15480ee801f004400783dd000a085c6ca871d1d02377c2768907002613d40714013805a0002007c005001e0d9405d400f80020244003800501de007c05c400d80224e2400280a6800f00442698001000a47a400380f7007a10649c483dd0226043c05580df00f60324200806d01d5001e003801123d2134c0008005001a032407b811527ae03ec23d800f001202dc03e8d590ce2033a007c47b016203fc060811b00a50036003801123d2134c0008005005e03dc01e93cb083216841ee807b023a003400780b101fe0314262804c801f1194021807d021235640928faf23f5003606580f5072e03f2003c00500224c74064802f0002134c1cf815323d203dc01e93cb083216841ee800700fa032c05881090c7a47ec2868465025a13143c58791168a1ed438080a509123b34088842f09da3bf404340078022134c20c83dd007a03dc002931d01920004048839f02a60034110804500f24c9c0078465025a0434003400f822e03d407284c50c7a00da006c00d01ea039482e80e2801b00bc0488465025a001c9f280910f661ef40208eef22dd001e0629141016500060088001000e001400780c9119a00ec07b800c801f0004008800701ee004c4668d45001e29840029389020a04c40db871d0e2a3a043c48019018e1f7c8d691fb01b213b400e80b8801f004c000800501ee003c0834013802e004c0038001002a233416c80052712044c06b802310d2043a011c1b70e3a1d1c19780cd1d02034c02e804b1bbe037c276801d87ba241a00cc8690001005e0098007000223340f682fd05b235640988336802b001c00088cd04fe001400980610262085c02d833700dd004e0028039001f25dc0004007800a00c2000c005006200140008e29019100062678469000a00440098033000e003c01e8127002a005c0008147073e02bc14d8878802b133c008873b007a41f40038013013a11a41478015003a037400c9181274e03b200cc0270032051c0b69073047a45744da81be803b009c00c82a51fc6051c83983b31c9d0056008907d0522133c0938007000a061400a8865015d005624d8014802f133c0938831099e214c01e873b01d2005c8e38859089e0f747308850802f133c234849d02fa263406e93a721dd003e00280330242001c04d8013013a203c11d81470251001e008914f001e00442678469000e12dc2c493ca800f133c0078011024e0f7423483f90a92462401980131d5e02740028017000208ec0038b3f21de007416b8edc803b19340454017899e051c0be801705ae3982007c0130022133c8a783dd08d2008c012801d001d00ce0098021800a01ca00bc4691d5e0142009c0050026008406140138026448400280e10022133c6f880330426005c0e380fb025602bc1c384690af616cc0248055109e218c723812710c90156267816f22ba2734373811880934a7441e856d1071004e890800501c200442678df10066084c057838700be11a475783f91106079c4eb8545018616cc024801300a321f42128ffa809311a41fc805f1d5e012481a8fe280934efc0794021899e023200bc1c501120de48ae401388d205bc83e915d06ea19f2008c0050071003e59f80e705b61aea003c98d04850016002800f00ad00168808007000a0044745800f000e05a43c080968023001c1a58004801f003c102826d05a60082007c4d502c6001c00780051dc21abc234801124aa0264880816922162cfc076860321fa4cba008c007001e058c26a90550009003e0b184d5220205a48d7800f03420dfc776400f89aa058c92a8065221646bc003800f0022098a007d03f002e05a44bb9101001e03b459f81590781003e0078013220205a47758f6b01ee00868d7816300ca001c1314013801e004c0b184d524aa01140108ee11e2e1abc8808425013203c473082d700c6157a010c0070009004e0b184d5000e01147be8099000a11a477083c107f21abc99a400f8022003c81f401189aa058c82a8007261a0012007c4d502c612f435a800722a646ba003cfc102c640fc00b806700c603449998e610216004400380bf00263f0481f801700ce405438380d126660af49e493ab00c639848d781630132003c708867f1c6e07d431186271fad00460688272801f001c79e817502ee40fc00980671f82005c80a870701a24ccc05f82bd1bfa4f2402c83e5077a06d40d78308800f02fc81f8067004240547e0811f00ae03e400381610179001e007805100aa00440248267000e098202ac0550471047e81f806300ce058c46d8eeb0215043633680ce8217135481340d190d2015a067c4c5019d02fe74584cf0132220c234903f00c6019c0b18b3f1cc217cc0be88c909390046008827480ab4c5c0ca405180aa014205bc03b1ab204d408540ad82660cda055c0ab0012043a055c03b02250286053897700ad025e35d816b014101fe5ec80ba808702440179141072e02fa006c00d1ea1010604993c700fd004e009800f1c520012009c043007602ac08f80130bae0102009c097008602ac70b80d121e6043405680b7063e004c0dc812f083904362b3856d0936) (ReplayFast.packedGroup 4 0x1aa001c00b0022000c9c480a11f260002005c00501760044269800307ba105c0a48007220a055400583d3088223bc9c488250406028400681ed000211ec4218081077229549d585191eba4512006c0112712000c0508007000a134c000800d017220941ee80d9040644140f481a4801b001400380110006002c0639389014200044aa91fa801700449c48003014200bc003800509a60004034808f1fa2150c1ee800b017203bc02793650e321c6c7378df91f9601d406c83770a063dfa005c0110006134c04783dd1fa24e240508005000207b47c9809480070044001803f01aa0044001803f001a134c9c4800700020014005810501de00bc00785d1216200ac1ee936501721c6438d804f00ed003e0868d50801700d400680010022000c01f9389000a002c041886900e1002e006821701461c64737871d0e021d1c006800500fe0044001800d000a0f749bd83dd0b7607b4753800b008e0d3c1eb85090a6e14e4276863d120e0212006c01109a6000c0009389000e00140838113001a00bc04f87191cde241408483dd26f601f40aa8a50801b04cc0004003804200340038001000a000c0638d950e323bec007823701e9003e0068007000a000c0638d950e323bec10b8001002211ec00780ff020210cc98b8e2102060acc0494003801a)) (q (ReplayFast.packedGroup 2 0x4f5c0548f3d0b42048c0048105022602ac075800b01ad0026002800301923cf409180a927ae00ec00380010012041c0778d450cee014a004c011000a000c06493d7007600040f6800f00120032007c0b50195003600880050006032479e8123279602a49eb803b271200042d080730186038407d800b8ba2) (ReplayFast.packedGroup 0 0xe004400080052712000c064803b2796))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28683 : (runProg 6 (evenMask 217) (s28683,get4 s28683 0) p28683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h80 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u116 116),Z5443,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1970 37),Z6921,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z182,Z4730,Z182,Z182⟩,⟨(R Z1225 u8 8),Z5957,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2342,Z7094,Z2342,Z2342⟩,Z3186⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4842 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1427 91),Z6396,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2585,Z7395,Z2585,Z2585⟩,Z3326⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5122,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u91 Z1598 91),Z6745,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2827,Z7654,Z2827,Z2827⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4023 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,(R Z5545 u36 36),Z1132,Z1132⟩,⟨(R u57 Z2076 57),(R (R Z6962 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4767 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6049 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2379 u102 102),Z7126,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3207⟩,⟨⟨Z670,(R (R (R Z4865 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨Z1501,(R (R Z6444 u21 21) u85 85),Z1501,Z1501⟩,⟨(R u52 Z2648 52),Z7510,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3382⟩,⟨⟨Z909,Z5313,Z909,Z909⟩,⟨Z1647,Z6798,Z1647,Z1647⟩,⟨Z2859,Z7773,Z2859,Z2859⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5677,Z1154,Z1154⟩,⟨(R u111 Z2207 111),Z7003,(R u111 Z2207 111),(R u111 Z2207 111)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4796 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1357 u74 74),Z6100,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2435,(R (R Z7307 u21 21) u85 85),Z2435,Z2435⟩,Z3268⟩,⟨⟨Z707,(R (R Z4891 u8 8) u72 72),Z707,Z707⟩,⟨Z1524,Z6606,Z1524,Z1524⟩,⟨(R u37 Z2708 37),Z7565,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3483⟩,⟨⟨Z934,Z5341,Z934,Z934⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6826,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2875,Z7852,Z2875,Z2875⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4526,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u85 85),Z5789,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2276,Z7056,Z2276,Z2276⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1391 91),Z6166,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2503 57),Z7340,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3293⟩,⟨⟨(R u80 Z758 80),Z5022,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1558 27),Z6719,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2783,(R (R Z7599 u21 21) u85 85),Z2783,Z2783⟩,Z3572⟩,⟨⟨Z1001,Z5402,Z1001,Z1001⟩,⟨Z1851,Z6882,Z1851,Z1851⟩,(R Z2907 u116 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3974 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1041 u116 116),(R Z5468 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6929,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z190 u72 72),(R (R Z4752 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,Z5974,Z1234,Z1234⟩,⟨(R Z2351 u38 38),(R (R Z7099 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3194⟩,⟨⟨(R u80 Z608 80),(R (R Z4846 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1446,(R (R Z6406 u21 21) u85 85),Z1446,Z1446⟩,⟨Z2594,(R (R Z7490 u21 21) u85 85),Z2594,Z2594⟩,Z3351⟩,⟨⟨(R u65 Z859 65),Z5176,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1624,(R (R Z6766 u21 21) u85 85),Z1624,Z1624⟩,⟨Z2834,Z7664,Z2834,Z2834⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4035 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,Z5568,Z1136,Z1136⟩,⟨(R u121 Z2100 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z294 u72 72),(R (R Z4781 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6055,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 Z2411 111),Z7143,(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3211⟩,⟨⟨(R u10 Z678 10),(R (R Z4873 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1505,Z6462,Z1505,Z1505⟩,⟨(R u52 Z2654 52),Z7531,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3390⟩,⟨⟨Z918,Z5321,Z918,Z918⟩,⟨(R u80 Z1651 80),Z6805,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2863,Z7785,Z2863,Z2863⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4298,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5748,Z1158,Z1158⟩,⟨(R u44 Z2224 44),Z7010,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4802 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1378 91),(R (R Z6120 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2452 44),Z7319,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3276⟩,⟨⟨Z717,(R (R Z4898 u8 8) u72 72),Z717,Z717⟩,⟨Z1537,Z6622,Z1537,Z1537⟩,⟨(R u101 Z2738 101),(R (R Z7570 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3496⟩,⟨⟨(R u27 Z954 27),Z5361,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),Z6848,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2879,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,Z5841,Z1199,Z1199⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7062,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3166⟩,⟨⟨(R u91 Z541 91),(R (R Z4822 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),Z6264,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2529 121),Z7351,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3299⟩,⟨⟨(R u111 Z768 111),Z5039,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u27 Z1570 27),Z6725,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2790,(R (R Z7606 u21 21) u85 85),Z2790,Z2790⟩,Z3578⟩,⟨⟨(R u52 Z1005 52),Z5408,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1880 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2915 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3994 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5491,Z1108,Z1108⟩,⟨(R (R Z2036 u8 8) u36 36),Z6950,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4757 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1242,Z5994,Z1242,Z1242⟩,⟨Z2356,(R (R Z7106 u21 21) u85 85),Z2356,Z2356⟩,Z3199⟩,⟨⟨Z640,(R (R Z4853 u8 8) u72 72),Z640,Z640⟩,⟨Z1476,(R (R Z6418 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2632,(R (R Z7498 u21 21) u85 85),Z2632,Z2632⟩,Z3357⟩,⟨⟨Z887,Z5188,Z887,Z887⟩,⟨(R Z1632 u16 16),Z6771,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2841,Z7685,Z2841,Z2841⟩,Z3649⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4062,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1140,Z5604,Z1140,Z1140⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6976,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z300,(R (R Z4787 u8 8) u72 72),Z300,Z300⟩,⟨Z1307,Z6069,Z1307,Z1307⟩,⟨(R u111 Z2420 111),Z7150,(R u111 Z2420 111),(R u111 Z2420 111)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u10 Z688 10),(R (R Z4883 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1510,Z6570,Z1510,Z1510⟩,⟨(R u52 Z2662 52),Z7538,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3417⟩,⟨⟨Z924,Z5326,Z924,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6810 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2867,Z7796,Z2867,Z2867⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4338,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1174 u21 21),(R Z5771 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2230 44),Z7024,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4807 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z6137,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 Z2469 111),(R (R Z7324 u21 21) u85 85),(R u111 Z2469 111),(R u111 Z2469 111)⟩,Z3282⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4903 u8 8) u72 72),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1546,Z6667,Z1546,Z1546⟩,⟨Z2771,(R (R Z7577 u21 21) u85 85),Z2771,Z2771⟩,Z3542⟩,⟨⟨(R u91 Z973 91),(R Z5375 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1801,Z6855,Z1801,Z1801⟩,Z2893,Z3814⟩⟩,⟨⟨⟨Z149,Z4610,Z149,Z149⟩,⟨Z1203,Z5850,Z1203,Z1203⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z7082 u21 21) u85 85),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3174⟩,⟨⟨(R u91 Z554 91),(R (R Z4826 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R (R Z6351 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2548,Z7368,Z2548,Z2548⟩,Z3312⟩,⟨⟨(R u80 Z809 80),Z5085,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1584 91),Z6732,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2800 u102 102),(R (R Z7620 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3589⟩,⟨⟨Z1016,Z5412,Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),Z6893,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2932 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z5498,Z1112,Z1112⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6957,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4762 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1250 u72 72),Z6022,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2368,Z7115,Z2368,Z2368⟩,Z3203⟩,⟨⟨Z665,(R (R (R Z4861 u8 8) u36 36) u72 72),Z665,Z665⟩,⟨Z1496,(R (R Z6438 u21 21) u85 85),Z1496,Z1496⟩,⟨(R Z2642 u116 116),Z7503,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3375⟩,⟨⟨Z904,Z5205,Z904,Z904⟩,⟨(R u80 Z1642 80),(R (R Z6793 u21 21) u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2855 u103 103),Z7704,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3665⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4130,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1144 u85 85),Z5647,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6983,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3052⟩,⟨⟨(R Z324 u8 8),(R (R Z4792 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1344,Z6092,Z1344,Z1344⟩,⟨(R u111 (R Z2430 u103 103) 111),Z7162,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u80 Z699 80),(R (R Z4887 u8 8) u72 72),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1514,Z6590,Z1514,Z1514⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7545,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3446⟩,⟨⟨Z930,Z5334,Z930,Z930⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6817 u21 21) u85 85),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2871 52),Z7815,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4358,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,(R Z5780 u36 36),Z1183,Z1183⟩,⟨(R u44 Z2239 44),Z7035,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z480 10),(R (R Z4811 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1387 91),Z6158,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u80 Z2476 80),(R (R Z7331 u21 21) u85 85),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3289⟩,⟨⟨(R u80 Z753 80),Z4963,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1550,Z6713,Z1550,Z1550⟩,⟨(R Z2778 u38 38),(R (R Z7585 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3550⟩,⟨⟨Z985,(R Z5379 u36 36),Z985,Z985⟩,⟨(R Z1815 u97 97),Z6862,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2900,Z3820⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4670,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1214,Z5863,Z1214,Z1214⟩,⟨(R u101 Z2322 101),Z7087,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3180⟩,⟨⟨Z560,(R (R Z4835 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1423 91),Z6370,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2573 98),Z7375,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3316⟩,⟨⟨(R u80 Z822 80),Z5111,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1591 91),Z6737,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2805 u102 102),(R (R Z7631 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3602⟩,⟨⟨Z1027,Z5432,Z1027,Z1027⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z6900,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2937 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u116 116),Z5452,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1971 37),Z6923,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z187,(R (R Z4735 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1227 u8 8),Z5958,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2345,(R (R Z7095 u21 21) u85 85),Z2345,Z2345⟩,Z3187⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R (R Z4843 u8 8) u72 72),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R u91 Z1428 91),Z6398,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2586 98),Z7396,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3327⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5127,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1606,Z6746,Z1606,Z1606⟩,⟨Z2829,Z7657,Z2829,Z2829⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4026 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,(R Z5546 u36 36),Z1133,Z1133⟩,⟨Z2086,(R (R Z6963 u21 21) u85 85),Z2086,Z2086⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4775 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6050 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2380 u102 102),Z7137,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3208⟩,⟨⟨Z671,(R (R (R Z4866 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨Z1502,(R (R Z6446 u21 21) u85 85),Z1502,Z1502⟩,⟨(R u52 Z2649 52),Z7513,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3384⟩,⟨⟨Z910,Z5316,Z910,Z910⟩,⟨(R u80 Z1648 80),Z6800,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2860 52),Z7774,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4274 u36 36),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1155,Z5703,Z1155,Z1155⟩,⟨(R u111 Z2209 111),Z7006,(R u111 Z2209 111),(R u111 Z2209 111)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z352 u103 103),(R (R Z4797 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1358 u74 74),Z6108,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2446 44),Z7308,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩,⟨⟨(R u80 Z711 80),(R (R Z4892 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1525,Z6618,Z1525,Z1525⟩,⟨(R u101 Z2729 101),Z7566,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3489⟩,⟨⟨Z935,Z5350,Z935,Z935⟩,⟨Z1765,Z6830,Z1765,Z1765⟩,(R u52 Z2876 52),Z3783⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4538,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),Z5793,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2284 37),Z7057,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z485 10),(R (R Z4819 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1393 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z7341,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3294⟩,⟨⟨(R u111 (R u80 Z759 80) 111),Z5026,(R u111 (R u80 Z759 80) 111),(R u111 (R u80 Z759 80) 111)⟩,⟨(R u27 Z1559 27),Z6720,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2784,(R (R Z7602 u21 21) u85 85),Z2784,Z2784⟩,Z3574⟩,⟨⟨(R u52 Z1002 52),Z5403,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 Z1857 98),Z6883,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2908 u116 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3978 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z5474,Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6931,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2946⟩,⟨⟨Z191,(R (R Z4753 u8 8) u72 72),Z191,Z191⟩,⟨Z1236,(R (R Z5978 u21 21) u85 85),Z1236,Z1236⟩,⟨(R Z2353 u38 38),(R (R Z7101 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3195⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4847 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1447,(R (R Z6408 u21 21) u85 85),Z1447,Z1447⟩,⟨(R u52 Z2597 52),(R (R Z7492 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3352⟩,⟨⟨(R u65 Z866 65),Z5178,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1629 u16 16),Z6767,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2836,Z7665,Z2836,Z2836⟩,Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4038 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1137,Z5569,Z1137,Z1137⟩,⟨(R u121 Z2106 121),(R (R Z6970 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4784 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6056,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u111 Z2412 111),Z7144,(R u111 Z2412 111),(R u111 Z2412 111)⟩,(R Z3234 u47 47)⟩,⟨⟨Z679,(R (R Z4874 u8 8) u72 72),Z679,Z679⟩,⟨Z1506,Z6482,Z1506,Z1506⟩,⟨(R u52 Z2656 52),Z7533,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3412⟩,⟨⟨Z920,Z5322,Z920,Z920⟩,⟨(R u80 Z1652 80),(R (R Z6806 u21 21) u85 85),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2864 52),Z7786,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1168,(R Z5763 u36 36),Z1168,Z1168⟩,⟨(R u44 Z2226 44),Z7013,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1379 91),Z6126,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2463 111),(R (R Z7320 u21 21) u85 85),(R u111 Z2463 111),(R u111 Z2463 111)⟩,Z3277⟩,⟨⟨(R Z722 u74 74),(R (R Z4899 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1538,Z6623,Z1538,Z1538⟩,⟨(R u101 Z2740 101),(R (R Z7572 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3536⟩,⟨⟨(R u91 Z967 91),Z5366,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1791,Z6850,Z1791,Z1791⟩,Z2887,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4574 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),Z5843,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2307 101),Z7065,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3167⟩,⟨⟨(R u91 Z544 91),(R (R Z4823 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z6292,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2537 u97 97),Z7362,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3301⟩,⟨⟨(R u111 Z770 111),Z5075,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u27 Z1571 27),Z6728,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2792,(R (R Z7609 u21 21) u85 85),Z2792,Z2792⟩,Z3579⟩,⟨⟨(R u52 Z1007 52),Z5409,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1881 37),Z6889,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2929 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3998 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,Z5494,Z1109,Z1109⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6951,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1245,Z5996,Z1245,Z1245⟩,⟨Z2361,Z7109,Z2361,Z2361⟩,Z3200⟩,⟨⟨Z643,(R (R Z4856 u8 8) u72 72),Z643,Z643⟩,⟨Z1483,(R (R Z6420 u21 21) u85 85),Z1483,Z1483⟩,⟨Z2633,(R (R Z7499 u21 21) u85 85),Z2633,Z2633⟩,Z3359⟩,⟨⟨Z888,Z5196,Z888,Z888⟩,⟨(R u80 Z1635 80),Z6776,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2845,Z7699,Z2845,Z2845⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R Z5612 u36 36),Z1141,Z1141⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6979,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z320,(R (R Z4788 u8 8) u72 72),Z320,Z320⟩,⟨(R u10 Z1319 10),Z6070,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u111 Z2424 111),Z7151,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3246⟩,⟨⟨(R u10 Z689 10),(R (R Z4884 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1511,Z6572,Z1511,Z1511⟩,⟨(R u52 Z2665 52),Z7540,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3420⟩,⟨⟨Z926,Z5328,Z926,Z926⟩,⟨(R u98 Z1752 98),(R (R Z6812 u21 21) u85 85),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2868,Z7805,Z2868,Z2868⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,(R Z5774 u36 36),Z1180,Z1180⟩,⟨(R u44 Z2233 44),Z7025,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z455 u74 74),(R (R Z4808 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1383 91),Z6138,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 (R u80 Z2470 80) 111),(R (R Z7326 u21 21) u85 85),(R u111 (R u80 Z2470 80) 111),(R u111 (R u80 Z2470 80) 111)⟩,Z3283⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4942 u36 36),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1547,Z6704,Z1547,Z1547⟩,⟨(R Z2774 u38 38),(R (R Z7579 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3545⟩,⟨⟨(R u91 Z977 91),(R Z5376 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6857,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2894,Z3816⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4658,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1205,Z5853,Z1205,Z1205⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7083,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3175⟩,⟨⟨(R u91 Z555 91),(R (R Z4827 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1420,Z6358,Z1420,Z1420⟩,⟨(R u52 Z2552 52),Z7369,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3313⟩,⟨⟨(R u80 Z815 80),Z5089,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1585 91),Z6734,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2802 u102 102),(R (R Z7621 u21 21) u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3591⟩,⟨⟨Z1018,Z5416,Z1018,Z1018⟩,⟨(R u101 Z1901 101),Z6895,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4014 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z5499,Z1113,Z1113⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6958,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4764 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1251 u72 72),Z6026,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2374,Z7116,Z2374,Z2374⟩,Z3204⟩,⟨⟨Z666,(R (R (R Z4862 u8 8) u36 36) u72 72),Z666,Z666⟩,⟨(R Z1498 u85 85),(R (R Z6440 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2644 u116 116),Z7504,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3376⟩,⟨⟨Z905,Z5206,Z905,Z905⟩,⟨Z1643,Z6794,Z1643,Z1643⟩,⟨(R Z2856 u103 103),Z7720,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u85 85),Z5648,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2170,Z6986,Z2170,Z2170⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨Z326,(R (R Z4793 u8 8) u72 72),Z326,Z326⟩,⟨Z1351,Z6094,Z1351,Z1351⟩,⟨(R u111 (R Z2432 u103 103) 111),Z7170,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,Z3259⟩,⟨⟨(R u80 Z700 80),(R (R Z4888 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1515,Z6592,Z1515,Z1515⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7554,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3449⟩,⟨⟨Z931,Z5337,Z931,Z931⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6820,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2872 52),Z7816,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4406,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R Z5783 u36 36),Z1184,Z1184⟩,⟨(R u44 Z2242 44),Z7036,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z481 10),(R (R Z4812 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1388 91),Z6160,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u80 Z2477 80),Z7334,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3290⟩,⟨⟨(R u111 (R u80 Z754 80) 111),(R Z5016 u36 36),(R u111 (R u80 Z754 80) 111),(R u111 (R u80 Z754 80) 111)⟩,⟨Z1551,Z6715,Z1551,Z1551⟩,⟨(R Z2779 u38 38),(R (R Z7586 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3551⟩,⟨⟨Z989,(R Z5380 u36 36),Z989,Z989⟩,⟨(R (R Z1817 u97 97) u103 103),Z6871,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2901,Z3823⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4710,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1219,Z5864,Z1219,Z1219⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,Z3181⟩,⟨⟨Z565,(R (R Z4836 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1424 91),Z6377,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2574,Z7385,Z2574,Z2574⟩,Z3317⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5115,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1592 91),Z6739,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,(R (R Z7632 u21 21) u85 85),Z2806,Z2806⟩,Z3603⟩,⟨⟨Z1029,Z5436,Z1029,Z1029⟩,⟨(R u37 Z1959 37),Z6918,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2938 121),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1039 u116 116),Z5460,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1974 37),Z6924,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z188 u72 72),(R (R Z4747 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1231,Z5959,Z1231,Z1231⟩,⟨Z2348,(R (R Z7096 u21 21) u85 85),Z2348,Z2348⟩,Z3192⟩,⟨⟨(R u44 Z585 44),(R (R Z4844 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1429 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2587 98),Z7397,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3339⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5161,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1617,Z6747,Z1617,Z1617⟩,⟨Z2830,Z7658,Z2830,Z2830⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4030 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R Z5547 u36 36),Z1134,Z1134⟩,⟨(R u121 Z2093 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z272 u38 38),(R (R Z4777 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6052 u21 21) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2381 u102 102),Z7139,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3209⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1503,Z6458,Z1503,Z1503⟩,⟨(R u52 Z2651 52),Z7516,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3385⟩,⟨⟨Z911,(R Z5317 u36 36),Z911,Z911⟩,⟨(R u80 Z1649 80),Z6803,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2861,Z7775,Z2861,Z2861⟩,Z3692⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4275 u36 36),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1156,(R Z5712 u36 36),Z1156,Z1156⟩,⟨(R u111 Z2214 111),Z7007,(R u111 Z2214 111),(R u111 Z2214 111)⟩,(R Z3101 u108 108)⟩,⟨⟨Z406,(R (R Z4799 u8 8) u72 72),Z406,Z406⟩,⟨(R u27 Z1363 27),Z6114,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2447 44),Z7312,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3271⟩,⟨⟨(R u80 Z712 80),(R (R Z4894 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1526,Z6620,Z1526,Z1526⟩,⟨(R u101 Z2732 101),(R (R Z7567 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3491⟩,⟨⟨(R u27 Z941 27),Z5352,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1786 u36 36),Z6833,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u52 Z2877 52),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z5799,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2285 37),Z7059,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3155⟩,⟨⟨(R u27 Z518 27),(R (R Z4820 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z6252,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2519 121),Z7344,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3295⟩,⟨⟨(R u111 (R u80 Z760 80) 111),Z5029,(R u111 (R u80 Z760 80) 111),(R u111 (R u80 Z760 80) 111)⟩,⟨(R u27 Z1560 27),Z6722,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2786,(R (R Z7603 u21 21) u85 85),Z2786,Z2786⟩,Z3575⟩,⟨⟨Z1003,Z5404,Z1003,Z1003⟩,⟨(R (R Z1869 u108 108) u116 116),Z6885,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2910 u116 116),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3986 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1106,Z5478,Z1106,Z1106⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6946 u21 21) u85 85),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z192 u72 72),(R (R Z4755 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1238,(R (R Z5980 u21 21) u85 85),Z1238,Z1238⟩,⟨(R Z2354 u38 38),(R (R Z7104 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3197⟩,⟨⟨Z619,(R (R (R Z4849 u8 8) u36 36) u72 72),Z619,Z619⟩,⟨(R Z1469 u21 21),(R (R Z6414 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 Z2600 52),(R (R Z7493 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3353⟩,⟨⟨(R Z878 u85 85),Z5180,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1630 u16 16),Z6768,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2837,Z7675,Z2837,Z2837⟩,Z3645⟩⟩,⟨⟨⟨Z35,(R (R Z4042 u8 8) u72 72),Z35,Z35⟩,⟨Z1138,Z5587,Z1138,Z1138⟩,⟨(R Z2112 u97 97),Z6973,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4785 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u111 Z2415 111),Z7146,(R u111 Z2415 111),(R u111 Z2415 111)⟩,Z3239⟩,⟨⟨Z680,(R (R Z4879 u8 8) u72 72),Z680,Z680⟩,⟨Z1507,Z6484,Z1507,Z1507⟩,⟨(R u52 Z2658 52),Z7536,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3413⟩,⟨⟨Z921,Z5323,Z921,Z921⟩,⟨Z1654,(R (R Z6807 u21 21) u85 85),Z1654,Z1654⟩,⟨(R u52 Z2865 52),Z7794,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u21 21),(R Z5769 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2227 44),Z7014,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4804 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z6134,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 Z2464 111),(R (R Z7321 u21 21) u85 85),(R u111 Z2464 111),(R u111 Z2464 111)⟩,Z3280⟩,⟨⟨Z724,(R (R Z4901 u8 8) u72 72),Z724,Z724⟩,⟨Z1539,Z6626,Z1539,Z1539⟩,⟨(R Z2748 u85 85),(R (R Z7575 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3539⟩,⟨⟨(R u91 Z970 91),Z5370,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z6853,Z1799,Z1799⟩,Z2888,Z3811⟩⟩,⟨⟨⟨Z139,(R Z4578 u36 36),Z139,Z139⟩,⟨Z1201,Z5844,Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z7066,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3172⟩,⟨⟨(R u91 Z548 91),(R (R Z4824 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R (R Z6349 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2541,Z7364,Z2541,Z2541⟩,Z3306⟩,⟨⟨(R u80 Z804 80),Z5082,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1572 27),Z6729,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2794,(R (R Z7610 u21 21) u85 85),Z2794,Z2794⟩,Z3582⟩,⟨⟨(R u52 Z1008 52),Z5410,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1883 37),Z6890,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2930 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,Z5495,Z1110,Z1110⟩,⟨Z2054,Z6953,Z2054,Z2054⟩,(R u121 Z2973 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4759 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1248 u72 72),Z5998,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2365,Z7110,Z2365,Z2365⟩,Z3201⟩,⟨⟨Z645,(R (R Z4857 u8 8) u72 72),Z645,Z645⟩,⟨(R Z1494 u85 85),(R (R Z6426 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2639,(R (R Z7500 u21 21) u85 85),Z2639,Z2639⟩,Z3372⟩,⟨⟨Z890,Z5199,Z890,Z890⟩,⟨(R u80 Z1640 80),Z6777,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2847,Z7702,Z2847,Z2847⟩,Z3661⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4094,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1142 u85 85),Z5635,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2148 98),Z6980,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u10 Z1324 10),Z6071,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u111 Z2427 111),Z7160,(R u111 Z2427 111),(R u111 Z2427 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u10 Z690 10),(R (R Z4885 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1512,Z6578,Z1512,Z1512⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7543,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3441⟩,⟨⟨Z927,(R Z5330 u36 36),Z927,Z927⟩,⟨(R u98 Z1753 98),(R (R Z6815 u21 21) u85 85),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2869,Z7806,Z2869,Z2869⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R Z5776 u36 36),Z1181,Z1181⟩,⟨(R u44 Z2235 44),Z7026,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4809 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1384 91),Z6139,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u80 Z2471 80) 111),(R (R Z7329 u21 21) u85 85),(R u111 (R u80 Z2471 80) 111),(R u111 (R u80 Z2471 80) 111)⟩,Z3284⟩,⟨⟨(R u80 Z751 80),Z4957,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1548,Z6706,Z1548,Z1548⟩,⟨(R Z2776 u38 38),(R (R Z7580 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3546⟩,⟨⟨(R u91 Z980 91),(R Z5377 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6860,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2895,Z3817⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4662,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,Z5854,Z1206,Z1206⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7084,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3176⟩,⟨⟨(R u91 Z557 91),(R (R Z4832 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z6366,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2554 52),Z7371,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3314⟩,⟨⟨(R u80 Z816 80),Z5090,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1586 91),(R (R Z6735 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2803 u102 102),(R (R Z7622 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3596⟩,⟨⟨Z1021,(R Z5421 u36 36),Z1021,Z1021⟩,⟨(R u101 Z1902 101),Z6898,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2934 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4018 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5500,Z1114,Z1114⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z6959 u21 21) u85 85),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2977 121)⟩,⟨⟨Z247,(R (R Z4765 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1252 u72 72),Z6030,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2376 u102 102),Z7119,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3205⟩,⟨⟨Z668,(R (R (R Z4863 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨(R Z1499 u85 85),(R (R Z6441 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2645 u116 116),Z7506,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3378⟩,⟨⟨Z906,Z5282,Z906,Z906⟩,⟨(R u80 Z1644 80),Z6795,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2857 u103 103),Z7721,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4174,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1146 u85 85),Z5659,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2172 44),Z6990,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4794 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1354 u74 74),Z6096,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u111 (R Z2433 u103 103) 111),Z7171,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,Z3264⟩,⟨⟨(R u80 Z701 80),(R (R Z4889 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1516,Z6594,Z1516,Z1516⟩,⟨Z2700,Z7555,Z2700,Z2700⟩,Z3463⟩,⟨⟨Z932,Z5339,Z932,Z932⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6821,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2873,Z7840,Z2873,Z2873⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4430 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R Z5784 u36 36),Z1193,Z1193⟩,⟨(R u44 (R Z2247 u36 36) 44),Z7054,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 Z482 10),(R (R Z4813 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1389 91),Z6162,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u80 Z2481 80),Z7335,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3291⟩,⟨⟨(R u80 Z755 80),(R Z5018 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1552,Z6717,Z1552,Z1552⟩,⟨Z2780,(R (R Z7587 u21 21) u85 85),Z2780,Z2780⟩,Z3566⟩,⟨⟨Z992,Z5400,Z992,Z992⟩,⟨(R u98 Z1845 98),Z6872,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2905,Z3824⟩⟩,⟨⟨⟨Z176,Z4722,Z176,Z176⟩,⟨(R Z1222 u8 8),Z5954,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2332,Z7092,Z2332,Z2332⟩,Z3182⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4838 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1425 91),Z6390,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z2577 98),Z7386,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3319⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5116,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1596 91),Z6740,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2813,Z7640,Z2813,Z2813⟩,Z3613⟩,⟨⟨Z1032,Z5439,Z1032,Z1032⟩,⟨(R u37 Z1961 37),(R (R Z6919 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2939 121),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3891,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1040 u116 116),Z5462,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2011,Z6926,Z2011,Z2011⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z189 u72 72),(R (R Z4748 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,Z5973,Z1232,Z1232⟩,⟨(R Z2350 u38 38),(R (R Z7098 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3193⟩,⟨⟨(R u80 Z596 80),(R (R Z4845 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1430 91),(R (R Z6404 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2589 u116 116),(R (R Z7489 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3341⟩,⟨⟨(R Z852 u21 21),Z5174,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1621,Z6765,Z1621,Z1621⟩,⟨Z2833,Z7661,Z2833,Z2833⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4034 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R Z5548 u36 36),Z1135,Z1135⟩,⟨(R u121 Z2096 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z290,(R (R Z4778 u8 8) u72 72),Z290,Z290⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6053,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u111 Z2409 111),Z7142,(R u111 Z2409 111),(R u111 Z2409 111)⟩,Z3210⟩,⟨⟨(R u10 Z677 10),(R (R Z4869 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1504,Z6460,Z1504,Z1504⟩,⟨(R u52 Z2652 52),Z7519,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3388⟩,⟨⟨Z914,Z5320,Z914,Z914⟩,⟨Z1650,Z6804,Z1650,Z1650⟩,⟨Z2862,Z7784,Z2862,Z2862⟩,Z3694⟩⟩,⟨⟨⟨Z88,Z4286,Z88,Z88⟩,⟨Z1157,Z5743,Z1157,Z1157⟩,⟨(R Z2220 u108 108),Z7008,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4801 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1377 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2449,Z7318,Z2449,Z2449⟩,Z3274⟩,⟨⟨(R u80 Z713 80),(R (R Z4895 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1527,Z6621,Z1527,Z1527⟩,⟨(R u101 Z2734 101),(R (R Z7569 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3495⟩,⟨⟨(R u27 Z951 27),Z5354,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1787 u36 36),Z6837,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u52 Z2878 52),Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u85 85),Z5820,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2294 37),Z7060,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3158⟩,⟨⟨(R u27 Z531 27),(R (R Z4821 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z6262,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),Z7347,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3297⟩,⟨⟨(R u111 Z765 111),Z5033,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u27 Z1565 27),Z6723,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2788,(R (R Z7604 u21 21) u85 85),Z2788,Z2788⟩,Z3577⟩,⟨⟨(R u52 Z1004 52),Z5405,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1879 37),Z6887,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2911 u116 116),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3990 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,Z5489,Z1107,Z1107⟩,⟨(R (R Z2035 u8 8) u38 38),Z6947,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z193 u72 72),(R (R Z4756 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1240,Z5982,Z1240,Z1240⟩,⟨(R Z2355 u38 38),(R (R Z7105 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3198⟩,⟨⟨Z621,(R (R Z4852 u8 8) u72 72),Z621,Z621⟩,⟨Z1470,(R (R Z6416 u21 21) u85 85),Z1470,Z1470⟩,⟨(R u52 Z2604 52),(R (R Z7495 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3355⟩,⟨⟨Z883,Z5184,Z883,Z883⟩,⟨(R Z1631 u16 16),Z6770,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2839,Z7676,Z2839,Z2839⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4046 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,Z5594,Z1139,Z1139⟩,⟨Z2117,Z6974,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4786 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6068,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u111 Z2418 111),Z7149,(R u111 Z2418 111),(R u111 Z2418 111)⟩,(R u111 Z3240 111)⟩,⟨⟨Z681,(R (R Z4880 u8 8) u72 72),Z681,Z681⟩,⟨Z1508,Z6500,Z1508,Z1508⟩,⟨(R u52 Z2660 52),Z7537,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3415⟩,⟨⟨Z922,Z5324,Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6809 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2866 52),Z7795,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1170 u21 21),(R Z5770 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2229 44),Z7015,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z447 65),(R (R Z4806 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),Z6136,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R u80 Z2465 80) 111),(R (R Z7323 u21 21) u85 85),(R u111 (R u80 Z2465 80) 111),(R u111 (R u80 Z2465 80) 111)⟩,Z3281⟩,⟨⟨Z735,(R (R Z4902 u8 8) u72 72),Z735,Z735⟩,⟨Z1545,Z6664,Z1545,Z1545⟩,⟨Z2753,(R (R Z7576 u21 21) u85 85),Z2753,Z2753⟩,Z3540⟩,⟨⟨(R u91 Z971 91),Z5372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1800,Z6854,Z1800,Z1800⟩,Z2889,Z3813⟩⟩,⟨⟨⟨Z141,Z4594,Z141,Z141⟩,⟨Z1202,Z5845,Z1202,Z1202⟩,⟨(R u101 Z2311 101),Z7067,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3173⟩,⟨⟨(R u91 Z550 91),(R (R Z4825 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R (R Z6350 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u52 Z2542 52),Z7367,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3311⟩,⟨⟨(R u80 Z806 80),Z5083,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1580 91),Z6730,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2797,(R (R Z7611 u21 21) u85 85),Z2797,Z2797⟩,Z3586⟩,⟨⟨(R u52 Z1009 52),Z5411,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1885 37),Z6892,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2931 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4006 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z5496,Z1111,Z1111⟩,⟨(R (R Z2058 u102 102) u103 103),Z6956,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4761 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1249,Z6018,Z1249,Z1249⟩,⟨Z2367,Z7112,Z2367,Z2367⟩,Z3202⟩,⟨⟨Z657,(R (R Z4858 u8 8) u72 72),Z657,Z657⟩,⟨(R Z1495 u85 85),(R (R Z6428 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2641 u116 116),Z7501,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3373⟩,⟨⟨Z896,Z5201,Z896,Z896⟩,⟨Z1641,Z6778,Z1641,Z1641⟩,⟨(R Z2853 u103 103),Z7703,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4110,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u85 85),Z5643,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2160 98),Z6981,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z4791 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,Z6090,Z1329,Z1329⟩,⟨(R u111 (R Z2429 u103 103) 111),Z7161,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,(R u111 Z3251 111)⟩,⟨⟨Z691,(R (R Z4886 u8 8) u72 72),Z691,Z691⟩,⟨Z1513,Z6580,Z1513,Z1513⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7544,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3443⟩,⟨⟨Z929,Z5333,Z929,Z929⟩,⟨(R u98 Z1754 98),(R (R Z6816 u21 21) u85 85),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2870 52),Z7807,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4354,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1182,(R Z5779 u36 36),Z1182,Z1182⟩,⟨(R u44 Z2236 44),Z7034,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4810 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1385 91),Z6140,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2475,(R (R Z7330 u21 21) u85 85),Z2475,Z2475⟩,Z3285⟩,⟨⟨(R u80 Z752 80),Z4959,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1549,Z6708,Z1549,Z1549⟩,⟨(R Z2777 u38 38),(R (R Z7582 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3547⟩,⟨⟨(R u91 Z982 91),(R Z5378 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6861,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2899,Z3818⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4666,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1208,Z5857,Z1208,Z1208⟩,⟨(R u101 Z2320 101),Z7086,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3178⟩,⟨⟨(R u91 Z558 91),(R (R Z4834 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z6368,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2566 u34 34),Z7374,(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3315⟩,⟨⟨(R u80 Z819 80),Z5091,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1590 91),Z6736,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2804 u102 102),(R (R Z7630 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3599⟩,⟨⟨Z1026,Z5431,Z1026,Z1026⟩,⟨(R u101 Z1903 101),Z6899,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2935 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4022 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5502,Z1115,Z1115⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6960 u21 21) u85 85),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4766 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1253 u72 72),Z6046,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2377 u102 102),Z7122,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3206⟩,⟨⟨Z669,(R (R (R Z4864 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨Z1500,(R (R Z6442 u21 21) u85 85),Z1500,Z1500⟩,⟨Z2646,Z7509,Z2646,Z2646⟩,Z3380⟩,⟨⟨Z908,Z5292,Z908,Z908⟩,⟨(R u80 Z1646 80),Z6797,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2858 u103 103),Z7770,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3689⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4254,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1148,Z5674,Z1148,Z1148⟩,⟨(R u44 Z2179 44),Z7001,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4795 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1356 u74 74),Z6098,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u111 (R Z2434 u103 103) 111),Z7172,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,Z3265⟩,⟨⟨Z705,(R (R Z4890 u8 8) u72 72),Z705,Z705⟩,⟨Z1517,Z6596,Z1517,Z1517⟩,⟨(R u37 Z2703 37),Z7556,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3465⟩,⟨⟨Z933,Z5340,Z933,Z933⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6823,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2874,Z7841,Z2874,Z2874⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,(R Z5786 u36 36),Z1194,Z1194⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7055 u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z483 10),(R (R Z4814 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1390 91),Z6164,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2493 57),Z7337,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3292⟩,⟨⟨(R u111 (R u80 Z757 80) 111),Z5021,(R u111 (R u80 Z757 80) 111),(R u111 (R u80 Z757 80) 111)⟩,⟨(R u27 Z1554 27),(R (R Z6718 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2781,(R (R Z7597 u21 21) u85 85),Z2781,Z2781⟩,Z3570⟩,⟨⟨(R u52 Z999 52),Z5401,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u98 Z1848 98),Z6881,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2906 u116 116),Z3830⟩⟩,⟨⟨⟨Z177,Z4726,Z177,Z177⟩,⟨(R Z1224 u8 8),Z5956,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2341,Z7093,Z2341,Z2341⟩,Z3184⟩,⟨⟨(R u44 Z574 44),(R (R Z4840 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1426 91),Z6394,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2584 98),Z7387,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3321⟩,⟨⟨(R u80 Z826 80),Z5121,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1597 91),Z6742,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2824,Z7652,Z2824,Z2824⟩,Z3614⟩,⟨⟨Z1036,Z5441,Z1036,Z1036⟩,⟨(R u37 Z1962 37),Z6920,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2940 121),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28683 ok28683)
