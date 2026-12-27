import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s23907 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1035945575126450262) (lf 155655) (lf 155655)) (node (lf 31888924573730) (lf 1035937877135769646) (lf 31888924573730) (lf 31888924573730)) (node (lf 1108003719927611542) (lf 9445453619753585475598) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2040055)) (node (node (lf 86871016292486) (lf 14228455464) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515671) (lf 98415820259340) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479582) (lf 7674737337554715590692) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099734106302)) (node (node (lf 51131384569883) (lf 139652339056726) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 720650709317550088) (lf 106115557187741) (lf 106115557187741)) (lf 61029942616135) (lf 3424633)) (node (node (lf 123705863938201) (lf 9371720695450234617886) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035945575462789314) (lf 1071941381091704844) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 567514582789767214) (lf 837756401438113822))) (node (node (node (lf 1597587) (lf 1135043458626453624) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 9298023806540972556346) (lf 7315234853) (lf 7315234853)) (node (lf 14967087323) (lf 9445723835731228196878) (lf 14967087323) (lf 14967087323)) (lf 8255135803)) (node (node (lf 10268893331) (lf 125355869110316) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 135804584968204) (lf 8120705081) (lf 8120705081)) (node (lf 6510321697) (lf 8191345269503022563398) (lf 6510321697) (lf 6510321697)) (lf 581032529705566272)) (node (node (lf 120957017759898) (lf 8412490000317058220056) (lf 120957017759898) (lf 120957017759898)) (node (lf 7084401006900703232156) (lf 8781289765007005958152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 57731273498665) (lf 13087506460)) (node (node (lf 450384154677518370) (lf 1117009267095699496) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 876635) (lf 1044925280483049484) (lf 876635) (lf 876635)) (lf 15906709713) (lf 116559776407596))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (node (lf 104465350049934) (lf 1117015866312949856) (lf 104465350049934) (lf 104465350049934)) (node (lf 123709890978005) (lf 9445669799132769419290) (lf 123709890978005) (lf 123709890978005)) (lf 114852675792889672658419772)) (node (node (lf 101715631349897) (lf 105565196386356) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 1153057303823384590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890896033) (lf 8707908158857985982556) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 122606352326811) (lf 6641602571436743295004) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 8707800026287440527368) (lf 12819325103) (lf 12819325103)) (lf 15638012073) (lf 1638595)) (node (node (lf 8412526037914533249156) (lf 9150449846254446313516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989263) (lf 1062958370958917644) (lf 6375989263) (lf 6375989263)) (lf 2056439) (lf 1144009972192886830))) (node (node (node (lf 900803497552822404) (lf 139648446742556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466531) (lf 9372063005305799114848) (lf 1466531) (lf 1466531)) (node (lf 69825498701855) (lf 8560181050895361425440) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 138551351017536) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 1112511167039520838) (lf 68723570860085) (lf 68723570860085)) (lf 1876069) (lf 3440955)) (node (node (lf 8191210140627843072142) (lf 9150449837458353291292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728417) (lf 936826793187459084) (lf 141300197728417) (lf 141300197728417)) (lf 68177036656740) (lf 963877532842246168)) (node (node (lf 7046766629) (lf 8486511174787770613804) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 1071978764487606284) (lf 14698569875) (lf 14698569875)) (lf 8389566517) (lf 1135012668542779456)))) (node (node (node (node (lf 1138821) (lf 1035951072684589152) (lf 1138821) (lf 1138821)) (node (lf 58278008963106) (lf 1135023666007867438) (lf 58278008963106) (lf 58278008963106)) (node (lf 6510272537) (lf 8117414147233648443406) (lf 6510272537) (lf 6510272537)) (lf 2039929)) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 135800021008396) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 8707854084876131860516) (lf 6510338141) (lf 6510338141)) (lf 2105473)) (node (node (lf 33537319477261) (lf 126459138850916) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399599773) (lf 936823494652559368) (lf 103916399599773) (lf 103916399599773)) (lf 131407277777095) (lf 3375485)) (node (node (lf 1008894837821505688) (lf 8264916056523206393896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 128107132035271) (lf 891800691847462924) (lf 128107132035271) (lf 128107132035271)) (lf 17114718439) (lf 774711504212951080))) (node (node (node (lf 11006967941) (lf 1144052856904466556) (lf 11006967941) (lf 11006967941)) (node (lf 130304812884133) (lf 1026930679088971840) (lf 130304812884133) (lf 130304812884133)) (node (lf 14967070931) (lf 9445795893325266255886) (lf 14967070931) (lf 14967070931)) (lf 16980598971)) (node (node (lf 10671546515) (lf 139649520484396) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 135805524606988) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 8560289158177139441734) (lf 8657838161) (lf 8657838161)) (lf 17249067233)) (node (node (lf 1302559) (lf 900815593186639896) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 8191047997842755108872) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 65977744916520) (lf 13087604776)) (node (node (lf 125905424130211) (lf 9150368781461153497132) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 891816085010481164) (lf 1925339) (lf 1925339)) (lf 130857723298000) (lf 1144008872681259052))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1117018065336205412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766813) (lf 8560289133987883630618) (lf 139103053766813) (lf 139103053766813)) (lf 141304224768221)) (node (node (lf 828750302635278472) (lf 138550545711156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 1112511164086730778) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1013431976714698912) (lf 8781713150650979549278) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457321)) (node (node (lf 122606352326799) (lf 9297933718055750565916) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 8781641045777941495816) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 15033524320)) (node (node (lf 6912548903) (lf 1008916279237279788) (lf 6912548903) (lf 6912548903)) (node (lf 663630) (lf 999913472794427404) (lf 663630) (lf 663630)) (lf 2056419) (lf 1135014320561684532))) (node (node (node (lf 900812294652502148) (lf 14228373534) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93091568025198314593337380) (lf 806222407751811080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 3542202753600629358622) (lf 8707800039481580060704) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 9445872510601273245884)) (node (node (lf 8043618171440365453450) (lf 15302459492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 990906279244038224) (lf 35738221977645) (lf 35738221977645)) (lf 7852630117) (lf 3408193)) (node (node (lf 53330676293663) (lf 1008922875233304604) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151776) (lf 1062927584632881164) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15906726117) (lf 1116999920173121560)) (node (node (lf 92919941079177) (lf 8486529189186280128556) (lf 92919941079177) (lf 92919941079177)) (node (lf 16376307922) (lf 1153049056546455564) (lf 16376307922) (lf 16376307922)) (lf 16712114389) (lf 14228717707)))) (node (node (node (node (lf 1138823) (lf 1135030264486920288) (lf 1138823) (lf 1138823)) (node (lf 368653) (lf 8264979113515059462196) (lf 368653) (lf 368653)) (node (lf 6443155480) (lf 9445624756539425865742) (lf 6443155480) (lf 6443155480)) (lf 113643749955258445950943288)) (node (node (lf 14161240211) (lf 95669054717996) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 103366105989132) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 8117459208518689669180) (lf 6510338129) (lf 6510338129)) (lf 70927023808609)) (node (node (lf 6241361933) (lf 139654889193596) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472885) (lf 1062924286097981448) (lf 139101174472885) (lf 139101174472885)) (lf 131407143297191) (lf 3539325)) (node (node (lf 1335331) (lf 9150368779262130241576) (lf 1335331) (lf 1335331)) (node (lf 127557309112518) (lf 1044923081459761164) (lf 127557309112518) (lf 127557309112518)) (lf 1144045712696983726) (lf 1008898684836642856))) (node (node (node (lf 2617319431) (lf 94568200896536) (lf 2617319431) (lf 2617319431)) (node (lf 129754989961380) (lf 9298167925027583557696) (lf 129754989961380) (lf 129754989961380)) (node (lf 16846119067) (lf 8191075029336124031002) (lf 16846119067) (lf 16846119067)) (lf 16846250171)) (node (node (lf 14429642887) (lf 13423198254) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 806232303759261710) (lf 12953526425) (lf 12953526425)) (node (lf 106390194929471084095471648) (lf 8781713137456840015942) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304224751809)) (node (node (lf 52229017165839) (lf 1008922874964869144) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 8191093033839028895752) (lf 8523358271) (lf 8523358271)) (lf 15638257865) (lf 13087653934)) (node (node (lf 95119098552453) (lf 9297969755648862617644) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465223) (lf 1044938474622779404) (lf 5436465223) (lf 5436465223)) (lf 1007733) (lf 878307492130979886))) (node (node (node (lf 1610686470) (lf 98966515908636) (lf 1610686470) (lf 1610686470)) (node (lf 4362444841) (lf 1008923978503028822) (lf 4362444841) (lf 4362444841)) (node (lf 1135030266232520916) (lf 9445777885523826507802) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719069)) (node (node (lf 405340461017030674) (lf 123157785346106) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 1126004372998078618) (lf 1153057305031344160) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1153045214430625952) (lf 3424565)) (node (node (lf 122606218076303) (lf 9150395794262824747036) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362575905) (lf 9445732839631948070920) (lf 4362575905) (lf 4362575905)) (lf 909419) (lf 15436636262)) (node (node (lf 11342766215) (lf 1144024268058640428) (lf 11342766215) (lf 11342766215)) (node (lf 15101206729) (lf 1153035862406725644) (lf 15101206729) (lf 15101206729)) (lf 1859763) (lf 1135014320964337722))) (node (node (node (lf 360461) (lf 138549069316126) (lf 360461) (lf 360461)) (node (lf 846777897163571364) (lf 1044933528968298504) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025195679) (lf 8781641058972081029152) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711704186634616894)) (node (node (lf 18143888236557) (lf 17047289982) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311917) (lf 1153042462899437660) (lf 68723839311917) (lf 68723839311917)) (lf 130307766132901) (lf 3514795)) (node (node (lf 432380750814478360) (lf 9371954881531346681884) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 1728707) (lf 738675003700232204) (lf 1728707) (lf 1728707)) (lf 15906676909) (lf 864776899690758172)) (node (node (lf 128105521160357) (lf 9372062976718496792620) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376054867) (lf 5903651735997144842254) (lf 6376054867) (lf 6376054867)) (lf 16980549813) (lf 138551888470140)))) (node (node (node (node (lf 1204363) (lf 1135032463510175844) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 9298023803242437673012) (lf 7315234853) (lf 7315234853)) (node (lf 6376104027) (lf 8191345238716696985614) (lf 6376104027) (lf 6376104027)) (lf 1121531563521933496)) (node (node (lf 3489857554) (lf 13423181868) (lf 3489857554) (lf 3489857554)) (node (lf 1515577) (lf 135803645329420) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 8117504250012521594950) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590849)) (node (node (lf 121506840682651) (lf 8264843990133075312664) (lf 121506840682651) (lf 121506840682651)) (node (lf 103915996946589) (lf 6936615357632695353352) (lf 103915996946589) (lf 103915996946589)) (lf 9076870068535266164902) (lf 3441023)) (node (node (lf 1017911383462019235) (lf 9371783751342576058408) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1044949476249747592) (lf 891802890870751244) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17248936169) (lf 783720902490964012))) (node (node (node (lf 4764917767) (lf 13423018008) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 125358554284132) (lf 7449468943) (lf 7449468943)) (node (lf 68176164135002) (lf 8191246166121964421146) (lf 68176164135002) (lf 68176164135002)) (lf 70926889492573)) (node (node (lf 270361) (lf 136351119769646) (lf 270361) (lf 270361)) (node (lf 16711622809) (lf 1044933529370951694) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 9445732879214366670928) (lf 141302345490641) (lf 141302345490641)) (lf 17249018081)) (node (node (lf 86441664369572614550798358) (lf 8264898035527627112476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575611) (lf 8781496930589865377800) (lf 12953575611) (lf 12953575611)) (lf 15638241481) (lf 13087752250)) (node (node (lf 125906229436549) (lf 9150422824656682041388) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 936857579513495564) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 1116988374428614702))) (node (node (node (lf 110511187370117) (lf 123155772080156) (lf 110511187370117) (lf 110511187370117)) (node (lf 483379) (lf 8486511197877514797142) (lf 483379) (lf 483379)) (node (lf 1135030266232471708) (lf 8191201133424225517600) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104664527069)) (node (node (lf 102814874558611) (lf 14228652096) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738222026781) (lf 1044938479656304700) (lf 35738222026781) (lf 35738222026781)) (lf 15772459235) (lf 3408183)) (node (node (lf 7010483411371519295630) (lf 9297996768450533867548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788228421268288241696) (lf 693632409685573644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846282987) (lf 16913031292)) (node (node (lf 15503581351) (lf 8265105209906579554348) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 1071977664975962124) (lf 14698586323) (lf 14698586323)) (lf 8389599349) (lf 1008911878976176192))) (node (node (node (lf 42882966872070) (lf 98967321215016) (lf 42882966872070) (lf 42882966872070)) (node (lf 93696104730989123072213014) (lf 1112519958971924488) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 8781695102167609573408) (lf 140202699612319) (lf 140202699612319)) (lf 141304358756543)) (node (node (lf 4093878299) (lf 16913170556) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 1112519965682810988) (lf 68723570810909) (lf 68723570810909)) (lf 1062977070778040484) (lf 3482023)) (node (node (lf 106113677910169) (lf 9372062967922403770396) (lf 106113677910169) (lf 106113677910169)) (node (lf 47284235067398) (lf 990876586591076364) (lf 47284235067398) (lf 47284235067398)) (lf 1957999) (lf 116561320050716)) (node (node (lf 1044928033423917192) (lf 8265006131814288850990) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122609976631447) (lf 6936696425724523053070) (lf 122609976631447) (lf 122609976631447)) (lf 9298276040562678857908) (lf 136353670520952))))) (node (node (node (node (node (lf 286727) (lf 1117010368419266646) (lf 286727) (lf 286727)) (node (lf 58277203640354) (lf 1117002670428586030) (lf 58277203640354) (lf 58277203640354)) (node (lf 1108007568553853078) (lf 7305649321597894688782) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089207)) (node (node (lf 95667109314694) (lf 117659019165736) (lf 95667109314694) (lf 95667109314694)) (node (lf 2023609) (lf 78073311641612) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 8117459195324550135844) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881521099733975230)) (node (node (lf 2214830093) (lf 136354475212896) (lf 2214830093) (lf 2214830093)) (node (lf 139101174472891) (lf 738665108095467528) (lf 139101174472891) (lf 139101174472891)) (lf 61029942616103) (lf 3449251)) (node (node (lf 123708011454621) (lf 9150449838557864919070) (lf 123708011454621) (lf 123708011454621)) (node (lf 963880284776317062) (lf 1153006175592333324) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040943847) (lf 116561320067102))) (node (node (node (lf 1597603) (lf 1144050654123114616) (lf 1597603) (lf 1597603)) (node (lf 4094009357) (lf 1117009268303659066) (lf 4094009357) (lf 4094009357)) (node (lf 14832853203) (lf 8707863079980758712334) (lf 14832853203) (lf 14832853203)) (lf 17114833147)) (node (node (lf 10671562903) (lf 126455380754476) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 127555362160652) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313297) (lf 8560280150977884684358) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002305)) (node (node (lf 990895282853224602) (lf 9150359763266782461976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697964) (lf 9445372551661757775880) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66527500754985) (lf 10604339230)) (node (node (lf 450388552724029474) (lf 900815594528817196) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 7114276942) (lf 1062939679260966924) (lf 7114276942) (lf 7114276942)) (lf 17248919761) (lf 116561320181804))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (node (lf 130854635823270) (lf 1135030264822464608) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103322218715) (lf 8560280126788628873242) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658288700)) (node (node (lf 87971199107208) (lf 13423247412) (lf 87971199107208) (lf 87971199107208)) (node (lf 105016045559963) (lf 846775146571595802) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345474209) (lf 8781695135152958406748) (lf 141302345474209) (lf 141302345474209)) (lf 3383707)) (node (node (lf 88521357582479) (lf 6862963500321660567580) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 8781587002582412951560) (lf 12819325087) (lf 12819325087)) (lf 136904835670185) (lf 1736843)) (node (node (lf 8412526040113556504708) (lf 9298023798844391161900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731087) (lf 1071965570347876364) (lf 7449731087) (lf 7449731087)) (lf 2023651) (lf 116561320247348))) (node (node (node (lf 900812293645844612) (lf 92369580261406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466515) (lf 9372081019704308629600) (lf 1466515) (lf 1466515)) (node (lf 69825364451359) (lf 9445624766435030515744) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513900345131196)) (node (node (lf 6862900449933387776138) (lf 139650862661696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 1044943977214443590) (lf 33539064438813) (lf 33539064438813)) (lf 7315726437) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 9298023790048298139676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695649) (lf 990869989521211404) (lf 141300197695649) (lf 141300197695649)) (lf 59930498072620) (lf 1008913529116033048)) (node (node (lf 57727112224777) (lf 9150593961442522431532) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 1153043558988234764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533) (lf 1135014321366990912)))) (node (node (node (node (lf 1204357) (lf 1117015862219309152) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1144030865262624814) (lf 1417261) (lf 1417261)) (node (lf 8120885273) (lf 8117459183229922230286) (lf 8120885273) (lf 8120885273)) (lf 8121131113)) (node (node (lf 221203) (lf 136350717116456) (lf 221203) (lf 221203)) (node (lf 1564839) (lf 98417028366348) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 9445732855025110859812) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841401)) (node (node (lf 51129505521677) (lf 136354877866086) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021021) (lf 990866690986311688) (lf 139100906021021) (lf 139100906021021)) (lf 128108608413863) (lf 3391869)) (node (node (lf 1008911880453079196) (lf 8412490009113151242280) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912455614601) (lf 936836688792256524) (lf 114912455614601) (lf 114912455614601)) (lf 16040911023) (lf 783718703467708456))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (node (lf 12617883812) (lf 1117002671636545600) (lf 12617883812) (lf 12617883812)) (node (lf 16846151899) (lf 6936696432321592819738) (lf 16846151899) (lf 16846151899)) (lf 17114816747)) (node (node (lf 14429642899) (lf 98967723868206) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 130853897093132) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 8781650087062056714310) (lf 6510223393) (lf 6510223393)) (lf 17249067201)) (node (node (lf 18144022454287) (lf 954868684319883288) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808193998979228) (lf 6936696422425988169736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15638257893) (lf 11543863340)) (node (node (lf 99517413499043) (lf 6862999537914772619308) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 936852081955274764) (lf 1794187) (lf 1794187)) (lf 140753462198480) (lf 1144021519279570988))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (node (lf 3154485289) (lf 1135032463845720164) (lf 3154485289) (lf 3154485289)) (node (lf 139103322218709) (lf 8707863086577828479002) (lf 139103322218709) (lf 139103322218709)) (lf 139105067180253)) (node (node (lf 101165808427144) (lf 105565599039546) (lf 101165808427144) (lf 101165808427144)) (node (lf 1126004373065261234) (lf 1112518860668239898) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214564941984) (lf 9445795937305731367006) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522857)) (node (node (lf 122608365609119) (lf 8264925057125391384604) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 9445723832432693313544) (lf 17114325151) (lf 17114325151)) (lf 893035) (lf 15033983072)) (node (node (lf 6912598055) (lf 1026930677746794540) (lf 6912598055) (lf 6912598055)) (node (lf 6443114574) (lf 1044949469739221004) (lf 6443114574) (lf 6443114574)) (lf 2056403) (lf 1144021519816441908))) (node (node (node (lf 1171595) (lf 117658348077086) (lf 1171595) (lf 1171595)) (node (lf 103916265447589) (lf 806234502379896840) (lf 103916265447589) (lf 103916265447589)) (node (lf 4649011904371877330974) (lf 9445669802431304302624) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 2089087)) (node (node (lf 8043618172539877081226) (lf 15436677222) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 999913478498795600) (lf 35738221977629) (lf 35738221977629)) (lf 7315693605) (lf 3522881)) (node (node (lf 53330676293661) (lf 8412724189696705167388) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119008) (lf 1071934784021839884) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16980484331) (lf 756690508633669660)) (node (node (lf 128104447402149) (lf 9150611975841031946284) (lf 128104447402149) (lf 128104447402149)) (node (lf 134155184283858) (lf 1071986461069115404) (lf 134155184283858) (lf 134155184283858)) (lf 16712114357) (lf 14228717763)))) (node (node (node (node (lf 1204359) (lf 1144037459983581280) (lf 1204359) (lf 1204359)) (node (lf 892973) (lf 9297996781644673400884) (lf 892973) (lf 892973)) (node (lf 8053768216) (lf 8117504219226196017166) (lf 8053768216) (lf 8053768216)) (lf 1153058410315284712)) (node (node (lf 945853788618670227) (lf 98967589650476) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023591) (lf 108863664209932) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 8560181066288524214332) (lf 8657838175) (lf 8657838175)) (lf 70927023808577)) (node (node (lf 6241624093) (lf 6346382606463792283672) (lf 6241624093) (lf 6241624093)) (node (lf 106115557073053) (lf 1071931485486940168) (lf 106115557073053) (lf 106115557073053)) (lf 9076870068535266394310) (lf 3359103)) (node (node (lf 303139) (lf 9297942731852075089960) (lf 303139) (lf 303139)) (node (lf 114362699792520) (lf 1062937480237678604) (lf 114362699792520) (lf 114362699792520)) (lf 16040960233) (lf 1008913530189774888))) (node (node (node (lf 4764803079) (lf 95667712540696) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9371954901322555981888) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 8117306067439661121562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 14228504622) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 891811142040076302) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 8191345275000580702288) (lf 123710025212113) (lf 123710025212113)) (lf 17249050849)) (node (node (lf 52228882915343) (lf 1026937273474383896) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 8781388844198808289288) (lf 4228341791) (lf 4228341791)) (lf 15638257833) (lf 12080734260)) (node (node (lf 99517145063557) (lf 7084387488397454164012) (lf 99517145063557) (lf 99517145063557)) (node (lf 6376005711) (lf 1062952873400696844) (lf 6376005711) (lf 6376005711)) (lf 1007715) (lf 109962840858670))) (node (node (node (lf 2684428294) (lf 102265050841116) (lf 2684428294) (lf 2684428294)) (node (lf 3087368232) (lf 1026938377012543574) (lf 3087368232) (lf 3087368232)) (node (lf 1008927827197329564) (lf 8781713113267584204826) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224653533)) (node (node (lf 405355854179819538) (lf 136351925076026) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 1548349) (lf 846775147242684452) (lf 1548349) (lf 1548349)) (lf 6913040483) (lf 3473717)) (node (node (lf 122608365592731) (lf 9297969746852769595420) (lf 122608365592731) (lf 122608365592731)) (node (lf 8657575997) (lf 9445777875628221857800) (lf 8657575997) (lf 8657575997)) (lf 16040960235) (lf 16644137080)) (node (node (lf 15503532199) (lf 1008922876307046444) (lf 15503532199) (lf 15503532199)) (node (lf 15034097864) (lf 999920069864292364) (lf 15034097864) (lf 15034097864)) (lf 1728691) (lf 1144016569262653498))) (node (node (node (lf 2953019405) (lf 139648580960286) (lf 2953019405) (lf 2953019405)) (node (lf 9002857885867424759972) (lf 1112516660436992008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162911) (lf 9445723845626832846880) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711701987074490430)) (node (node (lf 33537319477275) (lf 14363033686) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 1153057309192093790) (lf 68723839311901) (lf 68723839311901)) (lf 134706081079461) (lf 3391845)) (node (node (lf 88521357631641) (lf 8486529180390187106332) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 846761396367736844) (lf 1859779) (lf 1859779)) (lf 16980484269) (lf 109961632899100)) (node (node (lf 128104447385737) (lf 9372080991117006307372) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376054855) (lf 7674539167076483022862) (lf 6376054855) (lf 6376054855)) (lf 16443547861) (lf 117661972848726)))) (node (node (node (node (lf 1335435) (lf 1117019164512288870) (lf 1335435) (lf 1335435)) (node (lf 4094009357) (lf 9298167918430513791028) (lf 4094009357) (lf 4094009357)) (node (lf 8255152219) (lf 8560280120191559106574) (lf 8255152219) (lf 8255152219)) (lf 1153058410315186360)) (node (node (lf 3489890322) (lf 14228488236) (lf 3489890322) (lf 3489890322)) (node (lf 4362543157) (lf 120958292295692) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 8191291226307494019142) (lf 70925010329633) (lf 70925010329633)) (lf 70926889394241)) (node (node (lf 121508719730843) (lf 6346391613663047041048) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971885) (lf 7674485120582419595272) (lf 139100905971885) (lf 139100905971885)) (lf 9076870067985174806694) (lf 3539327)) (node (node (lf 1351717) (lf 1026930677478359080) (lf 1351717) (lf 1351717)) (node (lf 127557309112456) (lf 936838887815544844) (lf 127557309112456) (lf 127557309112456)) (lf 16040927441) (lf 837764098019508268))) (node (node (node (lf 4765048839) (lf 14228324376) (lf 4765048839) (lf 4765048839)) (node (lf 7449468943) (lf 1035945575461994582) (lf 7449468943) (lf 7449468943)) (node (lf 52782799994908) (lf 8560181047596826542106) (lf 52782799994908) (lf 52782799994908)) (lf 70926889492541)) (node (node (lf 204809) (lf 138550143057966) (lf 204809) (lf 204809)) (node (lf 9150449853405299277976) (lf 1062947927880466446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025113761) (lf 8781713142954398154832) (lf 123710025113761) (lf 123710025113761)) (lf 17249018049)) (node (node (lf 88521357615255) (lf 8412471988117571960860) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575599) (lf 8707754990291166740488) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 12886040640)) (node (node (lf 6641602578041397330052) (lf 9297996777246626889772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731143) (lf 990900775847247884) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 1116999921649516590))) (node (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (node (lf 417827) (lf 9150593984532266614870) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 8560136014899087638560) (lf 1826911) (lf 1826911)) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 123158187999296) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311931) (lf 936857586157355078) (lf 68723839311931) (lf 68723839311931)) (lf 15772475619) (lf 3424567)) (node (node (lf 8191075032088930599054) (lf 900825489059872796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421857) (lf 720654007852449804) (lf 106115691421857) (lf 106115691421857)) (lf 1126030764565946594) (lf 17046790270)) (node (node (lf 15503515783) (lf 8412679162496524402732) (lf 15503515783) (lf 15503515783)) (node (lf 14295916691) (lf 1153042459476590604) (lf 14295916691) (lf 14295916691)) (lf 8121131109) (lf 1008913531800387648))) (node (node (node (lf 42884040613894) (lf 102265856147496) (lf 42884040613894) (lf 42884040613894)) (node (lf 1515699) (lf 1153019920025387016) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 9445777888822361391136) (lf 140202699579551) (lf 140202699579551)) (lf 140204578824415)) (node (node (lf 6241361947) (lf 17047388286) (lf 6241361947) (lf 6241361947)) (node (lf 68723570745373) (lf 1153052358504087662) (lf 68723570745373) (lf 68723570745373)) (lf 1099005867797004452) (lf 3391859)) (node (node (lf 123705863954585) (lf 954855490582806558) (lf 123705863954585) (lf 123705863954585)) (node (lf 56080328089606) (lf 999883785980035084) (lf 56080328089606) (lf 56080328089606)) (lf 69826438324327) (lf 1008892087766876188)) (node (node (lf 1044936279962468488) (lf 116561655742510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122609976533143) (lf 7674566188674247294990) (lf 122609976533143) (lf 122609976533143)) (lf 991351) (lf 138552693776508))))) (node (node (node (node (node (lf 286739) (lf 1144031966183538774) (lf 286739) (lf 286739)) (node (lf 58278008963116) (lf 1135017068938100782) (lf 58278008963116) (lf 58278008963116)) (node (lf 9076798001593970114710) (lf 8117306060842591354894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655)) (node (node (lf 95668115988618) (lf 123156577386536) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564851) (lf 135799215603724) (lf 1564851) (lf 1564851)) (node (lf 1144036915530088606) (lf 8191246171619522560036) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445881518900173848766)) (node (node (lf 4093911069) (lf 138553498501216) (lf 4093911069) (lf 4093911069)) (node (lf 103916399665309) (lf 846751500762972168) (lf 103916399665309) (lf 103916399665309)) (lf 108203214782563847118798886) (lf 3473785)) (node (node (lf 123708011454617) (lf 1117009266424610846) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035937878814244998) (lf 738678302235164684) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114718443) (lf 1144001176099864606))) (node (node (node (lf 7158066364012550996100) (lf 1144050657881211000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365933) (lf 9298167921729048674362) (lf 7315365933) (lf 7315365933)) (node (lf 16846135515) (lf 9445732842930482954254) (lf 16846135515) (lf 16846135515)) (lf 16980599019)) (node (node (lf 10268893319) (lf 136350985551916) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 135805256138764) (lf 8120639513) (lf 8120639513)) (node (lf 53332555735073) (lf 8707854103567829532742) (lf 53332555735073) (lf 53332555735073)) (lf 17249067257)) (node (node (lf 120958896808090) (lf 9297933715856727310360) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298023808194401697948) (lf 6936669400828223897608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66527500738601) (lf 13087522846)) (node (node (lf 95119098552483) (lf 8264925065921484406828) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794243) (lf 1071946878649925644) (lf 1794243) (lf 1794243)) (lf 17248886993) (lf 1008900883859898412))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (node (lf 130853629116558) (lf 1144037464077221984) (lf 130853629116558) (lf 130853629116558)) (node (lf 123709890977949) (lf 8781641055673546145818) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672121417788)) (node (node (lf 101165808427158) (lf 14228553780) (lf 101165808427158) (lf 101165808427158)) (node (lf 138001528627387) (lf 936847139119169562) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345375905) (lf 8781713149551467921500) (lf 141302345375905) (lf 141302345375905)) (lf 3490079)) (node (node (lf 122606352326807) (lf 7084324429206577840156) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 9445669789237164769288) (lf 17114325179) (lf 17114325179)) (lf 9150634525732254580904) (lf 1736899)) (node (node (lf 8412526040113757855876) (lf 9371810775139363586092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712209) (lf 1153030364848504844) (lf 1712209) (lf 1712209)) (lf 2023635) (lf 1008905281906409524))) (node (node (node (lf 7379454317793297612932) (lf 95668115193886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 98415417589768) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 8117504229121800667168) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345000124)) (node (node (lf 8043492070650799079562) (lf 1736904) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 1112516664597741638) (lf 68723570860077) (lf 68723570860077)) (lf 59930430971941) (lf 3522875)) (node (node (lf 1318945) (lf 9371810766343270563868) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 999877188910170124) (lf 869299194305118368) (lf 869299194305118368)) (lf 68177036656684) (lf 1026927927625547800)) (node (node (lf 7046766601) (lf 9298167914032467279916) (lf 7046766601) (lf 7046766601)) (node (lf 134155184283858) (lf 1062977062656868364) (lf 134155184283858) (lf 134155184283858)) (lf 16980582645) (lf 1144019867797536832)))) (node (node (node (node (lf 1335429) (lf 1117015865977405536) (lf 1335429) (lf 1335429)) (node (lf 368677) (lf 9150593962542034059310) (lf 368677) (lf 368677)) (node (lf 8120967193) (lf 8191246159524894654478) (lf 8120967193) (lf 8120967193)) (lf 8658034793)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 135800423710732) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 9445777891021384646692) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841377)) (node (node (lf 51131384602653) (lf 138555109113976) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557138605) (lf 999873890375270408) (lf 106115557138605) (lf 106115557138605)) (lf 131407143526599) (lf 3416479)) (node (node (lf 1008911880453079192) (lf 8264925063722461151272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147913) (lf 990879885126008844) (lf 128106595147913) (lf 128106595147913)) (lf 17114718383) (lf 864783496760524840))) (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (node (lf 15839109284) (lf 1135023667215827008) (lf 15839109284) (lf 15839109284)) (node (lf 14967070875) (lf 7674566195271317061658) (lf 14967070875) (lf 14967070875)) (lf 17114816731)) (node (node (lf 10671546503) (lf 102266258800686) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 140749501890572) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 9445732873716808532038) (lf 8657838113) (lf 8657838113)) (lf 141304358772929)) (node (node (lf 52229017165851) (lf 1117002668952191000) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 9445453616455050592264) (lf 4362592315) (lf 4362592315)) (lf 128108608659625) (lf 13087637548)) (node (node (lf 125906229436579) (lf 7084360466799689891884) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925259) (lf 990895278289027084) (lf 1925259) (lf 1925259)) (lf 140753462165712) (lf 810743599766863918))) (node (node (node (lf 13356032135) (lf 94568469331996) (lf 13356032135) (lf 13356032135)) (node (lf 4362461229) (lf 1144039663100477540) (lf 4362461229) (lf 4362461229)) (node (lf 139103322218653) (lf 8781650062872800903194) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 13423296570) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 1112497970349654048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 9445804944504986124382) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375413)) (node (node (lf 87421577519247) (lf 6862999529118679597084) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 8707863076682223829000) (lf 1581121) (lf 1581121)) (lf 7449960547) (lf 15301959780)) (node (node (lf 11342766243) (lf 1035937877001551916) (lf 11342766243) (lf 11342766243)) (node (lf 6443114574) (lf 1062963868517138444) (lf 6443114574) (lf 6443114574)) (lf 2056371) (lf 109964250529850))) (node (node (node (lf 1269899) (lf 123155906297886) (lf 1269899) (lf 1269899)) (node (lf 134702591025317) (lf 936847137911209992) (lf 134702591025317) (lf 134702591025317)) (node (lf 4649011904371608895518) (lf 8191345248612301635616) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 70927023726687)) (node (node (lf 1286173) (lf 16644636792) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1044949474772582480) (lf 68723839311925) (lf 68723839311925)) (lf 107598678076773038304280612) (lf 3547567)) (node (node (lf 288248520107065368) (lf 9150593952646429409308) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 1153027620096901280) (lf 1152999578522468364) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 15906726061) (lf 774704907143184412)) (node (node (lf 128104447402121) (lf 9371972904725949218860) (lf 128104447402121) (lf 128104447402121)) (node (lf 16376365269) (lf 1153051255569743884) (lf 16376365269) (lf 16376365269)) (lf 16980549861) (lf 123158725681248)))) (node (node (node (node (lf 1335431) (lf 1144037463741677664) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 954868686198931508) (lf 4094009381) (lf 4094009381)) (node (lf 8053850136) (lf 8191291195521168441358) (lf 8053850136) (lf 8053850136)) (lf 9445854497302812360888)) (node (node (lf 3557007385) (lf 102266124582956) (lf 3557007385) (lf 3557007385)) (node (lf 2023575) (lf 135802974158860) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 8707755018878469062716) (lf 6510338081) (lf 6510338081)) (lf 70927023611969)) (node (node (lf 51131384569869) (lf 7084252369413516525592) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 1152996279987568648) (lf 139101174472877) (lf 139101174472877)) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 11208532131) (lf 9371729708147047514152) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747592) (lf 1071944679626637324) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17248936173) (lf 1116999921246863400))) (node (node (node (lf 1543626759) (lf 98966247473176) (lf 1543626759) (lf 1543626759)) (node (lf 385039) (lf 117661972889686) (lf 385039) (lf 385039)) (node (lf 1810525) (lf 8117414153830718210074) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 123156980039726) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 1112497969141694478) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 8707854109065387671632) (lf 141302345490653) (lf 141302345490653)) (lf 17249050817)) (node (node (lf 52228882882575) (lf 1117009266021957656) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 9445471630853560107016) (lf 8523341883) (lf 8523341883)) (lf 136904835915977) (lf 13087703092)) (node (node (lf 125906229469349) (lf 7896044227642150830124) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 1071960072789655564) (lf 7449747535) (lf 7449747535)) (lf 111830139851395718072385586) (lf 116559910625326))) (node (node (node (lf 2684551177) (lf 105563585773596) (lf 2684551177) (lf 2684551177)) (node (lf 4295344172) (lf 1117010369560117334) (lf 4295344172) (lf 4295344172)) (node (lf 1135030266232520860) (lf 7674584212968361459744) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653501)) (node (node (lf 87421711769747) (lf 138550948364346) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 1071955128611618852) (lf 35738222026805) (lf 35738222026805)) (lf 7181492323) (lf 3522869)) (node (node (lf 122606218043535) (lf 7084387479601361141788) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543137) (lf 8781713103371979554824) (lf 4362543137) (lf 4362543137)) (lf 15906726115) (lf 16644595832)) (node (node (lf 11745419427) (lf 1026937274816561196) (lf 11745419427) (lf 11745419427)) (node (lf 49483795292178) (lf 1044956066809085964) (lf 49483795292178) (lf 49483795292178)) (lf 9224480056518695862450) (lf 1144021520219095098))) (node (node (node (lf 2953019405) (lf 94569274638376) (lf 2953019405) (lf 2953019405)) (node (lf 1098981675520925874) (lf 1062947927477813256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202699612375) (lf 9445732852826087604256) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985951)) (node (node (lf 51129505521691) (lf 15034122336) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 1071984266676387944) (lf 33538661785629) (lf 33538661785629)) (lf 1099008067021611234) (lf 3457381)) (node (node (lf 106113677910173) (lf 9150611967044938924060) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 891797393312530444) (lf 1630279) (lf 1630279)) (lf 139104127590573) (lf 109964250284060)) (node (node (lf 128105521160329) (lf 9150422825756193669166) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839052823) (lf 8707556835206096961550) (lf 5839052823) (lf 5839052823)) (lf 16443547829) (lf 123159530987616)))) (node (node (node (node (lf 1597579) (lf 1135033563021803622) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 954868686601584698) (lf 7315234829) (lf 7315234829)) (node (lf 6241869851) (lf 8707854072781503954958) (lf 6241869851) (lf 6241869851)) (lf 8523849851)) (node (node (lf 3489890328) (lf 117659287601196) (lf 3489890328) (lf 3489890328)) (node (lf 8120639541) (lf 135804450734092) (lf 8120639541) (lf 8120639541)) (node (lf 6510321745) (lf 8560226107782356140102) (lf 6510321745) (lf 6510321745)) (lf 70926620958785)) (node (node (lf 121508719763613) (lf 954857689203441688) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971869) (lf 8190993954647226564616) (lf 139100905971869) (lf 139100905971869)) (lf 1908841) (lf 13087473688)) (node (node (lf 55528357437477) (lf 1035937876733116456) (lf 55528357437477) (lf 55528357437477)) (node (lf 745551) (lf 990882084149297164) (lf 745551) (lf 745551)) (lf 17248936145) (lf 864785695783780396))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 1117010368754810966) (lf 131403384938639) (lf 131403384938639)) (node (lf 558499136593936412) (lf 9445624763136495632410) (lf 558499136593936412) (lf 558499136593936412)) (lf 70926889361469)) (node (node (lf 2214797321) (lf 139649654702126) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 1071955127135223822) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 8781650099156684619868) (lf 141302345490593) (lf 141302345490593)) (lf 17248821441)) (node (node (lf 88521357615247) (lf 8486258964412544385052) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 9445624753240890982408) (lf 12953575583) (lf 12953575583)) (lf 16712016073) (lf 13087801408)) (node (node (lf 8412526040113757855906) (lf 900825490133614636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302181903) (lf 999907975236206604) (lf 5302181903) (lf 5302181903)) (lf 2007251) (lf 1135002772938129454))) (node (node (node (lf 110512261243017) (lf 136349911810076) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482931) (lf 9371954913417183887446) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 8781496943784004911136) (lf 69825498701911) (lf 69825498701911)) (lf 139104664395965)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064504365) (lf 1112503470458011718) (lf 33539064504365) (lf 33539064504365)) (lf 15504007331) (lf 3522871)) (node (node (lf 8191210140627843104918) (lf 954868684588318748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 738668406630367244) (lf 141300197744801) (lf 141300197744801)) (lf 1941613) (lf 17047249022)) (node (node (lf 1384489) (lf 9371909854331165917228) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 1044957166320730124) (lf 14698602707) (lf 14698602707)) (lf 8121131061) (lf 1035935129564659776))) (node (node (node (lf 42884040736783) (lf 105564391079976) (lf 42884040736783) (lf 42884040736783)) (node (lf 1564857) (lf 1153057303420731400) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479638) (lf 9445795903220870905888) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140203773386943)) (node (node (lf 33537051025421) (lf 123159664394326) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 639585914816921608) (lf 106115557187765) (lf 106115557187765)) (lf 1099008067021611172) (lf 3539315)) (node (node (lf 123708011454623) (lf 7895981169550786134046) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023060679) (lf 1044919782924828684) (lf 127008023060679) (lf 127008023060679)) (lf 499957839600140334) (lf 1134992877333479452)) (node (node (lf 1044936279962452104) (lf 1008916279371497518) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1108007568553951430) (lf 8707583856803861233678) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040503) (lf 1008923977362178134))))) (node (node (node (node (node (lf 1106053) (lf 1026943873429831776) (lf 1106053) (lf 1106053)) (node (lf 58278008946722) (lf 1008922876441264174) (lf 58278008946722) (lf 58278008946722)) (node (lf 8120967255) (lf 7305757407988951777294) (lf 8120967255) (lf 8120967255)) (lf 2023639)) (node (node (lf 783713206178758790) (lf 125355600674856) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466535) (lf 98416625664012) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 8117504231320823922724) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 6241394717) (lf 139653010145376) (lf 6241394717) (lf 6241394717)) (node (lf 139100906021045) (lf 891787497707765768) (lf 139100906021045) (lf 139100906021045)) (lf 128108608643271) (lf 3539321)) (node (node (lf 864779649745649816) (lf 6420241649148895789096) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1035945575395639430) (lf 846764694902669324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943791) (lf 1144021518340046878))) (node (node (node (lf 11074084997) (lf 1144052853146370172) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 1008916280579457088) (lf 7315234829) (lf 7315234829)) (node (lf 14832853147) (lf 8781713106670514438158) (lf 14832853147) (lf 14832853147)) (lf 16980599003)) (node (node (lf 14429659287) (lf 138550008840236) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 129754385448972) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 9445723866517553774662) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537)) (node (node (lf 120958896832669) (lf 9371720692151699734552) (lf 120958896832669) (lf 120958896832669)) (node (lf 9298023808194401632412) (lf 7674539163777948139528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 57731206381608) (lf 11275427880)) (node (node (lf 99517145063587) (lf 8412499018511429255212) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925315) (lf 1153011673150554124) (lf 1925315) (lf 1925315)) (lf 140753462198504) (lf 1135001673426501676))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (node (lf 130854635823246) (lf 1035953272043389028) (lf 130854635823246) (lf 130854635823246)) (node (lf 121510733455517) (lf 9445723842328297963546) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792886373586534460)) (node (node (lf 101165338640520) (lf 123157382692916) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001394393243) (lf 1112510064575086618) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564942032) (lf 9445777922907221852254) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375401)) (node (node (lf 105014166282383) (lf 8264916049926136627228) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 8191345235418162102280) (lf 12819226783) (lf 12819226783)) (lf 1925227) (lf 14362894422)) (node (node (lf 3154452519) (lf 116561655726124) (lf 3154452519) (lf 3154452519)) (node (lf 6443114574) (lf 990906273405468684) (lf 6443114574) (lf 6443114574)) (lf 2023603) (lf 1008913530995081268))) (node (node (node (lf 900812294652502150) (lf 105563719991326) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094074917) (lf 135798812934152) (lf 4094074917) (lf 4094074917)) (node (lf 4649011904371877396558) (lf 8191291205416773091360) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 9445872513899808129212)) (node (node (lf 8043618172539944263818) (lf 15034024032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860061) (lf 1153057307581481030) (lf 68723570860061) (lf 68723570860061)) (lf 7047258149) (lf 3375425)) (node (node (lf 53328528793629) (lf 1135017067730141212) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620231151800) (lf 1044913185854963724) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68177036607532) (lf 1035935126880305176)) (node (node (lf 89464347826474012186542088) (lf 9371954890327439704108) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14765695186) (lf 1071984262045827084) (lf 14765695186) (lf 14765695186)) (lf 16712114405) (lf 1144021520621748288)))) (node (node (node (node (lf 1597573) (lf 1135030260728823904) (lf 1597573) (lf 1597573)) (node (lf 499757) (lf 7084387492795500675124) (lf 499757) (lf 499757)) (node (lf 8053850198) (lf 8560181040999756775438) (lf 8053850198) (lf 8053850198)) (lf 8121032761)) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (node (lf 2023615) (lf 98417296834572) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 9445795905419894161444) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841345)) (node (node (lf 4093878285) (lf 139654620758136) (lf 4093878285) (lf 4093878285)) (node (lf 106115557138589) (lf 1044909887320064008) (lf 106115557138589) (lf 106115557138589)) (lf 131407143526567) (lf 3441021)) (node (node (lf 1008911880453062808) (lf 8412499016312405999656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 128107132035209) (lf 999887084514967564) (lf 128107132035209) (lf 128107132035209)) (lf 131407411994799) (lf 878307491728326696))) (node (node (node (lf 1543577607) (lf 92369177608216) (lf 1543577607) (lf 1543577607)) (node (lf 15839232173) (lf 9150593972437638709312) (lf 15839232173) (lf 15839232173)) (node (lf 14698569883) (lf 8117288053041151606810) (lf 14698569883) (lf 14698569883)) (lf 17114816699)) (node (node (lf 14429708439) (lf 105564793733166) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 140754065293324) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 9445777909713082318918) (lf 70925010214945) (lf 70925010214945)) (lf 17249050873)) (node (node (lf 34636831121423) (lf 963886878691082264) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592287) (lf 7674584199774221926408) (lf 4362592287) (lf 4362592287)) (lf 16712016103) (lf 11678081070)) (node (node (lf 99517413531813) (lf 8264952087519248678956) (lf 99517413531813) (lf 99517413531813)) (node (lf 128657491771530) (lf 999902477677985804) (lf 128657491771530) (lf 128657491771530)) (lf 140753327947984) (lf 864786795295408174))) (node (node (node (lf 1122313) (lf 95667980976156) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 1117019164847833190) (lf 4362461225) (lf 4362461225)) (node (lf 139103053717661) (lf 9445732849527552720922) (lf 139103053717661) (lf 139103053717661)) (lf 139105067049149)) (node (node (lf 50031738740763) (lf 14228602938) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 936847139521822752) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564843680) (lf 9445795942803289505896) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391797)) (node (node (lf 105014032031887) (lf 7084360458003596869660) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592289) (lf 8781650052977196253192) (lf 4362592289) (lf 4362592289)) (lf 8255299691) (lf 15302418532)) (node (node (lf 11745435815) (lf 1117002670294368300) (lf 11745435815) (lf 11745435815)) (node (lf 786513) (lf 1071971067906097164) (lf 786513) (lf 786513)) (lf 1859795) (lf 1135009370007896122))) (node (node (node (lf 229389) (lf 136350046027806) (lf 229389) (lf 229389)) (node (lf 134702859460773) (lf 1112503466297262088) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862875) (lf 8560280130087163756576) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634747966)) (node (node (lf 2214830107) (lf 16913072252) (lf 2214830107) (lf 2214830107)) (node (lf 35738221912093) (lf 1153035865829670992) (lf 35738221912093) (lf 35738221912093)) (lf 130307497681061) (lf 3440993)) (node (node (lf 432363708182921240) (lf 9298167905236374257692) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 1630403) (lf 720660604922314764) (lf 1630403) (lf 1630403)) (lf 16980484325) (lf 837755301926486044)) (node (node (lf 101716168319113) (lf 9298276000423524368428) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761367) (lf 1153052355081388044) (lf 1761367) (lf 1761367)) (lf 16980549845) (lf 136352865214584)))) (node (node (node (node (lf 1597575) (lf 1117018065000661092) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 8265006135112823734324) (lf 3020201997) (lf 3020201997)) (node (lf 1794139) (lf 8707800029585975410702) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 1879244818) (lf 105564659515436) (lf 1879244818) (lf 1879244818)) (node (lf 9076653869361316282518) (lf 114361222430732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 8781641074365243818044) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590881)) (node (node (lf 103914654638235) (lf 954848893110288408) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 5682236760618164142088) (lf 139101174472861) (lf 139101174472861)) (lf 9076843046387410583718) (lf 3408255)) (node (node (lf 15235063971) (lf 954865386858692648) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325832) (lf 1153009474127265804) (lf 127556839325832) (lf 127556839325832)) (lf 16040960209) (lf 1135014319756378152))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (node (lf 909359) (lf 123159531028576) (lf 909359) (lf 909359)) (node (lf 68725987057693) (lf 7674737332057157451802) (lf 68725987057693) (lf 68725987057693)) (lf 2072701)) (node (node (lf 2214797321) (lf 126455514972206) (lf 2214797321) (lf 2214797321)) (node (lf 16711622825) (lf 936847138313863182) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 9445723872015111913552) (lf 123710025212065) (lf 123710025212065)) (lf 141304224555201)) (node (node (lf 52231030431759) (lf 9150593950447406153752) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341855) (lf 8117414143935113560072) (lf 8523341855) (lf 8523341855)) (lf 16712016101) (lf 12483387450)) (node (node (lf 99517413499013) (lf 8264979109117012951084) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465167) (lf 1153024867290284044) (lf 5436465167) (lf 5436465167)) (lf 2023669) (lf 1008901983371526190))) (node (node (node (lf 110511187370119) (lf 14228357148) (lf 110511187370119) (lf 110511187370119)) (node (lf 434227) (lf 1117015867118256224) (lf 434227) (lf 434227)) (node (lf 1135028616763703452) (lf 8117414157129253093408) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224522429)) (node (node (lf 120407194837147) (lf 13423345728) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026797) (lf 1153019921904435236) (lf 35738222026797) (lf 35738222026797)) (lf 15504023779) (lf 3359031)) (node (node (lf 122608365592719) (lf 900822190524940316) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575969) (lf 9445804897225986129928) (lf 8657575969) (lf 8657575969)) (lf 16846266603) (lf 16912572540)) (node (node (lf 15503515811) (lf 1117009267364134956) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 1062970465587003404) (lf 14430150867) (lf 14430150867)) (lf 2007157) (lf 109964250579008))) (node (node (node (lf 1171471) (lf 95668786282536) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 1071955126732570632) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245099679) (lf 8707908125872637149216) (lf 122610245099679) (lf 122610245099679)) (lf 141304358887647)) (node (node (lf 1946378253) (lf 16644735096) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810925) (lf 1071986465699643500) (lf 68723570810925) (lf 68723570810925)) (lf 9003074085041039229092) (lf 3408231)) (node (node (lf 123705863954589) (lf 9150620974244193681436) (lf 123705863954589) (lf 123705863954589)) (node (lf 56080865017927) (lf 936833390257324044) (lf 56080865017927) (lf 56080865017927)) (lf 1135037413930598572) (lf 116558702665756)) (node (node (lf 1044936279962468516) (lf 900825490267832366) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976631495) (lf 8781343811501069385742) (lf 122609976631495) (lf 122609976631495)) (lf 16443416757) (lf 125358554243172)))) (node (node (node (node (lf 1335443) (lf 1135043454868357240) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 8265006138411358617658) (lf 3020201997) (lf 3020201997)) (node (lf 6376087579) (lf 8781641049076476379150) (lf 6376087579) (lf 6376087579)) (lf 8389615675)) (node (node (lf 2080579607) (lf 123156845821996) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 122057803939852) (lf 4362543145) (lf 4362543145)) (node (lf 8657838173) (lf 9445669823322025230406) (lf 8657838173) (lf 8657838173)) (lf 581033629217194048)) (node (node (lf 103364831715482) (lf 8264916047727113371672) (lf 103364831715482) (lf 103364831715482)) (node (lf 139100905906333) (lf 8707502788712033533960) (lf 139100905906333) (lf 139100905906333)) (lf 66527500755045) (lf 10470121500)) (node (node (lf 55528894308389) (lf 1117002670025932840) (lf 55528894308389) (lf 55528894308389)) (node (lf 876623) (lf 999889283538255884) (lf 876623) (lf 876623)) (lf 17248919785) (lf 109962706640940))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 1144031966519083094) (lf 131404458745999) (lf 131404458745999)) (node (lf 68176164134940) (lf 8781587012478017601562) (lf 68176164134940) (lf 68176164134940)) (lf 68726792364093)) (node (node (lf 88520954929289) (lf 102266661453876) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124059) (lf 1153019920428040206) (lf 4094124059) (lf 4094124059)) (node (lf 141302345474257) (lf 9445732885811436437596) (lf 141302345474257) (lf 141302345474257)) (lf 9482770506747171569856)) (node (node (lf 105014166282395) (lf 9150341751067296202780) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 8191291192222633558024) (lf 17114341567) (lf 17114341567)) (lf 16712016041) (lf 1638539)) (node (node (lf 8412490009117514285188) (lf 8265006130714777223212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449862223) (lf 1044943972181000204) (lf 7449862223) (lf 7449862223)) (lf 2007219) (lf 1135014320159031342))) (node (node (node (lf 756688309476966532) (lf 138548935098396) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1532083) (lf 9298276029010826690656) (lf 1532083) (lf 1532083)) (node (lf 53332690001951) (lf 7674737335355692335136) (lf 53332690001951) (lf 53332690001951)) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 136352327729216) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504349) (lf 1112510067527876678) (lf 33539064504349) (lf 33539064504349)) (lf 8634112179769926238370) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 8265006121918684200988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171361) (lf 891790796242665484) (lf 106115557171361) (lf 106115557171361)) (lf 68726792429613) (lf 116561320017944)) (node (node (lf 2751766537) (lf 8412724198492798189612) (lf 2751766537) (lf 2751766537)) (node (lf 14430134419) (lf 1062971565098647564) (lf 14430134419) (lf 14430134419)) (lf 8389566565) (lf 1116998270033264704))) (node (node (node (lf 351306061715726342) (lf 13423149096) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 1515687) (lf 78068748238860) (lf 1515687) (lf 1515687)) (node (lf 1008928926708973726) (lf 9445804910420125663264) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881521099734106334)) (node (node (lf 51129237069837) (lf 136353804124246) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 693629111150673928) (lf 106115557187757) (lf 106115557187757)) (lf 1892455) (lf 3408249)) (node (node (lf 106113677893785) (lf 8264916051025648255006) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023044231) (lf 1062934181702746124) (lf 127008023044231) (lf 127008023044231)) (lf 567514583058202670) (lf 783713205909569566)) (node (node (lf 3959808045) (lf 1026930677881012270) (lf 3959808045) (lf 3959808045)) (node (lf 1108007568553951382) (lf 8781370833098833657870) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974951) (lf 1026938375871692886))))))
set_option maxRecDepth 524288 in
private def p23907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34e00280d283eb07d414b4c2d985a04246f14c2d971603f461646dd84f21bb436e4def97a237bc0394e15804e07cc0e24e0780d610b40a88e069c27384c5c38b7301ea2eb2709ce1301e2042c61a4e1398ae03fc6154e1186ae235a707c3570c722382706c371075d382e0198dfe99af097c66b4e098842114a703c0e500260202702c62d0d05380e13e82429c03088c03842cd84be0d0c1664dff817a0142080c101021203cc0868b78820337fc08a810116dd37fe5c680fd185d1bc61cf86f09bfb18fc4704dfb8b92156428b85909bf3238c46d869111bd10f6253843c9bef097c16644018c0e0dc42004df5844601ca6f9c10f02262f1a6f8c18b03120ac41b34def821e2f426f2c0071bc937b60388bd099cf07946734deb8c7e363a103c20701a537a615f8b269bcf00540df4de5802a06ea378c63f0ac91b1637886c4840f00141034de381e62dda6f0c2231b21377e11280709bbb042c0394ddb894210ea6ecc0a31aed375e00b83ae9bab043c0394dd3856237461b2828d018d373e08a80729b9b02f402a4dcb822a01ba6e4c28d06c9371e0f280549b8b02e404b4dc388fa181c05784009b83073c1214dbf83ca02ec02a42cb84be0b2a6b6c4211ad9356e3038d5a810b01ac0424dbd857e034a6ddc22f128932ae1da83b3195536e610985649b6f127c21c4db589820f4a6c4c4bd1b1136ce33e84809b6318a41654daf86e617526d6c48d087936861cf8da09b571ad41b44da9807a33f26d3c4291b4b181c2004da389560f3a6d0c2bf0409367e21084809b3b108433b84b50901325610782131929366e25183ce9b3312bc1e74d978bde198a6c9c06b1b25365625483ce9b2700f40404d91821201ca6c7c2250ac93636303860308f9362e14385d10a29362633b84809b0f09042c84d85844e01c21aec35d06c60a5a6c1c26304c200926c0c14908fd35fe1e38d7d873a10ea6bdcd7b1afa124424e8cbe9afb35ec65b8489197135ee24984a9093e32ca6bcc10300dd35de0318061056a03126bac143028e0a5a6b9c4a5079d34861d4847e904f18b430186a908de19fa2c2c585075d207e05583fe8daf180c1a286d68d07180c34147e5856e07ea3f0c25d055609d2164c25f05911f7e40f87df0fc21a2c3f247df8d261a64413415f8fbe057c690880a9ae30a0413e81629adf351c3a94d6d896e1152164c3430591185e300861687970edc1e54d098c0234226b5c7530d2e1d2230dc601056614f430d479b8c02186a3b7c79b0ede0b943b6479b85ce0bec3cd4d4585623512671c60119c535a6036806b067a02bc0ac4d67867e1aac1b54d63814603126a2c36b051a03123c2c06b06763512160c259019a0b023c0c25905811b5619683310f021b543c2471584fa0312389c7150e250ae630085e90c2e0ae46b147df82be1f7a6b2c601056e18526b1c009002217a43098617071e0adc0324d61851a0daa6afc18306d1357604580d09a13150c6844d5b87ae100269cc06b1a711bae37586ed0e211b4638186d08dbf1c5436f4d5980da01ac5c78b6f02662d6a6a9c5331aa5355e126872e9aab1cec3a986930eb5354e0e985169a9b0cec6a647c18c020adc3e04d518c0214ec30a4d4f8c021f02330c5ed0ade19826a6c1cf048134f61578d3b867e0d9a683cd071a7634f26a5c11316f1350e34c87bc8dab0d146a146c18d821b526a4c25d06220a9c2f882749a8f1d5c34c873a8d931be43644d4586d609fc1204d4380da350612f862f05a134fe117801b001215c40e0822a9a7b1f9434e88128e031c0c3804d3b8d221a4c3ec4d398b1a0912696c06d04be34b269bc25d054e09d269ac6cf0dfd057e0af880f0d321f620afc6970d3a1f820adc15b051a057a699c0fb16dd30c615f8c309a6317c43324d2f8d821baa696c339059134ae30085eb055a1852694c4d70a2d1b3e38686ce8daf18bc34146c38d861b5c13c47d383b2162c28c47c18bca18523d4c7c10f5207fc3e94d278b9a0a5a692c5f504ed348e12f86030c5e1752139c25d04e509de12e82769047006c00481c1037e0c6c117481f903e208c34787de9a431a6c40f42478c461a02122c2450516091a68fc3d707d1347621380e48cd304fc09d80e904be0b2c2e0829684e3097413846678cd216e43334d1b84be18a41674d018c02179c67f44fd84be0b2227cc6011a010db630281d709ba1452065c4f90b7613f2061c0cb0502030a1b4c36d04fa0da268cc9db080e277a68bc5f309e934564df869313cd344e15a81fa9a230abc0fd8d0f85160d9a686c2b30c350e161b783849a171804684c2b70c35341e411880b0d2a1f7a682c2af056a06321f6c6070b0a0ebc1ee84750c5a0ffc146868287cf0f9c2de83ec83fb16e42e583e483f307e413f81fc99ff0adc30c493599fe24d2681c2b90c35340615c861899ff24c4497c407125d33f6035808299f7179c3094cf9815e11ec1a583ff0b961a0a67bc21f00e133d6271856299e7078c0294cf18aa60eba677c4290ba933b611c807a99d710b41d74ce983be339e019805299cb154411b820299c7179430b4ce183c2139c0d046fb8e1a1bea66fc03700f533760f9806299b702fc14b4cd98c0a074c14b4cd7868a18bc1664cd5856205fc0624cd383b2146a529c1d30a2924ce20684071266294c668c0a707fd06c60d281b10049) (q (ReplayFast.packedGroup 6 0x22c5ac4f43815600927a0c50d070d3cfe30286030b213cf62fb82769e77227c44e840711493ce65d084eb17c93cde30e8f0d0c861bcc38b4f35806e0ef403f4ed189220f361d983cc94af177476847098d821c4236fc6df0e11295602583848a6b14d430c4935926a1bf4528ca550812295a37ec6fd08162942799c1511b253cc6094847e9e5f052469e4f2d883a03d46ed4f2b868e090a794c1191a0538662168e189ca310747284f27827a0202792c13d1b253c8e01983789e4312741e34f1f839214840f34cd3837606fc29b8d2a8a87150c6694f1d8b163c6e0ec85149e3310b40734627804a360c0ea82968c4b189431383ae9e2f001c00a81c29e2b08fc0a380849e2708dc1024f11871a010c6a94f0f809233f2786c61d0cdd3c2e3478a4f86620d62524c5890d09291e2c28680933f16dc2e283e8933b17c43f0499b948e267c4ce851f1335291e52485250a46291a524ca4f0a422922784ccf51e0f0e7c1e44f05876e0f22781c6230d0536b620c8dac9e0310841d74eff876a0f2277ec34b0d0d3486690847d06961a02369c6c90da53bee1d484529df312d472940ff81fe3bde20e843a9deb35240de4ef381ee01ba778c3790812025a777c14901013bb62e7855a9dd702ec04b4ee784323b9a774c4a5078d3b9e2a584e50ac53b9632984508343064c0d04ee3896a1152770c23519da3b7e0018ed29dbb0aac0624e278426389a76dc03300d13b061108ec09d6f084c75b415582aa020276cc54b0426158a76bc037077a01e276ac3f308d135de1fd8d769da7152c109820299db0f0c6764ed1853a1842767c29104853b360458dc49d9702dc028c051012d3b2622a84530bde18942ea405180020142731c08b1cc518be31783450d013b1e2138161068603a2762c6f30c8137666ec80609d8700b474e4ec189d63af275fc0af08053af62a4856283eb07b40fa4ebb883e3ae61df83a29d6f152c67a4eb5883e04b42344eb3821601ba758c3df1b493abe2478e5e9d5b10842284eab87ee0f8a754c1ad00493a9e13e815c9cc704b47314ea58aa2080a70bc045008e0a5a0a7c14f1c2d3a8e00a81c09d430dbc6784e9f809a0a5a74ec3c1026201e274dc0b7018620e203ec23b00f93a662a98ceb80da33aa74bc2ab0191387e05e8e1e9d2b123421c4e9383be014e01680529d23022c07b80969cf717ac73d4e55804e3952747c5eb04e939fe1f98e7e9d1b140451d4e8b855e07da744c3c1026601f2743c1491b253a160418d751b253a0e20f8d5c9d03130c22a4e7f877614041bb4e7d8aae15542ea4265837606fc27982748113007c04481bb04ca026210bc2171c7f154471f4e7b855a185a73cc01f037d39de1568274975739c45d54e75841601c2739c21100e91bde21785d48db71bdc36d84ec9c1b19643258de31c1a17526aec0f71ab939c610880709cdf04440374e6d855217dc13a4e6b868a18bc34344d789ae1452734c081008a0a5a733c3d707fd38be1e18e2e9ccb07940294e63883e03421bdc03307760dea730c5f70fc1397e20c843a99b7030466d4e5d87f602ca726c4191c99396e1e1803706f539662f786649caf127c21f4e5583e6017a1edc3db0125394e33b847c9ca3022c07d80d0859b18cc16640ad815202b40124e4f8a960e8a726c4890875392e02180249c9318e42b24e4787e61042722cbb100bd390e20e8e418a920e8a71fc23b1c7b064c1014e3b843a38d271cc5cb1b4938de0ca80249b1310b46c44e35822201ca719c41d07450dee280837a9c630fcc6a84e2f805a33b2716c02d00f538ae02480869c5308d403e4e278a9608d41024dfb8c5e0d141654db18472337a6c5c549047215fa6a9c5090709354601b83789a7b01240404cab846a337a497c3ef06f119a603686688e1b17046fd470b87620f22381c5f707d11bf6206892e8a0b17fc28246118bf61842338c5fd0ce119ce2fe86728cdf17f4337426984ae09a237cc25f1b611bb61d88caa8dcb1bb437246cb8dda1b2a13cc70304f11bd637c86f48de71c3438546db8e1a1bca2dac6fd0b6909e636d82789a5301b4035815a99bf0ef466f461b8d76186a68ec6051aa5207e1ef881e848f180c12342b7856e35423e9c6050fa534363028d288d571aac69e4d0380da347267cc60319f134063008d0299f7180467d4cff8c023432669c60119fd039e03680e681c701b407140e980da03a2075c06d01d50e1e1b7838687030dbc1c0408780d6021a33fc6030cfd0b4612f82d0859f097c16746878c061a1a340c6030d01039603680e487c70dc41f146198c02186230ac6010c29184e30086128d0b180c342409384c6024a13ac25d04e9145e302851699a31814669451b8c0a146a289c6050a25294e3028a528a2b181428a45198c0a14621c1c36f0705137e1b984de833309840cc408180d6020236ac60719a10ff630383fc880b181c20243ff8c0e0ffa201c6070805171e2e38d8a865f0cbc36a453b8a763402712c0f700e9388e30685289c4302ec70fc02d00a1378e2128de29c3b19b42bf4d81884212dc6c04e1b87e60de270cc14108fd2ec601f8041052d1bee2a4857e8db3108425b847e847b138c5d8406981760142033c067000e01a20f8c2790b6a1bec36c41c583e20a5a0dec1c5001a06f2041c06b008e08f40414e17829a0a5a6f1c4230ba9) (ReplayFast.packedGroup 6 0x3ec63858fb11b462e2271ec54b043238f2783c4eb04423c1c2b1504b8682090a7d8cfb11b462e4a819c55120653ec67d89046a093007c0dd50479dfe0f3c2558b949f633c4475b8da317211b1e0a88fb101d519c62a48213046e3af42b2857f0afa094c12a829f0ce21b1c78f50459b8a03b478c5043846e15fa820c0a3011a340a11fc23f02ae021a0f5c54b207107160f581c4a07f0234075503d820a05c281bc20f057e3c4a752c42701cd354e6a98bcf00920e1428584ff07060dbc1098237207a2f241fd83f7206e3a945cd5037979e084c01381f300ca40dc0428715048540de013806b206e00940c88ce4a07b08dc81dc549077e15f281cc4eb0442158a795cd3d1e563c3a81bc151012540d608d80e6a06708dc2be503180d600f40138d82a05f00f40248396985f03dc0818111185d3aa60dc8ea89cf3002c73c502d84ba09840e14cd199a20e2428a502b821204546324155808a0552814c6030c0e052424250278c0a181c02483869ee704f40734c719ee615da62bc111021e315a62ecc5d022a31c2812c3b5076632f2245c48b09462d42811c48b094631d2810c11118dd407e3028386a03b0e440314ea583263a92791c3bb1e45406e20f83a29d7310642a88eb8a033098c12f80e8997f12642578cbea02f05440405015823204f47d88d02a02707bc02f4ce1843e338237bc4310ded40461d48576a01f183420a500d8be209d2805c39b070940260a48084a00f003c01181baa00b09ac0de4e699aea39a2801c1210641096e30380af052d068e12d825703453f0e32f811d1ad938761df8e1c9f7f131c0c54c598d1e3162360c68d0d81295e2ef8fc2935b1a647df42ef85de26b214ec29d14ad1b3667d86cc9f5b12f47d64e31877a38c237ec0b50df939760258e5c8bbb0a742ee4f7f804e3dfa338c3310ce114d62f485349e93130c7a44d8982823622800c30f1f6d3cf61558f3c9fff029c6ad481f8c0e207a15bc5e7056d3ff648788e30d3224427fdc427023211527fcc35704a93fde19d82489feb197c7f54ff383e6019a7f8c38b1b693fbe21084b708a53fb610580749fd7109c08d84569d5f041c7574fe9822e0b0c09f80e29fcf0504216811701c93f96280857c9fc7364c7958da89fc314042934bb79ce22eda7efc3b71e413f761f388569fb70ec41e3444388860eba7adc3b31eb53f661d78daf86e236ba05bc0b702ca013c7ebc0c310753b360778ecc9cc703bc7314fd5816e041c0284fd38bd2184a7e8c50111d53f3e20c8fcd87720e8a7e5c0331f690b3605d805081c303841664469883211a27e4c3d707f93f1e0bd80609f8b106475c4d35848a22c252bc5dd1a6a295a71bc36f009a38da7dac3b91c352cde088810f166d316630e8fb51e1530c60368c30985730ac0998c589c27187c32141018202384a7e1c2f10abe19022edc5db0a4a3f0615186108a8717a42a14fbf8542176416d861f06b23ed637586408a7f14fc68545dd8bba09a2139c5f104e5350e3068be497e301b40358bf9057e2fc2389c5e50c251ba60368fb48ce31a3c30e86708d9f0d0416846cd8036002473d8d0b03811b0630e83310d9a1b3c36087130dd21c443388359091e190a100c1330efd034e10282010742034a03dc3c300f534e63ef8d390f5e350c3dc4fbd8cae11527ddc5f71a3d3ee615485f5036a09da156c5eb055a18627dbc5f71a6d1b1e38986c69f6b0d0427e499d80da047c0c0812507560aac08e8275133a17dc2284fb386de0dc47b14d3b8e961d2401246a785661a9c69d4dd1856205fc6e84fb180260202039c10300e53ebe2f484f89f5b19e40a584809f570ad414b4d099a12340402f4fa986260da276ac4191da93e9e013826b03de06ea14fc253053e09527d2c19319c9197632e85d49f4310847d04031885211f2017c02f00613e8e02480249f4312cc2404f9f808e090a789c5511e253e760248d3d07063e6e09483ef08d13e6625d83d29f2f0aac138416f817205ba7cac5510af93e4e02180629f2315447194f8f8a72032a7c6c66d11e128ae34a8a2a9bcf001c6f34f8b802a0db41c24f8987163e1e02183849f0b0f444814f83816a121c0c64f81811a04ec0724d538092354a7bfc1e9032a06ea7bec4f309de17527bdccfd046615fa1e6c48b07993de61b085ac9eef0aac0634f75862a199a6a8c3bd1aa1376601e8dd91b25354601b8d5100f20fbc7984cf3805a33ca7b9c3a90ad6115a7b8c6370ac13dbe25983d292bb0d5c4ae4f6d87ae3dae05783fe9ed304f469e4e9f80963a7a361c0a308fd00c601886c292bb12b40b8492b92ba24ac04a8a149ecf0dbc1d740f181e201ba7b2c04907053d8e0538da49ec3001c7514f5f876212ac1e34f5d803e07027adc499078d3d66751805e9eaf02e441d4f5585ae23027a9c3bd1aa126ee0ee80548bf7147c47542798bf60a9404f827893670ffc49a42ef85de0bd41718a0e935726ac4d6894105aa25124d6c9ab05b20b7c4d649b184ba26ec7a989b105ce25024d5c94313560bac4d94f5393760b8416f89489377097c12e89bb13560be44a1432584be09741924f51823a0c9a7a7cf4f138626c416a89ba9e9f3d3c4d982e113593d3e16d82ed13553d3605280a1004938b61db8e2c9e9700b40198ab29e93047432b8458864b04741b0865706493d1e0d785f89e8b))) (q (ReplayFast.packedGroup 6 0x338c30b85e908ad19c612e8670a1271a2c14e50918cd637e434986951205423e07b8c48991b13ac2718c8c94e7005400680608fc317d43f04a7194e629c414b508d9d3e0fec1c345618a921582843c4c108a9421612e825f0641420e2108d50a0db0bb4449501b871a3e4a069c2bf01fa034a7e6c08b1b7910f631c843c9ee7109c08d84549e27409c56f4ead89663ab2044c00b01113b4e01e9013004e3a1c1b790272062420a102c03d04093a9625b8d9e9d0b00f48098e8480a339c40284e558a9233d2715c1191d491be619c83030df137ae1dc901a829f053c7154d8f86ae05c26bac11f08b133760ec85188ddb047422c4671854e0a5a102c02719b90646024838501a33c3c0ec8f2a80a3064406880510ce22f345bb8bcf0a9204f41098237040a2f1c10985491d7237ac7898bc917560af408b8f18840b04642138f73057a08120c8c0d100a219c45e68b77027a364c5848191178e152c1098e4917a236245e48fcb177201243764191827a364c5848d7500261bb2068c0510ce22f340c881eb1736009c0688b0900d2000c0198bb91da638aa376c6ed010d03460a48bc9083e050c0948007004e2c240458e51178e03447e580f917722eac6c7906d1e0e2f3a6c7cbc907de0ffc83283d709263d245e8419180a22f343388191179e3f3469e8bb91b1e2f2472a8bc720f710748394d8f8776363a72acd3d17723a1c72a8b089f9b01445e68191179e152433881491d762f226d0c0bb0dd703ec04b419180a22f340c881eb1735064602886711b422f342a582131d6e2f2c0c88bc71c9216645e841919b262c2437581909e4712dc2108db28323364c035808704663c8c1b7906d032212dc210907a9e47364c5848edb177136860288bcd0ce2051c0a48bc9083e2f242a58da100923f345dc4da195322a5c0418e6900d6404c67e82331b422ee41b7906d0323207c0c880249e0f0efc6c74edf8292021a72acd8107de3c8a723c5491bd536867778081179204f41dc854b20362dda133c5490af9026e13380f90135363e20f8e408ddb08cc76f80688dd700ac03444e9883a03ec21d43b18c0e180c24141f589ce08340d04099870a34f42858147028607d466d806680a30f241da805101320e7e24e8bd881330f2433883b50766391c028849d1d6e2f542cc8d9517b5015624e8bba80a31bb433883c9076a0ecc723839f07622f846c083ef1b2a3c1c03480bb0002015404c841300a2079414e82f91b1d0ec633886ed07920ed41d883b31c8e39540248435073e013c0b2906d079e36542439085103e35d45bd8cfd0466084c76c8db9053e081412a8da109d20cb470986eb06b142160a484211c5641ee2c684809cab2ef45e181491b3a36545e24e4797d62f7c723849d17ad391e0a48d9d1b2a2fb2376c6710dda12745858ed1161a05241e78eff09522c4c6ce8b148d471a8c1234d75827a3ca2376c6711d0e41ec7238d750ce23a1c01e80272026395405a80bf210e0f9c84281f300c60e3420186ed1d0a40c454f8a9321130fcc3f946ed8dda0f226bad07b0ce23a1c6ba8e479da207ac5cf4d758ce23a1c01e80271caa02d4844908503e6018c1c68e471d0e02d48438d93007a404c6ba817b02e6422c1178f7ea117398413a85f108b142163388e871caa02d4843907b210a174c2df85d120622a8c1f484f509c61fda844c6711caa02d40138e87007a42240f98063071a422c723ca9f1c8e2a4a845cd930ce23a1c72a80b5210e00f48098e85004e42240f98063028e05e46ba817b032a14f429c85ab03823d2432b826f07d21afc2e58686a11319c47438e55016a421c84283250b5d421e8138a951c8e2a82842c671007a404c74285a8a10701ac1b78f0f1a7a051c6ba862703b2420640f83869cab00f480980271caa017c1b790271a7a07a48188d74a027009c0609012a0ff073c0fb507d86760d9a83dc6711d0e3b445ef50798676090a83bc5491f8941d61a98c6aa0e715241dd83a2a0e31af41b4503d820e376a7adc351017240f2338cf5b179a19c45848b8b1c1637fc5dc80031da63c3a342c33f0d091a8625386a09da708cc769506f8c620b3a836c383070e14241cd50678a220e1a832c0bb08211a861ab86390d41418e0cb84dea0c318dc6dcc54b1b71411e27f83849dc70414765449d893a0f3a36dc4211dc515962a485648a0b19ec31a44d38a42134c36d85049eb7411c7ad8da31d6e2e446ca8599172d3d6e7ad8d3d20c13d6e5c98ecd16fe05447ad8bdea0c31c2c5e0504f848636a2822c2bf01a53ec61dd90629aa7413c10146719f6241947d890610ce23adc5e5838d1aa519c67d88b8b177241b47d89061208a2f3c5dc83bb08b6066c0278670a08b3ec483090451e22419a822cfb117162ee4822906d979241ae24a83f320d302e42085045a0c23ec41098b8b20d608cc83481510a96080c1028005057a4112834cfb120d22e2a835cfb1171600f4043815120d33b345bb50679d6e2f2a832cb9b03d64182831c50109c615242b18527049615f2830cfb117993b3e1468ece9c8f1244723419183223b4a72ac0611caa0e426dec41f1b79417e083843e9c0709fc701505d85da0a7282dc08d0049416612e82610381415e12e82610b7e174427a81c0a0ab0a4413f80c4a0a70a2c0ae505183de07a414b504f80063ed2826c0a3052d) (q (ReplayFast.packedGroup 6 0x11844ee42d785ae0bc41748a129e47077c0f28ba089d713ac5d04cd18d26438a528c4a5204526b60ec8cd0865b0cb44d646fd8dfa29426c5c3c31b153a8e2778ea29d630acc80c4acf82963c8a102c38f040902ae0558eb082b305645674f7b877e3dea2c0c3bf0b013b261d48ec8a1ff18ac1d750fd8b1211f26d0c08b1b4111a61dc8468a1f737ec2414bb39ce22eca87cc45f175d3c560418f151cd143de2ae80509d47065c2868ea2a1eb083412950f386ae2eda5d7ce71175d014e0f2805280fb0f0c03e50f1809602341c180af1a0529561c08a551ccd41760c4905d03153f1e6c9803d1f8d43be75b8bd4a1db3adc5e050e987ce43a2875c58d06921a02874c0cb1ae228e2113c00b0026018a006c015001a018a10fc21f044e3222873cd99048543962e786d4a1c71a2c3488a309e730abc83e4d719e72138c2738ba29a0b35c4682416f892a05ba870c48909d1437e1f388e48b1f163c0ec90c688d30fcc24484689d03194c74050d9885a01b47b35017a02e0544363804720960212794c1411e51435e2f48618a1a705442404ba19ce22e82867c4ad11691006259842102aa01ac6d4858d0b0e11f42008f00a0bb0ac40635021807a021a26ec1d709ba145a7d2c20d1f49406635d85370c2926ae34c905c8da709a436981e68a5f14bc309879b0b7609fc28a49558a6e33ea177c9ab05de25544a682d7129d255617482dd12a9029605180a501012dce5d680fb16e53fe66bd88f49f4738c45dd4f218d162382774d091120d3a8e2aa84de9c5b02a406a83da9b3333f41a380809b1f363c8108b909b1f041c0818bd495e3009c7518064956311bc1d748bb804e06fc15490511762416a456c4a71b1d1c661ef80ab01251b0601e8287050a1ace1218cfc8bbb01241c244ab8d821acc255871883eb07840fa44ab895639c45558a6506f62a4c78288ad150112ae738815914ca07943858f0515262a040248cfd0466094c10590cd0956177454d8a8709d2128c2ca8aac90cb08a425547198e3239c443248ad850e3caa38cc6b31ce2164c55146d180d60984131836f1f451b0635986d10012003c38c8e710d820edc7908ed110ca2a6c54f88ab8aa63c02432ceff15551c660ac8e871ce23b4454f46d19e0a1b042df85d300d600f46c183e90e891b067388a808d730fcc3a346b3954e0a7c03846af846a38b2337c8d1118e0b8448245dd84be098c09e811701c512ae12f825d0cbe04741944159878a12ac0288158879708b443a415982b2368c5584159846a12ac0ac831f84260a7e1088aa682b30a1c142824109562244117828904aa0a7c18f90d71ff212944328af12032056218fc31f06ae0f2c558431f87962afa14fc3c509560a1c142824104ba22ac448822f05a608b40cd829f04aa1abc2bc825f115a0cb434486c1063e22d435486b90d6622f445c88bb0c3a19bc2ee86d10e311b067828ab0863f1a242bc825f115a095419682d3112209744558285051205ac2528865109e058418f8677117622f42f08f368d5f16a42d5851d0d120a7445c86af0d4a1ae445d88bd116a178436082689afb08dc869486584aa05a44324ad784520c8a255d0d909552a2e28b8590895712ac5458d99155912ae545859515560ed42558ee9153512ae8678595155608dc56b8a8b203212ac6be84b5116935f6543828505122a7c0ae812d10c92b5e6be8a8b04663fe48678ad70cbe19546be8a8b155a37745784ad7850e433c142824304f6097c12e859506d60c8c11490df15ae33dc55650df846635f47fc8a8aa1bb01c455150db80e22a4a869c2351579433e54590db06a2434c142827b06ca15cc86750d3a1a6436e54890d99afa01c2869ca8b1afa0a1413d836506a2225a6becd7d219b08441078a909afb082c108828504f60a2414390d3151635f454d811b219935f686980ed151612946be8ee895172a2c10890d780e22a2a70ac22909e2385286ac3510e79434e142827b04be097419083290caa0daa868c235115d433e12f825d1183230446582e111c143367668a889c970984131836f1c951b1e21686c692c7258c1708954a033046c213901893d327a45cf50cb87fe3bb62e58eeca193399c22b50c789b61452862c5f31a3d430e15880c8a1170aac845443d82a2121207ac41d01ea10f2860ce7d2139296624a83f314b126be2e58662843326bc4c4819f13bd029e0538402834308640d050bfa02e3f8285ecbbf20d62f72544ca89150e0a5a85dcbdd0c1a2f8a04dc08b013536f604580f91b7942e67318bc89fc33b345c045c389ce3f820ccc5c3033127a63368ba6931727a44c5852313d530d607b8c349da7050c7694af995ee2be414b50b78146057285ac3e9136542ce07580e5022e0b2a858c65f1ee542be23983fe8cbb195c7b9464f8c9e1972820c11b208132fe2528cbea15b129c65950ab99723abc65b4d278b82349a854c5bb0ab5429e15880c4964b043c07b8b24a14b345c2e783e8a01f127c80744158c1a12b420a50a38fc206ea7c1ce51011613a40948f83012d420e021838b07052d2e25990828917122c5a38497169519a633480e4a14304546d6c63d1b592ad61f98a5d892619b452e4ab395662ad42ea4e098966382284fc4290909427632f8576a13717141f24c718cbe31c284cc25d04c206ea7c9c38b1f25425e73d81bca12b) (ReplayFast.packedGroup 6 0x2a4c0288cab1501087e11a8ab683db11d4702405992062414345890680af3ddc61a805905960c3c188805708b217d41f4842308a9015e1f382cb00b2087c61a8edd06c20aac69281ad03721d0c7dc835b02f20c3c17e831103da089c02b8856844f0974031822700822ec407191070761015e02b88690e8a23dc47a88cf019a14e401284070efa23cc1ef8f190da91d0e1f3874290e7213c439884c927b0dc422a83ea8ce319c41b546358c6a36ba499c68b111d23e619d836a84ef084413b4871867e1a0a053cc2f014e2de40778b8c8a8b18b467740599eee0b2c18680591e7a17dc2a282ab04ba17ec062835b2136336a2fdc0270bf5185e1098bd6814f041c6994059814e084c1658059061a2262053c6170a8a029c1658edd030a0c3c18881ed17ad19c619e833b2041185e165830d0422226a10fc5eb05960aac47c861680b30aac06382cb1dba0d6c0bc818512660c3418782fd0622017402c821f1cf21f3c0719107076219c210fc2cb061a3b740c28545014e0c3c188889b03da087c438493385960aac47cc361018921c65eb8221173921ae4cc81ff13291dd63458f368dbf109c21180928a8b30d47bb82cb061e0c4422c8f3d061a009c2a285fb83d21f3a2a2c2cb061e0c4417e825d220e3b740bc835b19b60d8471583b187621512053c25d05560b2c18882fd061e0c3405391070bf61b7c06246e5804e379c03146dfa02206140bc835b19b60d84073850b0a8917ee053910705960c441869011061e0bf474b818502f20d6c1b080e70a1619c42a2c6010c0e117c5648af30bf615120f6c86b10ad029e7bb81ed05960c340538f3d032a009c0df40a785960c4418680a70d77154c2bb40f781f603dc5ed45fb8bf61aec06688590d2e217a35dc8d50d2e23422fdc86d0d2e21c22a2c85d11a603344374277841a2e72053c2cb06220c34155828b061e1b9413b80a701890eb61d68576814f31c4145835d02f20d847bc87170aee0f4c1d683a90aae0e2c5238481014e215c4358c19194236c465e435d874e15da13bc2cb061e0aac188830d05161b940f6859f0b42164c1b5817906ba1f3c79e8c7104ee16e43408ff90a174044240435d85560d7401380c686bb0b2c18682ab0516167c1b581790b26168418786e503da3cf413b8c710b7a16e42f58681018e01642a2850b1ec6120c7fc41ed855607b436f8f3c83db0b2c186830f03a631c41ae8f7703da017435d85fb1ce22f522fdc8ed0bf623a21aec2cb061e0d7442b46e5830a1af41b5435d85960c4414582ab06ba0dac35e886a86bb0b2c188818510d50b2e155835d05963e5c36fc1e9018d0b2e6a482ca814f116c053845e85970aac74782ca85830ccc16042cb9cc223e4155835d05160d940c28e6111ea1dd4155835d05160d9c344836502f20b2c73084370dbe26145118333019a0b9c30f87810dca1c4413a85d712791b7e3ba843705560d7414583670d120d940bc818505260b2c73085d90dbe24fc29282750b7a17d46218932927f1a2421b85d91f821bfc37988cf127b0b9c70946df92f6265c19980cd05ce187c36f8e128eeb0d74155828b06ca05fc73088568ee71dcc3ba8024927724ec49f8974927725cc49d851f127925ce291852512e5419e35b83689e1b084c5d94ec590be2184345885c90e7092c42541e78546071c0f3435d90e639841ae836902fe215a2dbc6970d1a25e21aec2ab04ba16dc147835d018938de1078bb2988f147428b899a92d7061483848fd92da25ac292893890e70aac47e8872988703b48458f190f4d21ce07685b7067a441c1658e61055609d46a4908b0b7a21ac4398f190daa117c5d7810f17a521ce076908b0f4d21ae76288f88efb310c3068c4688bf1df422f887308ba21aa480cbb7175e125c5d5445f88be118448045b7855616dc33840d38436034a6a5c2ab1e1930d615588fc96e7013483348fd830a03123e7c195037d1e9e6a587a7022230d23d3cd4b16e51aee35d8d2a8efb241c47e846510d91dbe71b851485c71dbc3d387cf05c61df2883c603067e19c22dbc5b704e9352e08780f91a953c3613a85bd012525de29289e2927f25dc290893e9d8b10dc47a4717808e0202165c2ab067209d42dc82ca839b07440e643358c3e0cd4786871704263b1278dcf1b070d24be4978e1894770dd428083f30a32029c51d4f318b1a090a6bfc559075d1296252810b1afd01e61d18079082e3cc2882c13100f93eae01e808300c2018c6cc80a51f550f1e1db8ed71ea6117c1e34273835e09ca0e6c1cd0049440e29c90a4a20318ac33f50eb893e10ea678c06b19e13e0e07d8f82a1c734f4040804508054256159909494630dbc1cb4a1b94360b54518502388e63afa6ebc5cf0b9210ca615cdd719f92fe66158bf886ff207c012837f0162100a064c04f019140665db82bf18a13f660cf8ba09de3192c2b586591fb1333e0a2814b20a1276625d814902aa02144d589d91b49323619e836682df04c40b74a0f8bde347a4eec08b1de213a24ecc5cb085243ac24049ab88fe120c21590ea8dbf1b7c3c046478a4a067c4d54273855209ca322cc8d199d16c632285b10c8d260612e82a9052d0b9617282dd05ee0bd44ac42e585ca253417d8a1285cb0b94171895292ff0bdc1728a0e92fb25f44ec897f08ca279a4bec9dd12fa11744c049dd88be)))) (q (q (ReplayFast.packedGroup 6 0x1eee3df86990f75288e5118103020e2eb2511cc57170d00fe036803f20b5280621690d293ff0cf419d80848b630ce41b342698b621c2413449f3815e42ba139c31b04e527c6157836693df0a9c1868364938b179c75849b1884211524ccd0ff148d265e7388b78932b033409c49939c2e021a369c46f09d5067e2f1819f0da52646153830d06cd263e1e885390721263626e851706e600924c2cda9039e3f8a4a0c213042208345d148d585c22502467c8d5119d25ee0e7834692f3139c0f08e228acf138c2b34975845243024b2c6bf1dfa062a4b0c4c31f79257e48289030d32236a49fc4c1126f0e3c1e945c383c2170a28cc5190fa6076c67e43818c0e18141c0492d8cbe195c2d348f794c2298c34c8a3282c30a0413e816091ab23544e1868b13812356349868f13dd233e4f989c50d3227c245ec2a7055e0702450c64d0cb636ba3c0c4190c723a52371c6251b2d1b16145827d03f511de23b8f6a82730ccc3c081390d8a1b8a443c33d02c121ae21680e48e87010c1c680648d8308445c946b59aa2121c7ed46b388520eba2e8c5d112c22594348895e8ba317444bc869512d91746349869d12e114462e8821116dd0e166cc815c809b013428883848ba7009c0f9901a8ba301c45b745098a1229522e6cf4d0189171e21a8c2e8a3705e46b144f785661852275c33f1c090d1e1a3904c89cb1784176826888eb10ac23e44498bd639da058c0b11e850ed67a6805683a307440d8431f876e0ed45b5425f88960f92016c02d063e1574255825f0b42084454b431f863e00b212fc887005a084412f8aa7042600b212fc285050e147423a85970486171c555825f1f1236a45498e5b1501097e28e844908ea165c5558237151e168c556827b0b7e185414285cd0d0200b410582870486097c12e81fb14ca06f40f2856f10d62644345899288eb15742558a968893083401643cb8092402a192c4b70292367a177c0491eca14c41c342278a423f620d0c4e309d501ee34988f0805b01ec01682ef1e1d01ee23a81a1005a089c192827b050e168436081fb0b7e168c30a844900f617442df8287050a09ec14484fb188e2b8c1e58a7088930a1c14284f6864b00b41138287050a413c23a81a10b420e5a03dc07b20b10bbe1438285044e090a130c4ff0b010686467802d044e0a1c79581a104c236141138aab152641ec54d4261844e00b423a8285050e090c79585d10a36173412f8d8515562a4c54382370d8e22dc3438a9f0a0222f43368aa30b4a2ab20d0c02d050a089c143824308ea02142e685d10ab601ac6158449084e0a24210815d1b6a130467e80071b5209ec130825d05de05e42e985a703f61ad4192822f037626c43a18ad315b213940d045d38b7e174c144853d21690bbe130825d05de0c9484285a7045a14e42a081c085df097c12e822f05de36145484449850a109c144842102ba097c12e811d089205d41178f4f1522389456144f7800e1aca03dc571213100b61438285044e092423a85cd0b7e09ec144807b005a14746be84f711422be42d186810c2a25d457d48a188ea01ec46a8f89126e36c486d44f7844e24b401688d51afa39541438285049213dc45088f689ef157428e85d10b7e13dc56a81e109ca263a46ac07b005a14744968287050a089c12484750b9a16fc13d88d512f62aec53485a303ca1a0430a8abf1afa265449f899107a21a444c6497b805a24b41438285044e09244bd81e51afa21da4bdc8d500f600b428e8287050a089c12484750b9a16fc13d8a7714ea08e42d186810c2a29ec4bac93f07a225ce45a88b90d2222f246ac02d0a3a089c49b898514ee235475e407b80f624de0388a8080f711d411385c70b4213fc03d8af7046a0f0c7ca407b844e24dc11c83c304cd00b623a8227050e0a1413d828912e601ec2d2802c80f725cc113847512ea0a1c142827b05121684016caf5157229c46be802d00f525d623a897512e6089c2d3838912f6265c53a8e2f15ed265e4c28d8514c92616717893692f729a47a5806892eb089c1428287049235f4458497392e625d41138d7d050a11d41438249071e22c24bac22715ea1b2e7d28ba083cf17640f3868b0d961c1c7e04973925a23dc01390990ae213841138973157a3af455d4973844e01c45558ee1154d24fe50089a3140615c428f89fe926f01c4555492d844e07746be825291ef009c82c4475844e11d447b8eff1e0a2af247bc47521ee12aa479c699176d0f2e6748ba0844f089c1e58071152e3c1454048a189c23b62113c597044e233c4508ed891ab0a1c142827b0512138c53848a189c6361455143cb8796165c2ae877d895611d21e5c051044e0a1c13d877d114207ec82b83ca9143174411382870efa1b4428b85bf09ea09ec2ce861500d600f46c187510e9e1d5428f88879ce22a8a3bec5bf044e174427a88cf050e09ec12e877d004e07dc11688751142224c2718fd88efb001c46a827b050e089c0fd85bf0ba213d42ce861519fa162c44381e50ef9221e44588890a3e221a46ac22721b90f2e3a183ca919f01c4553486994b60f4451e477d94ea152c13d82870512089c1428cf514e11d0e7918287050a09ec1448a7103c229aa1d8c92d07a224da113c5930b36089c02883b108eb01c454b43b180e22a043578a648597232416a88d4844f3c442c9859b00e2) (q (ReplayFast.packedGroup 6 0x150c3af87f308121fd2205c6ad08161ff420688028d5b1d8c3b484070ec11a961d2837106de0ff4351cda5015e12022f3c61f07a62a3c2f3440586e20dbc05784048c6b013c1cb440b88161024406461f951e1ec22f5c6a50046003c00b80210bd31ae469d45e780ba28c22a2c3a91a41067e144819e87270e4c6ec453786923cc228dc2eb12b113ee08e896088ef0dc435944378c0615121c9cfc707a50d76178897e86670ac428d42e78142352a160c5e5147909e635686d284b30f7423b4227867e1a8a04fc637013d072e12e88ba833f0a0484640cd8eb2027e1e380cd013e008c007801700421d5434b8d3a813f067c04f81cb0562089c6b3875c83971d041e8819f013e003c00b836f039613b453b41cb844e1d72066c393033d027e0cf809f019a060c29b81851cf61f0c3bc40cd813e089c1d2837106de03341468285067e0cf419c85e706b620543ea8787090217ac20287cb100a0b8487c40cd813e0acc1b3825903962644189809f127a008417f83a501d20964011800f002e2a8c066861b0ee5033621b89970c361f0c0bc8783019a1f3212cc3a5023a11520e5c09f09f60d740e5830f0fba25043d183710bd1072e113809f09f60d740e58e7b0651072e01087030fba25043d58aad0c69067e0cf873c813f067c39e83c70eaa1a5c1138023001e005c0108d3b078e1a5c3c780ed02ca0e94010817d030a0394392875d0e3a027c31a8738813f027c19f82590c3e0b9c19982c1132a1b8422d82790d0a29242c6875103961cc23c7caa303061c82381c339054e0bf41b34635867e35022f6c47302b9089e11387590f760f1a2f3c3a7074a0a3c19c8634844f089c1c9c61b0a6e1faa113c66b033e0f1c3ed8a9f0fad067e1e3834d033e19ac34787db104a2a7c3f8419f844e20a41e385e7103a0d342f683d106de067c2c6879707221504127878e833f089c41483c70bce20741a6882105421e4c40c85ed07a20dc41b7862f0fa20e4c1c887fb009e14c42a087030f2a1e3c0cf87c88f270f1c1a685e70bda179c1e3881d06de263a2f3c2270ff614de1b88a92839314f47e9419f8a42072416a819e844f233c1e3869b0fc6204429f8537044e201c27dc5e709f514de29e87ec844f13843c98023001e34ac3ff81c10f8e089c40444fb856e14dc27d45e78ae2179a3f1caab119d1f0e3e180950ebd1f6e40887e70fc61a343ed4825904a1a6434988288c47180c311802d1b5d0f961b883e4955b3f9c36b45e786e6179c29b84f48fbb008c00787dd03852aae3a08a9f86de14f41e88390919f233c1e345e98bd20f92549c5e907d124f61d285e912792a4619d82408fff0dcc1b787fe90232a44414869510212a4634d868f1029207640e88210d3a204212fc5ef04bd2096412868f1041091e1a58246951f15043a04a7780be0e4a467c6990ea9207634c869b1019206e10888ce8fff162428947f984fe343a3fbc6030c4636ba272c29b09c91fbe27682af11f216423ddc68b0ea91ec61b787fe8f2f1eec3d8478f8f1e1e5a27dc3730046003c66985e709f51f7615b81ba8f2b1f7440e478f8f1e1a643ca47dd90361a643ee45ed8fae1fbc34c87f0878f1fdc3fc83c7162a17b47058b968ff30dbc3fc43c786de0f1c3fcce7117890f1e1e387f7951e08443964765855e23e235cc37106de1d5420684070e3a3d8c3a343c7953e1ae45b683c714f61ae45b68a93155e2ab41e9838f0fee1fe42cb8765152229da3fccbe906e60dbc5f785130ff12a8e011800f002e008469d4a93878e12cc7188be2878f0f1c5e846b986e20dbc7998be307fa1ae2547c74507ce39d45478a9302362a7e5c185ed1d9a2e5a549ce75151e0dcc1b88aaf155a193c1d2845506de2f142f68a9f09660ff45494a9f972e3d7c5e84a9386de2f1425986b917c52a461b983710c9e3faa547cbb70bda0da473a90d5172d29de2f68a77172d205e0d08816950f181414782930c06361a53bc36921aa2eda40bc4e7191d1ad61bd8bee878f0dbc5e283a5078e1ad45f147ff87221d022f6c5ed1ce22f4473887ff102e0e9458a8ed117c63a1c35a8b6c902f0dbc5e247ff8bda0dbc02787fe90030dbc3ffc3930e811fe628087508bdb17b43a247678a9206842b145ed9ce229dc2f68b1501da0f9c08c8b8301163baa2f6c5ed09820f9c1b8836f0bda12ec1fe8e71178a42245f145ed8bda0f4c1c787f70fea1d9c3fc47f7801e005c684476786e20dbc20684070ebe3d8c3f945ed87ce0f4c1c78e7106e60dc41b78bc517d217b47e987650b2e2fbc28985011012206c20684070ece3d8c400476597d20dcc1b8836f17da345c2718807102e103420387651ec61ffa2f6cbe9155e00b41d28373003a11447788bed09c61fdc2f684f494f70f9c3a24a77874a0dc41f383e90bde421a53ac06b085635fa0dbc1ab036e0092538c2811ac129ae5bb80fb178d258e4b1895985aa0bb44ac4a6980da109c75049af8b7a26ba1f1c3e707c5298e08b81411e3129867668b7c94b7387c5874a57856e334a52ac26301223df209dc13b207d28ce1ff90d91b49288e5198105144528f635884f692f710a47be46f588563df22d9c4ab1ce22a5a26bc36d09ae07022afc2b512f513b61578d66833b06742af85df0a4a176c38286ff0dea1bcc27685b314ad28ce62b8a2302262e323dfc5f32149) (ReplayFast.packedGroup 6 0x1fb67888d93025207d43f5ce5116f91f9e750842307fe1f8e7a08f1d070d1486106807106de164c0fa8bbe894b1eec1b787950a421f8c78887e7094a1c1a3f3c7951ae607d45ea47e399ee1e546b98bba8a431eec3ca8f25036e3c440fa852117211f765e5860d17a11f5e35b885486cb09fc1b247d180e22ea23ddc7d10f76165473887d68fb7078429447d79e222e6c5e5897917a11f4673887d08fab131c1f38ff88fa31eec78885950e3a3c145b3897916d91f367688b9e8f973c140fa8b668f93389461b47bb86de1eec1b787c306de33dc7828c028f771eec64047c7981e3f7c65147c39e0a2d7a3ddccf717711ec67688cac876f04943d3871e87670ecc1db8c0c8f57123472f41f79dee2dea0e6c1cd03ed1e8e11490048f2f18946984795884e1a923c9c1131b591e3e264878787ce35ec51b474f823e1c7a1b7c36f1ce21c2c2a9874f0c5201ac3c7436f9ce21c2c5e4874f06de2ddc21386a51c622d821b7c70b1ce20dbc85c8b8a86df39c43858bc91ce21c2c1b78e710e162a5c54c87871d0a1e3e6558b608f0f39c43858b9b0b261d823c1c36910cd1de60a58db28e9f164c3a74773891a2f423b7ce3117911d3e655855d1ce21d3a3b2c58d08f24082020c29104fe010404986228e9f1d3c3b28b688ed302e408388ac8ecb1d3c385859716c11d3e3a78be517ae1d946738b108ecb2aa45538d93025207d47288ba316fe3a147998b930ec73abc5ef475f8ebe2eaa3b0c1f517951d7e35b90748ebb223443c82e110f51d66012875587c2024a3a7c5970e162f2c3a7870b17962f1c6738b09152e2a647428b8b1d5e3cb45e48f3316ed1d4635286b112f51d3e0fa8b9a8b8b10dc241410b9cfa0eba084c10b0212325a2e0d0e719f910ce74285c11d0a1a9474385c51e4a10ca3a5c88504a2236a3a3c22921391d1633d870c8e832da45888aa91d090b1e08b82c701cd1cf67108b128e73002c7ae46d38aae1b4a2aac55520c51cd676887319dfe2f82305c5512085075e0eb898c87fb0f741fe41f18c1e182c0f8472d9f861c1608c87048e5310941d747259f962d92390c2ed11851c767828b5c8e133b445f0470784ee01c2382cf29096e050478c80ab21f51bfe0288c1c8de737ec07346e39bce4072370c39510fd1b4e21583ae8ab310ac2ac83ae8d93192402846c1a0d62d9224cc4af09322f8a26fc4df1bc51af605580ea8d73156c1d746b786a243ca359c76506d60cf404243a799de0eba0dbc70b074d003e00781b6807f003c01f46b1801e29d2356c00f13311aa600786e283a3003c0e84443801e110a056c00f01590ed600783b48163003c05845cd801e17320e6c00f03991a960078cf086ff003c1bf4651801e3a62327c00f1561072e00781ca8c93003c4554647801e3aa2320c00f2061189600786248c53003c7804627801e291a311c00f0c4d187e0078cea8b0b003c2c243ed801e0fb21d7c00f075d06c600781b0804b003c01245eb88f20332296c0510a5917a621184251efa40422f3ca5118e514b67828b5a8a4339bc63744dd89ba1642272cce5000633b2230c1331dad113e31982ce88170f847be4215842a38fa202c4211df10f9610986c087bf18ec6dc43c79ce22e521d3ce7117110e960cb81c286e718e46dc43718aa208dc70e436f9f962c220e9c1d30a5a343218cc3dd07be3a843b742f58d1e1a4c48642df85f20bd445342a385c20b7c42f425f845e247a0edc315045d075e00781d703b60092066c00f1c0a43fc341409f83b2412a011c9e113be14844c4401785da005a010c06b048900761408dc8802f178427287090c81003e3a28405003a1cf453d809f001e113c3a2400f94f6027c1d2872108a617bc00b83c70cae1924010873505d600b40074021813e29ec32486510cae0dcc1b8825d0baa0a0c80640178e96007439e809f0d2a188c3ae400f8046008400780171a76027c1d2837306e21fdc2ea875d1b1a0c645d7401d813e3524066809f0e8a17bc1b78721001e0e9c1b98023003a005c010873507ca112c69d82a304be0a3c14283391c1a1ce411782df1e1a1cb212fc0cd013e1d142f783c706ce09ec15987f70eaa1a443ae40cd819a027c3a285ef001e008c00b802106220d8418a872d04be34ec1f2865f12821f7435c40cd813e1d142f7836f0e420dcc1b880cd062a1cb401682a308160dac14785d50c9e07f2205c31506220a0c15788a1200e2502151c09f001e008c00b8021054503361b9837106d2102c23085d504f60332230c283051e0d92205c3a5004218a432480e90201101604f825f86e2097a1b7c09f06e21d142f7844f07d50d1e15883468633101423042a38d6e1ac42f440cd850a0d9204fc40b001e005c04f805f00c6033429e8faf0e8903363aa80cd0816027c0118021001e005c69d805f1f66101c3a340cd8816003c00b809f019a018c1b786bd07a2263c1c8851d0a62179c39e80cd0d121d642ec8fc10e0a1b24151840b001e005c04f805f009e09443a787510e5a17ac3238f1f0e421cd40cd83191f2d17ae17986890bb218443838d2f0dfe1bcc354875d0c3a293c0838642813f1d6404f88010b4a28c43a0440588b6117420287468bcf102c394446188c21c92205c759013e187c20583d1097e0f9c3f5454385020a440fd440b813e187c1e985e7081617ac352440b8816))) (q (ReplayFast.packedGroup 6 0x1fdc4c041b381aa050409e88ff05960aa40d381b31d3e009213cc553035e187c16580cd05ea2eda0bdc595027e342c688894d00aa247c2ae81d105ea37ec0bd87a70fae22b20e8cbb70226074442a885f035e0bb4428417b9a161b14688805502f6039c78c9011019a06bc17a82cb176d07465db8113031b215442f82f1109905ee36280550aa620240bd901101d2002c00f81c305521fb20bdc6c51a2206bc75082cb01be17ac5db81d10fca0bd209fc94d0b2a01544a1818d1a021e5c09f8dd102f225ac6f8828d067e0ce402b81f90e72038a09fc0550b2a06346808943027e04940c0817302f6404473c80eb1bf6142c17a8825113e122c43a417b827e04940368ea101ba154c30f8055041606342ca8943030223f446087f102f61a7434b88e082f7234446d82db120904fe0c680550b2a250c09f9011037a39e4224885b0f4e0394074817b028237ec40381130e9504fe0c680550b2a250c0b2855d027e1e9c680871f115a113c750413f80aa16544a185530c3e3efc0368ea10aa60154404818d0b2a250c48f813f01c2037c2f5827905563a7c007427980aa16544a1818d02f634044a5418d80aa063413c85731de909e60c680550b2a250c2a98279024a05d46af806d1a7a24e410583b71d42187c22480dd11fa19bc3ae848b11be01c43b9448b91aa07942458dec91fb240447e4939a02206f473c870301d50ede02a8595031a09e4092806d1abe154c750861f01ba10bc27583b701b63edc02589b2876f165449c4279831a01542ca8943129e062449e83b71d42113c13c8cff03f1254622482a70e060d9c19f81f8927b24f421684c6929f01542ca8943067a05f41b382a7056606f47b08d3f1d4203840f6894b83f2050449cc8531af619ba429cbb712020162151c85910a62144151890083f31e9c0fc418d80aa16544a1894b129e0634092855312711fc607687f11bd921ee43d888c929f0494036855301ae3d9a450c8970d32229a3a5cbb712021d2c450494d80da0eda42dc8551096216c42f885d109a1a640ce494b80aa16544a1818f030e252c3d38141098d252e2ca871f1d4211c4263494386d2288c09388551096216c38f86b712861e5c42f82ed10a2112442e86990a4a31ea3cbc5730f2e06f24a1cb2b03ca316a49ec0e501ce1c0c39c49398c3e131a401c01d214d0b5640182d492670f9c1cd88e48fdb0e6c02687ec923f1574486c4ab152e39bc57448ff97562ebc1e68f05181123f61e78baa91570f9c09285951022015447b80db202239e40758dfb0a1635ec40a88251156235206dc06d0aa6003c06d8f6691ef01b40168ea30aa617e437b8f6691bf128c24b8f05183123560388be891a7258c4a6895305b6253a467c24f1095232e688872b1aaa209243dc87b065a21f2460c8d3121a0b6c46f42f59ffa0bd479088de917f0624646818e90df20440168187090a1c0c28285d488cb243c437846511fd22ee4468933111507e6425885b10a6217442f88610a4a07e2456c85310ba217c1968854915726244bb89de914327944f18699137d21e6021887885930b240a581450a0a0a5c2ea83f716e5079e49c896f12da25c447e81e7129521e62c48cf9070d20a61a580cc890b0fdc21483870b121212412c20f176d1f163e28017101d20866208cb701fe2f4240ecbab176e12a440a4505885614120f6c58903da0e1a0f1c58903c5206647788ed0d1623c22dbc85f0b6e216240ac8f719a2297c3478a2e9023181c80f480d8bf21bda404d027150d201e8488ffc8ff71fec5d54805943a28541708a2c9007200c16e8f54900722fc17488ca8da31b4474248019002286c512480190020bb41708a1e9003284416d8a168fff020c73447fd975e2edc24b8ee88ff72ebc5db849711cd0b2e46082cb05b60bb445f47f7873601323fac96312a2253c4a9832d12991fce5e88e6f196d1dce5e3877317910d7600d81ba85cb0b944a488d51285044e087811317b50b5e16b8f4f06ba286416e8a208fe301bc5f183cd17b50b5e1a682d71e9d1fb612d8e9f0705179e65f85e68fcf1a2c19a47e38cb617523e6cf05180d1eee64883cd175d1d8634d82db176d07e6345901880ab01540fc8e7117351c1e1a58f0283f3164c0fc44a58dee3a8216ac893112a0b5444b41f98ec2015602a81f91ce23c145ae806b0c921f320fcc593094a33dc0fc81f5161d07e62c98ed10e0e33dc02a84a503f23c8c39386491d262d92383ccf700aa01ac32481f517b91486324839b0e7d015602a849d0e0e2e7202accf700a9078e23d838680ab12942908b0b00aa2d8c67987ba80ab14843dd8521094a2c2c02a81e31e1e08cc13b82528f77164c5ea45218a42077c25287bb10fe164c1cd47bb894a164c0fc4521894a14842c98b0e8a4301542908f0f0466078487a45218a421eec7ef859316cd1eee67985951b362db2290c4a51fbe2bf202accf706de0152252c4a50a421eea3b0ccf70ec11296252836f1772164c252836f1902064c6708c9c894b1eec252852180d63c4401e8520894b0dbc25287bb00d6127464186491da23212290cd930a4233f2252ccf709490e161c280808a433a8412c87e2894b1f9c2908f11094a07d453047e78f7601ac3f38e870c9212745c647e78a4212943dd87ed0fce3b445c747e79e2200f40358d9319fa050c0fa87e717a9) (q (ReplayFast.packedGroup 6 0x16542ae840b0c2a0c0406d835b02ee06042558a9715d22b1457783ed893e03fa0c0c0431022154c05f82f720a23d9c0a280191cb905de1ad849681b7015475184f3004e024c02188110aba11d406d890d0ade154c021881105ee3d9c00c81b504520cac191818102ee397424283ec89170b147be40db845216542a9909905ee3d9c00c801b03760f9c7558f7d0c9a141433d83050fbe036c3b5876d04a21dc223ac05504523a8c27980270126010c408855302be06d40f4802d0ade078c17b83231efa1de4691847507f6349a0afc2290b2a154c84c82f71ece006c0dd83e70ade078c0af8f7d01b6141418287768603015401f859509e624cc20586150916131c02a80270086165425281a91af60c040bd80191a750c0602a82290b2a35ec0d4856f05a615e416f8ea309e6009c049859506021234407880b10261dec34580da894b0d6c02a8497804e010c4088229213202fc02f448b8b2a131c02a803f045216544998d7b09e6102c30a819b0aba15bc24581b503520c8c36b8815091a1f6440788130c3a1f12246cea10c6604fa245c56f00aa00fc1148595126635ec279840b0c2a11c40bd88151af60f3c3f944718f4a1f641288790889308a40dd832300360b443198ea0881733ec15dc1ef04d60d7c06082ba87c70fec04783e287db3df41629050876f0fec36140bf817e015c7bf8cda866b0c1428241e387ee10a423f8f6708fa00440f142fba04e1d4217bc4290de90bc67b3872b0e760ba61208d5685cf0abc3d142e59a56342c0de42e1855e037216fc9071206227c468890500b2176419a42d59ad61d5a164c251049622ba151c87b111509e66fc90911dd21a7448741f98936123463241ed91de239c34d88d682bf002400d8a5702bd07462578a51092e31b20d8cd2b1aca06f20d5c4a3092e08445e9418d9142229207bc8b5113e07fc46840e19ce22e0a06ec6c50a8607ec66c81cf0b21036e07b89971cde2e0a06bc2110ee502862f390ab18d500fe02a8ea3007e13cc06b8027008606342ca85710ade024c09287a70142404c13a80db06ce0ce419f82e51d8a2eda06dc05509e6010c050901304ea009c7518093024a15bc2b88595005a20442a980db01ba01740708f8681bb22fc0c382c9098d028602a8ea309e6009c04981250ade15c42ca836901421f8406d805d1f0e16240e840db80aa009c0dd801b01b502861b48043004e017c0da84d1014203720c6c4f9008614ec02f417f87ce1dda09fc0431022009c725802508163a82071c6470eaa3a82070c5890225036e2ca80da81bb2edc0af817b1039036e0bd81128127010c408806d1c96024a06bc055007e13cc7518553005a16542b8856f1012024c09287a701ae27146888d37129a3a8422782e5176e21cc42f885d0b1a06c206bc03f0ade15c42ca805509e6036c2248275035a06e43f0828104fa03744a680d7031e061c750847102c5037603580490eb21a9206dc7a7007e15bc2b885950aba2534750844f05ae2edc42a884d06ae094445682b710950366395872704961cba06bc101031a217c42a88f310b9035639b873305c21d5a050c0a105be232417d88928143214442682f710bd002e0059048812701b4252403f81ae010c4088055004e16542ae894d01ba1124070900d04ea16f42fb80a10126049c092816501b6069c012803f0396036406a80e3027e05fc6af850b136504fe17a8bb7104a230444b88a7065a2252071c5890cfa420206dc05501ae009c2ca80dd129a0284049812700860384806844900be05fc0b981811155024e02180e104ea16f48068449129a009c06d81a7004a038c3d380930e3221341468387104a0d9c2c482f481c7069c02180e1201a4044224894d1022072c07181d10e060cf407340e390f21bca06dc04301c2403480885fb0892009c02f8e7901b61e9c4a8885a81b719a46b180e48143015402180e1004e154c0d781ab001e3a8402f83b505ce028406f80db0c3e3efc06240dd929a035c021881100aa009c2ca8553027e06f468580e3024e04943688ea10c3e03742638d7b11fe227c46882dd118d044e17a827881c7015401381c3003e06f40f7894d0d7618940bd8e5902260d9c37c833d01c61e9c42b4113822607b432882e883db131c6bd8ee883631a2c430413f929a00b406b8043102201542ca8ea30ae63a8409f8127024a404c37b83e70f3617e209fc59501ae25340bd8ea10ae600b4021881100aa3a8c09f81b107c2342c0e889f1051a0f9c406809283a30bd40e8417b808616241f68386827f15cc02a80d7004e00b402188110b2a3a8c02f81c100360f9c6808ea111ee17e43d3844f03f210dc26382a281c3009c0f782ab00bd035e2ca817b129a18946988ea10ae604fc688855301c2049406b80dd0c3e34f416a88fe81c304fc362894d02f63a842ca857300aa18946988f1703da342c688811301c20ba63d3885510ba1a4c43040e18b2a04fc688817b0ae625343128d3102261b1475080551e2e07b433285bd1a16154c30f80e105d2061c68986d516e50ba651184cd0ba1038607082d51756131c3fe4113976e044c42a885105d221320d9cdf3175505ee4a6855302f604940d980dd1ecd09e65db8825112e41b445341b382f604940938595027e342c3628d110a86253402a891f0aa6202413c9011036603ac005801f0386) (ReplayFast.packedGroup 6 0x16542bb844f001e133c07e820b11fa133c400811f11a630b40388499171e124c5cb400f80aa00c4013804310221b4400f85531d4638347b385951bc604b45348165084a010c40884231efa15dc227820b0aba052c47e80e1001e1b7c05481331bde057c1e7413386a6365473887dd16c22ddc5e48133130503862fc844708821fd4400815901f203820acc4a91ce2124c5e4414b884a010c40884231efa15dc227820b1a563f4c0ac8bb7100a37bc0a5815f892205767828c2482b33f4c69588fd06a620120a5c801088a234c28d82d905e6284a096c0310086204402a801f14d210d475185530af20b4c11487470cbe165427989551bc63a84352812d02b61cec39587530eae0cbc6a385d91e6e355c2c6875a825b010c08e832b08ae06d468f83870b1604b40a58789049a1e2a0a5c251049e1e62096c79d0f1a092c3d740db917a0da456783668063007c2908030807f19247e184b7159e1d2427e87370e761d5c2ca8760806300b42ca8055003e00c401f85530126036c14188f91e7d036e2a983690e8e13cc1148ea31bc6036c75088f901b1024e53886c5055e33643f7403f8062007c534855d007e0a2413d8285050e12ac5368aeb158a05640ae81fb15da07940968862807f1654018801f14d201547518553007e024c0a58e0d00d634a468d87230e761cdc35b8bf10a222fe40998c308297015400f8a69007e024c0188ea301d2378c22784cf07361fec16580fd8bee35d2074ca691d421a94694873b0e461adc2888d5917f203f43a7403f8062007c02a8ea30aa61d1c32f84f3007e1804301902710220bd40158ad115e63a745604031803e01542a980310e8e16540a580e904f60a141b340e9803e00c42ca814b00aa154c3a38d1101d216f41cd816906ce0a341ff83831ec217dc47240e98062154c00f80550e8e16540a58d1101d2024c7518de31a6e34fc750414b80aa00c4074801f14d2154c3a380930b2a05940a5828502f6196468d815e82f7052c13e801f006216543cd80550d8a0a1407485530e8e0594534855d02f616e4167839b02ed05ee02a801f01263a8c6f1815f1d421ba43978727049e1cea0a5c55d0b66015401880e9003e29a42a98747012616540b28ea302f606bc2a18d0b02960eac2118de31c0a38341ff85f901ba0e6c2208f651a09052e53484fd0aba052a0bdc055006203a400f8a690aa61d1c27e80930b2a05942ae815f0cb20e6c0b4879b02ef233446b88ef065a23b20b4c5bd050209b41ff8f610705057e02a801f1d4615746f1861302973a843a987370e760cb42b9875681d3015400f85530e8e024c2ca8ea30aee0b940168e0d0012006c0df86c51e06232a049c28f0125036e751827b054e378c750800906b900c602a84f3003e3a8c018828f050a00fe6f180da806300c402a84f3003e3a8c2ae809301b600fc6f140db87361cfc75040938aa60a4c81382411e7d00fe866877c80630154279801f1d46154c432839b07021cfc6f18f66803f0154751803f045224cc01380431022024c2ca902d003e036c268803105ce0dac19f833d02d2142c24287e2806301542ca84d1004e08a4816804310223a8c074867d02d2052c2ea83f70061052e114826f0cb60c8c1a1850a81d301542ca84d101d207bc0138229205a17ec02188111d460a5c1fd819f0296196c32685d508520f8a0a5d01121f903a602a8027045240b40218ea30f4606f4137805f018a358c1fd85c5076d035e173859511f20b9c2ca8229033606f473c8d2b1a920bf4187901101d2359c05381e6803f01544998027007e08a4049902d0bf6165402188111d46154c06d83e705ca0aec06b814b19b60a5c0af81451cba007c0e18d49061e21ba0a5c67d029605a42ea83f7213d05a62a9864d058a14120afc027045240b42fd804310223a8c2a98cdb052e051472e801f011e070c2ea81870c9a0cd209fc14520a1036e2ca87d481af09bc32d85f8816306ac06b40939266010c4088055004e00fc75184f30b2a024c06d80b109a204fc0da81ef03d2057c1b58285067e0cf417b848082bf015411480431022154c01682fb05ee15bc0f1832309160bc209fc2290aa6426417b8f67003606ec053815f061e05fa058c0db00aa24cc279803f045216541698579099a02c427b80a1027e07bc1b58339067e15bc16f413f80aa165406d84f3016213dc49980270aa604fc146827d067e0cec2c8804307ce0314032837d0301028605081d103f242b4633413f80aa00fc1148933004e42642ca84f3016213dc06d84cd00862044538836b1f4e0ac400d8ea101c63df41ee83d91269038e2e581fd136502c602a803f0452165406d84cd1266010c01380b1036a06a415b80e302ee04fc00c8d291a761c8c39d875302d21a742f38c6a82ef1934162832281c716542668d7b0ade015411481a903d206d4191848d00d61f6417487a4816315bc02a803f045224cc06d85951d4613cc013809319f602c414681771af61334021847102f6038c191417b80aa00fc11485951d4224cc0bd828d19f6009c84c80db00862044751855306820b142c88f7d06320f640c0c4cd018a24d2058c56f00aa3a8c2798027012605dc11485951af61334021844908e206b407180b107ce173449a4177804e08a413e826b08921934168900281b70154751893309e6009c049803f0452))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c06b863d11c224141b481830276217a06bc0d7193104ee06b81b281c32eac06bc3b30791007e02a803f004e003c1b7801f01c20672018c9e7137e1a3c4f2401f803e154c01f804f001e01541b780310dae16240c6813b099a02841b487ef01ad04ee36b818d10e216e42e5833f0c0640440bb81810d56414409d83eb0356067c18781b510ad067e194818311e906360d78d2b02ee06340c3832701da08445de87ab1775060601386e280630dbc007855300aa17ec1d680270362067c0d48d2b034e2a1c0188d2b075a05dc0c0818706b60c3c0e58ec5036b39c45dd80fb16e906c61b7800f00aa05dc17282f4835f0b5c56b87cd175506b646f89011772326c8508c98835702c446f87c9177106a62a981c31a9a13720cfc5531cf2379c0eb8a910b21061e10782111751007e2b88055007e009c007801f030e180c0cec3911f55061e01f801f00aa003c1b7843319f600c626680a100b2057200fc05509e600fc007836f030e180c36b8031003e13ac19f8057048204b42c280d905aa13b40da819d0d55015e013829104fe07a47bf80571c89007e1b78055001e13cc36b80310aba04b42c6818d0162083c4af801f099a2b5c0b281b505920a8a0c3c36f001e33ec0c3419d83060ca20c3c12d072220620c0c8a5114e1a2c454417d801e0e420b1c1d30fdd05766538bc51d66318a01fc00f00aa066c2a9855d0af20e5401f857702ba16242c688e911de05f42ef81af02c505f61ca88e90e7e230c2f180cd0d8a058a0aec36f001e0e540af88191a5633fc02a800f072a05720afc7b1193d00fe02a84f309de003c01f839503360dbc2a9855d02be1cfc0ac86031bc60eba0acc17f1a5613dc0ac415f89e613bc089c6a51bc639c454a403f801e0e6401f40d5993a128c651403f8226015406a800f06de00fc0af86d7067e21c42e48181045227c43fc8c4702fa32ba0c0c58d116222640ff88cc82bf00fc089805501aa003c1b7817f02be154c0c082af054e06f20c0c9ff01ba0dac3ff860513362b920bfc819025b327c7828c10807f044c2ae812d00aa044c007836f007e057e10582291032057a01fc36f001e035401f81130aa605fc0ae805482ff05ec47788ed1032235c44c819d0dc105f65df8ca319524284649417b855203720bbcca71cde2f120b4cbab1da22eba0afcca7178a373c5db4113801e0e64695805501aa003c1b7815f0dae044c10582290d4e0b2c3e8415f80aa0354007819b0aba15e40af82b309ee175c2dd82e5045234443fc907d0a2e058e47486e11162071c26988ea82bf0154695815d833615740acc8ef118623c446b861d0d1e005a089cd2b036206f42dc86c50d0500fe5258a29007e1a3c52640e991e203a46688a2a81ab0dbc007803f01aa0e54089814b8e7e2064099c4eb0b09044e06a800f072a1574089812d8dae05dc0b2878e82270dbc007803f01aa0bd2074ca4514861a2c52040e195ba2b7c1e68ae081ab15c402a84f30c2a0a6427b8d2b001e0e541b7855d01aa23bc46b88c30f1e0b4c19185e102ca1b5c62c88f081ab23bc46b8721003d00fe64f8ca7079a32b2018cd2b09ee00c4191801e806334ac27b82d6803f1eec5d5400f8b26157400f8a69001e1924035803f0cbe00c42558a97158a087c0698baa8063007c00786490062015401f864b0cb20064210804310223a8c2a985d51d56112c0f1403f803e003c324806b00aa29a421a819b0aba00fc12e827b050a0a1c2df84ab152e2b1410f82410c322bb43de87b90f5a183406985d90c1e09a201fc595003e003c324806b00aa00fc3ab855301c21b3439d87530d32176415080d50ebe1adc7828c0081ab10d40cd855d05a608a43a382690e561ccc12881b50e4d00fe00f8055001e00c40218a69202616545678fc306ce00fa007c0550062009c00f8a690aba003c1448285050e12ac3208e4b15d62b1455b821f02c60904100400f8062010c4088055004e007c7518553001e035432c865f1c1a006c2b785731a6e070a06ac00f01aa1654070c0310086204402a801f1d46154c2bc836905a608a43a384f312aa378c750801b1f4e1d5c3a9872b06d6359c2ec83390eb61f9c39b40d58b2a015401880270086204400f800f0aa60384750801901d234b48098cff06ce41f4146833f067a03544b58d5f00be432408981af0265044e17187a9175e2edc232868b0ead0356021901306ce0cfc67f8d2d08aa1144429900101a903a601382290e8e04741ad845708aa02fc0be805f218a02cc82840e1801e00c4021881100aa009c00f8ea30aa610942118de31efa1d1c2bb8cff01c225ac2208f4700bd038602a801f0062003c0218811084a108c7be802719fe154c3a3901306ce0a341ff833d20fa13ac368845f01c2057465c40e192e6016425482351829003e01880e100aa003c00d812d004e15bc2b981c3037e0aa480640e18b2a003c1d5812d00aa154c07480e10aee044c0d7814b176e1cec3ab82ed0e65052e02a86cd0fbe37ec099c0d511f9044e02a801f006204b400783ab01d2038400d8043004e070402f899d1cc2115a07ecfbb08a103a6074801e81c3003c096857100aa13cc309801b0062010c00f8a6901c206d407e82d71ade2eda07eccd702250386809802704c9003e09680310086204402a801f14d23a8c2a98e0d1ece10942118de31efa) (q (ReplayFast.packedGroup 6 0x10cc15786b2811f003c2ae836f002a004400f856f00aa016403585530d4a13ac170807b8ae606f41888796803f01642ae836f001e00540088055003e01ec013856f014207a42b980b1062206a4301808f09d902c62b98f390d561c3469881a8811f009c32d864d06220d6c1d2808e814315bc0138573016501ee1b7800f003e157400a801100b20b0402a8553072a23b439f856f11d201ec43f82af1a22150c36280dd0cb6193466c862720c610da03dc525193a3c14607401f8aba0dbc0078015002201642b9801f030e05dc0b481ad113e357c06b83cf109a04545dc401f8aba0dbc00780150022015402c807b004e007c2b9831103860e44539878f030a1e1a03dc2c10aba00541ca88ed0ade23a403d86e1055e150c3628cd911d6147c06a407b8a4a1f1c64e405980b215741b7800f002a004403d865f0c92061c1c885730f3d01ee02c801f0aba0dbc007801500220154050802700f601ac743803d016208fc07b812502aa41447898a951d662b32092c5730f2e06f473c8651063a075c053893a81ef2efc108813a80f7003c1c8855d06de003c00a801100aa007c02c80a1004e15cc05987c10aa6235c476807b025902ce2a981bd037e17c4543801b032e1b4c1d340a180b2007c2ae836f001e005400880550aa60e54050806b016203542b986d3075e10a405985430d8a038407485d520c6143c3e989811e2e33f2074c5730b76196c68e81871396273c28f89cc81c30a0c14981fa81b31754831850f0fa6260478b8ede81ab327465780d5079d02c66a787c10bca1e8c358866481430e5446b812d0ae602cc03d87c111d901ee39f869d0d26239c32788f080b315741b7800f002a00442b9836f001e01642ae80150022197c07440598aba0dbc0078015002215cc050855d06de003c00a805500f6016421984cc80b3028406c855d06de003c00a801102be01642ae836f001e005400887c104f101ee2ae836f001e0054008815f01b21f043628f03098e0e5407080b100f502861b7800f014203a60c3815f02d20d4c44b40a186de003c2ae8015002203643e080e9060e049426680a102ba09e42c680f6824b15741b7800f002a0044074831d02ee131c2ae836f001e005400880d90f8209e4383818a81d3131c007805506de157400a801101b203a4013801f0386065c00d855d06de003c00a80110c9a196c092407b948201ec51341258aba0dbc00780150aa62a1c1d785d507b23fe2074c7c1072a1b1478188ed11ae23c43498c9f167a1abc60840e1872a27244e7869d1379036602a800f0aba0dbc00a80110ae6007c0c080b3872a21fc07088d680b33c0c1a5803f8692021200fc55d06de003c00a856f002100562558ada802316540be836f001e01542a980b300b2007c01f857704520da474380e9025a060c00780550166016401f8027203a004400a8f61076a019a059c05500b200fc00f80b3007a3a1c3a8823f05060daa059c059007e007c00785530ae202cc54381250f0a058c06c41258022015427984ef004e003c2a9901d03d2074c6a687450b2219f40474113807a3a1c11f836905ce0daa02cc03f003e003c02a836f0aa633fc1cc865100b215dc10582291a220da40ce90090e7e044c327817e80b3007c02c806b0c92003c0ac8054822723bc47388ed0d2e04b2074c7f909ee1a9c15985bb20fa2a2a02cc00f072a016201fc595003e044c0358649007e3a1c02a8125001e0dbc352876509a20e440ae813301d1044e0be8112811f023c2ea413b977e31846ee8ca2824b003c1c8801f001e01541b780590ae21d44300860315ce206c54a40b380aa13cc277801f001e0dbc2a983af0ab210a409d82f6811f07bc0f49051199e2ec466d83f9011e02ca01fc00f0732007c0a5806b0c92003c1b7803f02ba235c1ab81b718bd00fe1b7800f00aa007c0a5806b0c920634092817b0452194435886c51bee00fa0bdc01f02921b142a990112052066c0bd82a90b1a264a0cdc0551e2e3bba092c01f029606340cd865100aa08a435882cf00d61924007836f007f049401f87a712ae259c16d895a833b08cc3e987d113362efc0698c3a83370154007836f037a379c6958cfd0fa616344cd8bbf103632ba0c6c055003e052c0358649001e05661b7875115ba3c4c6cd8ae68297003c1cc8113801e007c1b7855311ae23bc39f812d075e07b4347846f11e10386128889880b30154007801f03360dbc2ae84ef09e6056421b873f0b0900fe5d48e6f1921007e2ca801f00aa044c02c8795007e00f4114800f06de057c67e8d990b1a03841c28e85202618041b382f481c300f40408d9900d6009c1408295014a02b40d28e4480b30154089822906de003c0af814b06d200fc070818d00b20e4467f88ef0d2e23b20c6c185072233fc03381838d56206202cc0591a560acc2d8866e8297044c1b78055001e08a407083530722235a099cd2b0722342c6808af08227007c007805506de154c2bb84ef09e6044c1b7800f025a060c2a98577138a003c1c8814a80b31d2409980588307154c1b7800f003e01542bb812d09e613bc67d82f50c06378c6b7858482772acc7828adc803f00fc02a801f045204ec219836906de003c0af8055007e04ec21980a1099a00f467e81830b1a20520c1c055004e003c300819c8277015400f8229001e0dbc0af81ad01c2) (ReplayFast.packedGroup 6 0xb43448d9d080a19dc12d88f105320d8c46b83310ce61c6c6978359044a3c240388b66836f0f140d38eff00a204e40bb81b71b2a16645b641b79b0a04e20bbcd8516d500ae77f81a7078a0144385813902ee1274605802b1b2a1664610402b98360e6c73284e303ca00ac82385268273069c1e2805102723b446114139834e0f140288b691dfe309c0db813901763a420dbc3c500a236246ca8c28834f0f1400481a71dfe2c4c10883c500123bfc0d38071162506be7378b12834f069c738870b078a002477f8bc2834f069c77f8e71078a00247108b6a834f069c77f8e71078a002438441a7835e069c77f8e71078a3f0c0048049217e2e520d8c35102e1069e7388eff078a00245da83c500123bfc73881af1dc63b445ca81a717c106be77f8e71078a00241cf41ad95fe2c4c11d904481f32c9407c8afe834f069c19241ab878a007a0d4cecf0709069e03586d300123c3c1a48681048607642cf83ca833f0024028419d9f962f0a0cdc0ed1d95065e1f38a38831b3ae45ee4189823a3fba069c0d3165106163068a0c83070a448294181828238aa0b4c66d17d1058e068838682c3207c1ff842f01c905760a88d3c822b18c408a413b86420aac0c7413997ee00245fa411797fa00245ff41158c660eba046c0e701ca0b0c046816080830a4c02040cf83e639e204cc56d075d000e73880031d0e01440048735000601440048e871ce22f245e7815d0b3e0dc45e840039ce2026406780030ba605a2001c0cf1ce20264001802d009e007c08a81170b523c1409d8740822b033c7388099022a0c7c1e44115805a013c00480351e0a1d047848b66819f02640ae85d3022a39c40018b611772033c7e1876e819f39c45dc82d302ca033c5e6411582ba39c40018b6101322eac2e98bb902c62f3c08a8e3117921cb409c4115800639c45b0815d175602642e98163048a083c0f98235086a059411785ab130e1a2426189a5022a268c22d85390a7a12c44d389a90dde1c042ed4163801216645e683df17a1057673880030132007c5e5815d1756060408bc009022d05762618bcb1d6e2f340048653179e3fec09cd03716ed045608a8bc8822f194c261802d04523f0c7bc84fb1ea239ac212842320221afc3008f7c8133045c00180991ce204e40ae8163013204e40ae81831f4a2daa0c1c099027205740c1820d046a06147d2838d048a1c247e1822b1345061604c813902ba060c11a820d071a091411689a283071f2c0b1ceff1749057e7d28be682bb0024788871d1e0a2d9c7738b688133010c0168e8700a23c3c04c8d3d00123b3c00f80d10986194c1c383ff04b20f5c22841179ce2045c743805100121cd45cd8fa5179d04e65b08b9b041a07ac5e680091c7e2f3a08bce7102d22e6c0f58fa5179a00245e74113846a044a001c13900a200247438003022e40941e44139822e000c0b18003022e04e47828eff183d04e608b800300123c146c286fe822f12740014035842638da001c003006a1a2474387d4806b39c45b08035001208d4122811387ce22ca01ace7116c2000c344801f0b563c440ae401f8b5e00242d64003805a000c00f80511d0e02642cf84c7197235ec64f8cb717a20fcc2348dcb082204a44108bab016a045c0c4401f800639c45e88bc70b3e2f342cc8b6102ca007c5dc815f019d007e5e785492072174c5cd40038006014401e8e87001239c45e38bcb17922f3c24483bf0832007c5cd81e109ce170c2938bb909fe34f47cd8386803f3a1c5e48bcb007a009c0898391203a2ee403081e9003d000e0b28e7117a22f1c5b08183030a16a45e7823507860f9c1078bab0caa09145048eb90aa2182c719861d0aa233b403e8003006a04e410441858012084c5e641839ce22f2c0c18b6109ca2f3a0c1c00903033adc5e6417f89ce1f6a0bec35301ad05ee6808e7b1a1633ec7ac40cf8a9608d41de8f531c620fd41d18e271e6a1884067813882ef127460f41698e161f0a0b1cf0516c505868288e7882bf2f3c7238bcc82bb32ac5dc4159822e062a09bc4bd0842050479480ab08fd04d62338137026a0fc40f84099807a0e348138098829f33dc645414b8fd62f5209dceb716cd04b6098812c826707cc3a1412d878238a2092ce21161104567188bb882273b4c69e41099c82362c231807c81f73afc87140f783ca094a074c1611ac503860288b6481bb040c0838bd881b739c45ec80fb170103661ab80d7846e084412a40d5a20219fc31683ae816702cc06a80b31ce2002439840b386e23b4400480b281ab39c45e440b39ce22f3a058c24f1109028603683ae8013164c0044093a04e053a047c10918b901ee67d82e480b30c546d5405589de155200fc579147500560168ef080233cbc4ec400f8be6440a004c5950aba0dbc00780150022007c32f805900aa01ec32480090036036c324855d06de003c00a80110cbe15d41c881870f3d01ee2ae836f001e0054008801f0c960164438815f0722003c2ae836f002a00442b9865f030e15741b7800f002a004416085530f3e273c4e884430d22272200fc0590aba0dbc00780150022015400f808f0ade044c02a855d06de003c00a8011003e01ac047856f00b20b042a9839501aa15cc03d86a50d6203842a186c5012603a421480d8811f01542ae836f001e00540088059003e01ac2b7808f00f6))) (q (ReplayFast.packedGroup 6 0x9142d18e1f162a08e4867407d804215e403e8afd017a04245b281331c162d7c1c485a50e7e2db406a8f8c8267371c5b3410995fa059405e84b31b8e2d9c2d28b6d06ae12b446d883f14e2430a03ec02100fa02867109105161901f671783c31622152411c857f00fa19ac0948fa0804307fc2d081ff0042009c2bc810921063e2409985070b4a0fbc5b684ad04022d9436a83bf1d6a172c2118b590ab60282100c02103fe04242d28b6d095a0d5c7c4850721062da45428a8102ca15e425983f7048a08dc10987b713f22694314836906263b22084c02116be1b0401081ff071e15e425985a516da12b4122823713f900860ff85a103fe04247c48507004e04cc841838f02ca15e411c80210daa172c21182450ab60ebc0368d290641008627f802104720f0c31485470af904260ff838f0211072e25f865c8213072c6d88108839708e40b285790966169466f8bc506ae12b451381cb13f907fe0138579040207fc1c58245046e1ecc18241ff83fe2d9a100c02702ca15e410090831f120db4122831f06fe01b4694823906431dfc0988326863f0e2c7b7420184020c8218ec3570c1a19b434f4201840215e425982450b4636c45df8bc504720d5c256860d13f227f467f8f84840315e418e8200804315e401082390f6508061008e5b21d904265e0810917790c660f18319063e387c7d28b02864f04ac5bd43238c5e1af218cc01d03c60c7c18c85a106463e2427f8fa504720f0c1338ba286470c641c78f6f064336c48828bbc86330c6418fcfa516b90c6618c857904723e940b28b991f120e2c05c8ecd16e201b42138f67218e163c82a8928863b0e2c1e984bf0b4d0c6672d86ca862312cc4d84307a1ca294a182d0831f120e2c7c58f6f06fd0c0672d8be4841b07c45d0401d83c6087c16e820d043e00742e98db104f50b7671782d8841b097410f820d1c7d007610f857903d20b7411c8165004e096c05c8ecd059e09144588833116601747d7801d10ee22e48208523018a3b7445b827f09ad00760b282e306a2041442788af003a335216ec16505b20e6c74d4203817200160828dc5013a001410182dd041107a67d2825c83c701fc2bc83e7048a08dc45941878b422f5a092ce2f161501fe0c3807f024906ce2598e090d5226c208cce09136217bc68f8118824b0b5409281898b422e4a092cb5b024a06247178b00831315241e182d51f1213fc11c857c824b2e246d88b5a82130f0c084407f830e01fc092411983c611fa04bca5d17d901fe0c48579044e01fc0f48b5f01761c941138421023216942d08f45028a06cc076809683d338bc03fc22715fa08e40f48227160e00dc2d0807f1621091e08e865f210d089e1c48db4836713048438247044e062a015c02b03650bee0158de885e300ac53542ed805640aa174c02b14d90b9e0158cba85cb00ac53742e380562eaa170c02b152d0b7e0158bce85b700ac5e642d980562c2216ac02b17150b3e0158b76859700ac5e842c980562d02162c02b18d10b060158bc6857700ac65a42b7805632ca155c02b17910a8e0158cb8853300ac59f429780562d0a14ac02b18d50a3e0158c64851300ac5f94285805630fa141c02b164d09ee0158bb884eb00ac5a2426d80562cba134c02b18a909960158c8684bb00ac5cd425b80562f2a12ac02b153109360158bfa849700ac609423f80562c6a10fc02b16c107b60158c1683d32c1c7188b0c824b00ac5b081870312049208cc4b7084204647c0814120b9062649f8002830f061c0c48b631c422c2a0d6c245116506260c381ed03120e2c86f41898312061e0f6818716b606b47108b00835b2d6c5c88579047236c45c48f890716079c5c982450b462e5c29781ac83cf3adc5c841ad8c1a280a0c3c1ed030e06b45b38e2f161d06b60d68dbf15f906b602981e91622299c11c84c103ce2bfc0d68fc31d122c320f4c3c30a92138c72a8225160a042408e81e91619061e0f6818716ce3fc4100cdb1177d061e0f68ff1030e07fe5af81fd8a02075a0c3cff1098215e472d823903fe061c5de8245116a168c0fe41ff87862f042a484e31caa325408e81e902122ef20fec493178907e672d8bc083e3396c5cc41ed80562e2c0158b61179600ac0018053161107a67b88d6c835b15e458280f9041e06b20f3c06d084e00547fd407f878601fc37d81290cd63a920f1c24708f9069e27381e10a4d061e5df857908423f0c2d18245034e061c5e280270c1a05ec3dc80991351075e1dd90328383396c73f8b6483132d8c0e08bd4828b12cc2108fa108fa05146ad8da5031226bc75641d39d5e2f6a0dbc3e7146d00ae7388eff1b460f140158003036e00245ca41d1a04e2a520e5c8f904fe3fda04dc09b170106de73881b6838f38c45e041c19cb62eea0dbcda3078a14b401583c50005060618280ea826f04dc7948141030218bc0558482834f069c5af41ab9f4a320a0d3cba9042a2e620bbc42d075d04e62c783ae822f0db45298515038206fc13f85f7045209d2015cf05034e00ac1e280e180a22c7c6c28afc809b18dc195402b8d5e069c1e28051005601346d18d8516b501361e28eff034e01440158da3022d00ae0d3813900560f146c28ed101c100ae09c81a7078a0144385802b1b0a2d7a015c02b1dfe069c1e28051027205dc567845b02ca06dc1cd81ab009a) (q (ReplayFast.packedGroup 6 0x246c49289270bb204bc3ba431981e2314a180c30100f235e40b6c07f1fc104ae03f830501722e04095816c860f04ac0988c4c860b040c0778b8086030b7403c807f00ee02e4180835703962fbc081811b105641040e080c5109e0ad4467430180f202e403b8837038243420d8c2e3021b043425080b9036108ee1a8823a85cf0b9c6c282de85bb01e415ec07f1af20b7a091c0351b750406091810110a90ae610e822516090ade1a8863f021a25144a49067128d0a162cd83971edd09a675b8b7c847708bc01a8896842f132441f849509420ada0f1ce09141e0c42096c4b30842370c7d04079825a0f9c05c8fd71af204b403c8f1107ce078c0ffc38f11c901e66bc812d03fe09a405c8ecd042e2f546c78be50942417c21d8dc5082218e41ce83a100020fbc5f484b900f1085e05c8eb717ae2dfc2508769085a10445f683ef042d07fe0ff8bd51d5e2f720ffc1ff017210542ce81d383a62f8a0ffc2c11d5e0aaa096c12d018608ec2cd8d7903fd08ee05c8d7910720e6c2ce80ab095a2c540298be8825b04b4788859b1af2078e655827a825b35e4096823b050a08d415c838b1f12078c2868f1d0f6618a215ccb4b177d0a162598ecd050a0e2c7c4908307f60fdc0f1859d146616243148b831f421fa415c8d691a0d0a1675b8b4b178108ee05c825b05b6138c20a82cb080a12d46ce867707de104c304823b0d7e0ccc41d87bf108108ee31b86570ace0894171412d825a030c14282bd017220ec70f8e3102de040c583823b05b10a1605c883b0f7e210414282bd9af2388458642859c3e05bc0818b1109c6296a096c285025a0b740b782bd020603bc1f783f321062dd216ececd16f6361462542bd892a41a2096c2bd1e2204b41808d8519562ef215ec285057a0b74180cd7917bd0b766c282c79d6e2f7215ec07702de03b40818161217a38c487641618716420c878881f1d8e0582142c2bd1e220a1215ec2bd1c6235e413d42bd9af20aaa142cd7904d30b6c75b825a84cb01fc710829684c3387c58942499c622f0a11dc3890a1108e65de87811789085e25c8e52842b18a40f1c5831f1106b6078828480ff01fc03b81e3086a0f9c11d857900ee06b20e3c1c7116a083625c86b680ff01dc03f84351af200720e3c8b5115e12e41b4407f847201fc2bc807707ce02e40e3420181863d5a0fcc43507ce071e45981c11075070e083816e83834154124828d0e2906fe1f38f56826b0f9c41d40ab90720f4441f407f80fe39bc0fc407f9c4204d40df81f9086a01fc05580770af20f9c0e08489038608e41228a0706e209a20e1c1f9091210d403b83e7037e02ac2bc8197048a08ec3da8a07098a0354132866d141507062bc8b0d032e16845de81c117b904d60b28077026906fe710800305b1068e05d900e80ff07e405581c300fe3ae47178b4c80ff07e4737807e832f009c2e981a280ff070c0b2807700fe02ac5ef81970ba6071a0cbc1c30156059403b807f004e065c2bc81a3037d07e60b2807703c739c40f141c39b0a070c0fc854901563f147178b0c8387059403b807f032e02ac01381f903860e3c21a90de838715242bc81a31f8a36140e141f982ca01dc6c281e283872ef472d8bdc83470e2c02190831f123e4c1838060832f000c73882dc815701dc055413b86be04ea0bdc02702f505fe1dc8ed48283165c00440ab9ce215e400e8435047202ac16e84bb028238bc12283e7140e169424f8b148283007405582dd097608e421a85791c5e2c3c1228eb716220f9c503849f063102ae00184bb126e064c00184bb003a15e41228197028210b470c817f090202ac7d686752165061624f8184832f000c25d8239086a0f9c0cb8a07093e168c5e28e5b17d1065e0cb81a3037f07e45f241a38786390a0cbcb7d1cb62dd20c9c305000506260df8e6d038505fe0a0842d042905a621882c6826b39c403f8b85026a064c7608188826b39c40c9807f170a2e4472d8b89026a33cc5804135863a2e4203fc19300fe065c73881351f4a08e45cf8e2f160616944f4820104c23e2209ac301026a39bc67b8db1057904d611c801d041a3b0410b8419091238c409a8be5177e3e2427f85a302d2160209ac3c303c2139c0d183a3034e05fc2a6854f0bfe140c2bd813508d5085e5ee8217063b3e2427f81a6841b08e45cf8419063a08347c484ff0b4627a42c0431d878639045d141978326065c18e8e711c5e2c0c76085a116210c7625d8936832f064c03f8197060339c41808e931d822c3c588817f0c1a0c662d18b1486032e840298b02832f39c40cb42bd87ce320c0f8c38b11c9065e00e81f10976065c1e9838b0b460af45df8be91ea6127c27483ef1c322df215ec9790579065e0f880cb1d8235c41808bc10716065a0f8cba103e20c161c58f98857b396c5e24269898a2c52132ce311789085e72d8bbc842b3864191848084130e2c87442019c622e620c9c19304d2085c16a41ff9c420b620c9c07f032633dc73782648327007412e83c30476154410a8eb90326082471982e305560af453182ce80ff10d4738807e824b3fc400140a186760d9203ec22519e9007600e8b63047615e46d88bbb024a0b041c58d3480433e8c5e9401d83c6007418c802100fa02840ff85a116cd07fe57e8109817a371a050c02100fa04240504133892a0c72084c5790966) (ReplayFast.packedGroup 6 0xb8c111802b00e901b611b80f6806f01247978f0f1a7a375c12c8f1a801f13c4067400d9bfa2eda002ce21001a01fc03b8005035e39bc036800f001a01fc01b8f890b422e9427f81a717cd001603b800d00fe06bc002806d001a022c7378037886a01b4006800500fe00da045c193032d01de04583e7001a01dc12282c28117023c006807f01162ccc67b8b12811739c4006807f174a022c5da809b000a00340368ff1098204dc08c408b800a01b47f8808a811f003403f808f1ce22f62047ce71011d044e260865f0452219408e86ed210e267c2f4408f80da0014007800d00fe01dc5898ff10b422f9c122823501162ed408c85a30e0a2fbc0bd8b810c1a0afc3dc810d13e9022e00780051f860462036c06d001a099203ec5cb00a7173c2ad8476801f003c0928052801f014c0988005011e3fc4006807f001e32c47188b4b1991014e006807f17d6003e830800e806f2f0c7188be1097600da007c00f011e04ac006807f00a6056c006800500fe01f47f88145196101f603f800d025d014e6c2800f8256003403f80531786003c7188be1006f003403f8bd9006e0ef40028f5307de38645c080db13b9003e006807f00a62f0c01b813f011e01fc006805317862fac0958005011610844d88ead1ede0474007838f00fa2f9c2a384e30e9a0eba045c07f001a04d2029c00d00fe2fac047812b000a05845ec811303262c4c0298be7071216945f786390115044e006807f0256023c0b08bd917c212240b68b130226014c2d28be682db0e2c0db416180fe00340028ff10e79056e7378cc4828b0034002807f1ff62d2c6298461199104fe0348b12826b38c45f0413180fe00346c2812f9c422d5208cc00d023104ae006800500fe0b9c25d807f001a001417384c50982044c092ce6f00fe00346c28cc482272f645f58be10f022fba006c14100190436837844f075d0376442888b080e103444088831ffe20ba065c0030531022e24f8a42801b3884738800d01162c440f58b02811739c4047859b0116023c5d18be51ae207842ce8bed1a8614a2045c005011e022c06e84bb0b3a166c06540e78c7236da065cd71019604344a0822d077a00dc1bc89df080e27547e989ea81bb023c002808b0b36039a045cff11e220822006ce71001a2c44002808f046a022c2cd8bc1006e0ef40028be501ba2f5c7188bdf0976167479a837917da05ec09483ef1356061206ecbe5178200142ce8bed02f618347188bdf028a10842c687b90b09022e092838b1f120f9c2c589fa801b023c0068eb70037166c587400d811e009c045822f00360f9c06e838f03e600347f990a30dc903761178005006a271c1c580e7021a12ec2ce83bd006e0de44e9817b080e275a00dc08b045e009c002808f1fe2166c2ce80e7006a0514210858500361e843df81888117023c06e83e703fe0f9c00281f121de039c25d859d02f604341de803706f20fbc70c86fd04d2022c375410d9d6e2efa06ec005011e3fc42cd859d01ba039c301814481bb0014047802d0b3a04742cd8ff101ba1efc073814508422b3c6b681e30b0a1b6409f882281cf3adc5ee8e31177d037600280b189824184376408f9c42001404780031b0a0b22047c2d900db000c002400b81762cb2002c07f000a002c1e3402180da109c1d7400b8282002c2cd8e71000a079c5c9400b800a00241628d8505a90016002800b01da0084037816c8017002c0108005011e02c403c84210b46039a058c005004201dc0ad807f060e0c14424408f80fe06b416f4079814e3f7202ec0a7025d00860a0800a800b00840028d7902190016010800500fe0374037807f004200145ec80b900ee08d40fc400580ba109c03683af0a8e02e411a800480bb0084005807f057a017425990b11af22ed202ecd7900420af403f8077176a046408d81608043002c2a9806d075e00840618427037d0086005855300da0ebc21384170ca240f40108d7917a500861f3800b001205bc08181f10041002e03c800b0162017403f808f1ce5017602e8079021b01fc13040b19af2017400582dd00f201fc5898bb5017a0d447618be1096602c42568bef0b4a371c5f340b191b6374c41f405d80f2002c02e8d7900fe2ed41a8812a80bb002c02e80b11446049c05c8248816301fc005807905ba01740588d7900da05dc2a380b9021a12b45f785a500f904365f58bb5044a12cc12f40b180f201fc0588d7917d502c6005807900fe02c424a8baf1bbe2f82058cd79001601e403f8f5b1769017602e84a1086a002c16e8803020e049c0588859041a2152058c1c3021a2eba02ec00b00f201fc401805d192e049c511835110a9017616e806d001601e403f805d016205dc7b78547071e35e403e40e99baa2eca03ecbeb176a01f45f340b1892a200c11d8bae80bb002c401807700f2070416e80e90966071c7b788db00ba02c2074c00b05ba01dc074811302623d6c5d7411390da12fc35b87828017002c05c8135001601e403b81c102250b0e11a88b284930f9c48b412f82423f7208cc07f04922f82005c00b00f201fc08c831917d5046603c800b06020d346c2812a80170c0416e807900fe109c08d81cb14e2425485381190172002a08cc1cb0236109c073c4b30231002e538811b084e10d416980770d0a221c0738d0305860bfc18182fd06d60abc00589411246)))) (q (q (ReplayFast.packedGroup 6 0x27e1a480cc810f1b3c1688343010d022e0d48cfc80973bf401f868680873e9459a403b8092058a01cc041169100760358000800b16847914001800a060402181770072056c0008fb102e1000601d816f003a064c002818100020514092838f0b4a05b424f804b035a12ec0db404b803a064c09285a502da00e40ad8639007605bc1c7804302ee0d5c1228213046e268c5028f7513ed00ee00e8193000a06040008145008605dc01c815b024a00cc83d81891bfe06b425d804302ee00140c083bb125d001601d804b07de0494002816f011616940b640058ba60012045c01d0326127c832404b824a0e240218177003a064c01c815b000a04640b083830026012c045816d0c72027c0a2849f0aca10e4105841d0ac210fc0c484e101da21ac6f381530389027e00e819300863ae40bb408b8b4a0492021c1250b3600ee0b8803b007300e40a081768073049401c85a302d900e600e8193007205bc04f81a302e100e62bc8005024a009c01c81810716420c0218197011635da01cc09f02e20dd42808038813f1684092403983ae060200ec435007200740b88141007502367e987131d5900760928435003a166c0bb4005824a00142d0815b03d604d2002c005026900ee75b815a807300740bb400583ea05c2000c12b000a0fcc1dc848908323ed41bb817f08ce103c2088439000200e401d83370c3a17641528fcf07aa1b7426a85b480cb35e40dd80cf01ca003c0d882e302ca0b7c05c805101ee027c13d8065011207f44ae825b0b3e0b2a032c2e1019e095401e8427023607f47d2825b04ba07cc2788027045201943d18d630119027e07b81bb019e0144072800f007a040c0d882e31f0e3d941eb810b084e42c44f98087013e40d207bc1bb019e014407282e104aa003c035803d020606c417181bf04ba03dc085838d013a08a40138427023642c40108557022e0e1c1eb90c513e6023208bc36d022e295401240f78376033c02881b105c606fc12e822901ca003c32f82df020609ec1c883bb1c2a167c278826f059640442a882371a3e387430582ab0cd610f407b41bf81ca3e9416f40e581ca06ea0ccc293033106ee6bc82d8836306c46f082d88143028483c41b1819e01441078d9100120b7c2a88237040506be03586288207033c0cf8102800b001454141ad800a2d6a0d5c005163d069e0028b20832700145b14189800a2d620c2c005162d06060028b5e82f7001458c4177800a2daa0b8c00516cd05be0028afc82db00145b64161800a2a120adc00516d105160028b64827f001458e4137800a309209ac00516b904c60028b22825f001411f412b800a29fa092c005043d04660028a80820739c4067805105be000c16a800f046e1544081810b9d9a0b3a081cff504060b8a07bc2cf00063b3416a40e5833e033a007c005001d038610982da81bf08bc4be4089811203bc73882ce819f001410f80cf000a000c126821f01be378417140df800a000c10f824d01be03c414440df800a000c10f80050236093405c81031056410482a80c5214e09f415a88551096093c120884e819f092c00780091c7607b204cc00501c2015e0028009001d01561e88a3e8083033c02a805701be00f404c80270aba15e46d48d991d9e090c035803d1b3236a4149827f0c46261402f80c51e4a01042e585cf07c21ae206fc0050132009c06f8c1b000a08dc125825303fa07747c98c0a81bf0014125838f046e15e469a40999d8236145ce4055819e015c072805501323e94644409981ee015415d8cc1004e0e4c1c581fd194901560028579001e03dc01e85791b5226146cc8ecf048607647c480550132228c3658501035502662b885791b5200f46cc824303b23e2413f89850b461b2c0d5850111122424292879b121501566d481d903aa00f46c9806b004e0154012810b0132037c3aa410b804e0a1c14981bb0bf615a42fa83af0dee1d5207bc005183a001412585790b4630841228fa5180a03dc1148c0902fa2d8a07bc2371121039600280e50496168460e40e581ca033c2d08205191233dc5eb40e5800a15e400740cf9ce22c2a05fc3890321015e02b80cf017e0944072857904220b046d485a117aa09dc013839307162eec66e8501130a2222072c00501c9015e00280cf00ae03961088b6280af015c05fc2110c2d015e1088579130a00f410582c11b322a746d48d93153602fc43e8277004e015c1a3805e817f00f42bc85a11b522a6c54e8d9917aa07845ce802700be3e4c5dd8cdd0a02237405f82b10b4619c2067c2111615026e04d83ae813b173c2dd84ef12e9026e2a2809108f900362ae8165086a199c1b486b71c1e0032049c5cb08560244351847c812310ac31583ae8033098c00c80910dee042a03fc7f920f1003e007824b1cde087a015c0bd042d005e03a827a801f00ac007828f1af20b02007c02b00a239bc044807f01260b7c76682cf0172041c250855d01360544216800f04b607d46ed905f0ed2027420d801702e1003e76682cf1f4a0974114800f1c2a0604072409b9c9a0aaa049cfd505b1023e18486c70241022673882d480ff06c416a82e305da37d203bc233012500ae0158e71058100ae015805080eb3f2c155402b805639bc03a82df00060b6411480bb1b420b3c75c82ab1fce26ec044407583d20b7a015c0750056000c16682d880eb) (q (ReplayFast.packedGroup 6 0x84c0068b0d015e12fc80a810b092a006c4e9405380862bfc5828009045e2c44109800d161a2c2c20c80530216049c24782b680a70024588800d161a02bc09e8d3d160e0ee4720859d1625010e582800d1b7a2c3200ec10b0036030c05c84951261006e73882d900362c4c0068b0d003a010c5838fc907e639fc58785a5162a035433680551569010e00d8b13001a2c341df80091622152453280011d762bfc02185dd1eca13fc1eb83ff04ce0a04148807680870b6400083e700122c440068b0d00362c4c2a48ebb15fe40540858389161e33d409982b903962c5200dce7100122c4400d8b0f09c6055a00dc59b05b10036008810b00ca010c0398001001a2c2c0d7854700a6084c67a801a80a70044085806500e6003458580431626084c0298ead0c6e1592029c07300120004008810b00ca003458581af01321084259801d013a11f404d867500a60fa204ec00900e600040068b0b035e347c04cc5b921510036008810b094201cc08380010086027458a800d06ae18e405980cf1c0e0262067c073008600440858001019e383c18586c70131033e021863906260c5c10988a68167216446d83171209027604e801102161694032409d80e60004008810b0942041c21a806501662c5425c859d02320272059c07300862c3c008810b0c1a1a8204ec121018602e448c409980e60044085806509722c5402180f515fd01ce021821d002201cc08540438022042c0048d79162100c64f18713006100e608a82d0801300240858043028200e47388099020e00041f380c30172245c80b81208133010c004810b028200e404c8eb316250266021814100723ae402180090216050401c8eb31619010e004810b0132010c1ab816c808700240858065028202642d0809d1ce22c5458780cf0c1a02cc1b48b0501a615b4021802101e6054a069c07b138102ce58a8b0f0c1a0024114807b0165033e004810b00ca39c42d08b0f01322c540a0809d041601ec30680b38216019406184ad01720ec204ec0090216035c5818b3501b22cca04cc0090216168c03240098166002414b8551013a0b64171821b0022032c04c80cf202a0a0c08782fb083e081a059c1410166004409f81a701a604c426285511d7200e43298ffb1d760612069c0b3034e05bc04e817d02f502ce2d1806b0022050406a80b316262c540818b0c8167050405980391b6a16848178cfd046640542d1806b0022035404e80d31c022ce40818bb681a7027400880d3175d02ce2d1809d002210d40598b371c9a2ebc5a8863d1cad02ce58a8b0d0f262c1204ec09d00220a6406b8b31027e044c5a38b0d0222168c09b849f09d210ec5948417027a05a4075409d802202742d180b3048e0ea42118425028219fc07888650e8e04d47be40f1813a05042d180d7166a0dc459940b3828202cc738815c816702742d18b571d7200e204ec0d701320b94174826d0cbe0474114809d01663a047a48de30be64042059c011016603c206bcfa5028239c458940af9ce20b62021c1410ada010c06b810b0202069c5a7806b09360ebc0b883d1015e109c26541018282010c06b8fed161a19b400e80d511c63ea443040d796ae035c58a40438ada0504008810b0c3e05dc0988b57035e058c021810082ef00442b68573028216840bb8421035e023418883af034e3ea411b8d3882ef0044085856d0c3e02bc1e881410072129c008817191b63ea442c41078022041c085416d9ce22c520b1c16506d2010e114804282bb0dc4589412f80d60eba053c1c90b6d01be0b1812f02ba10d400780110a2210d42d180a7002201bc5cb841d21d504be008812f1b7e042a097c01102c63ccc5c485c71ce5033e067812e82c739bc0004011802205867388000825b1084096809a82b7108404d8389025b024c0298da5025a0a343404149823a04ea008c15b029200420adcf2f02b6003c0b08d810292056c0aa8e39007d05860ad8325001d05260b08f2f02aa369c7d6900902921c5c0ad824282c33bbc25e8149090619e40ad8f9f2011056e0cf859d0021055e76c8b10829f39c417840e184220382005c04f017a002a09bc137029e2f8c6bc8ef318ea3da4627414f829e2d4476d8cac829f055c665814f028233320a7c2a302ae332c2d08cc7029e07f4656414f854604dc1c5839317c6009c0a74157854604dc75b8cc7040a322c2cd8ec1199903ae793813d002602140758341216503c613a806500060a52057c55d02a6019407885a10b362d540578b3b07762d540328f9100723dbc7318b4c815f01940d58165015e0f4a078c15300ca055c2d180f082af055c0d58001026205041ab80d7034d055e0a9815701e303c4588415780ca054c0b2814107a602bc28c815716a62d5c7e88b3c82af050428c816506ae235c4ff836b05660abc0ab80f1161d055e03283d3028201ac4cd85690ade0ebc4138818815f012469e8f651b3202bc2f641539ce22bfa077ce7101de2bfa07cc0f9164a2c120a2cfe9048504d653e8a790207124c081412b80d6005422841038cda040a092c6290b0e3c3c14241198d8e05445008345010a1c5c1214117852201142e0410b9ce22c0201fc68102ae00fa081c90707a223c2072c11d0982169c49684fb0db60d8421283d301ca259207bc717010a41e40c540e5823a186c0c78d011f5e3d22066c04f0185) (ReplayFast.packedGroup 6 0x2f5c03d83e500222f7c20c8489012205ec135835f087610e4076804c81232f7c75c8bea80f7084c03b8bd71e5a2dfc05c876280ef038401a8941041601dc1f2801109820f4c04380fb04262aa45ef8bc107e601ec31a859b0b4a2fac06a809680f700b408e8143098200f40cf815501ca00e409d817a80ef03844a0820b042601dc5ef849501222fb404c819f034e01ec6a180fb17820fcc4344099842601dc5ef849502ca038405e80cd0155024603b8bdf01c200d40e58e6316fd01de070820b1282024403b8be5002204241f2407780220f9410580e112820a7c01a809900ee05fc2598aa901260e242d2815717da14cc295818f06ae12b40de830f144d024e0bf84b30126049c2ad865700123ab204cc59b01c102460bf803d035a067c01381550b0e026404881aa810f089c05080e480a7014c04340a3850202a405180ad00be06940be40d7825e05742c385a6811b10842598d8d0d1202342d38015100d02860c5813c809700f40408123024205542d081ad084e05c401085a302ba37040508e030096163c14981b307a6010c00a811b0f36201c06b41b3807a0204090905507a2019a08dc03d0102046c20180bf034d003600690d71d5906c603282d4835f0ac4064419f804e067c0ce8062835b00f409241ab9b82044a0d4c0630abe00020d3c04301f1013e027839a818f013c0634029809e00a2030c04f03f50006030800080c7018c000405f80be0002033c067000103060608000834707bc000419f83e6000202dc05b000106761c78000825b0e340004027804e000201ec03d0001035e06b801e806334540184127896604b2039c07300a1023e0478126807f00fc06a41018a62040205fc59b017d018601e806080c700f4031405f807a017a065c0110195065e024838683270abc1b5419181323bb41f4418f89b63b2209fc049027d062e2c3818a82a305040a8812b0076043c733418b827a03ac024858b027f0e1c12c813e8123136427a403f812200fa09ac66d026904e61df813882cf096401d40a7823a029c376415d82ba062202bc05700a101d610882d48007000c03a416182ca05840b388db1a8a20fa0b0c8671a8a20b2025c04b0c5610c4097411588420ff200dc01b02c1022e04581608097012c0b0403b80760582029c053022900e60298038807f00fc0b040bf817e05820c4c5c102c1021e0438160825704ac0b0412d80a604b2049c05301250246029809081f703ec0b04037806e0582047c08f02c10436029810c830b014c0d9418183a205820bfc0530c5105f602981cc81ab014c06a40d181a205820bdcf1502c105de1c2816082e31e540b0416f80a61ab20b6c9ff02c102b602980ac82d30bbc0b041639e4e05820aec6a502c10056029801482b7438c0b041598e2e0582052c0a502c1055e2ee816082ab36640b0415383220582028c05102c105468138160829b3cac0b041479cd205820a1d01502c104fe0298f66827b3c3c0b041399f3a058209acf7b02c104ce02986248107020c0b041319c0e0582023c04702c104be02983ae807b00f40b0402580a60092042c08502c102060408160824b33f40b0412382a20582090c13d02c1047e0a18160823705340b04119828e0582024c04902c102c60b080b101f5044e0898160822f058413f826b1ec21702089c7cf1bce1702087c11702c1042e0b08047039e33f2083c1e5177d041613f828b06d5027e02981611052027c0424103908620fc203883c820305843e98cfc81f305840298f650bba3c3c69e82590271026e02984b30842026a07bc19d17c103d66f58ebb1785035e5f780d717c503ce0b089ad09b6375c097407580ea0002078c2811d4d01d6008807481df014c343862b0e5103ae69e816081bf20ac41f816b106d036635a8bc481af2f145f48b9707e6140474683d114b101160b08045029a0202069d02f02c1033e40b86448187004405c812080bb004402e80b9815e02ce80b8160816305546d240af82c202bc2168587025d02be0b08151010901f60088ef30a2101ce02a816100ee06bc04c801107d23ab47048073023d01de029807c80e7058402981af0966189432b855b025a136c2ee815b0b4d015602a807700e5027676d8b8880ef0584029809d00ee049204ec0530d92058203bc16100a6085420040739ce205840a0805100d705045ef859b058d015602a8e7117a501560088e711719014e035816080870e2c000401d8dbe114a006c5e50c3100262e785bb07d100060068001001236140d5401b8982021438b80f721c614dc08e80de801b39c4057801b001a2c340218053162a015458584bf1e92007202ac0550216006c1004055801a2c340298b15008602bc262836100aa438457f4055827a0562029c0091622152c10980531c922c2a029c04300122c44109801b00a603b402a810b01de0d5c7f580c3017224740ed831b1255015600d80af00122c44058804280a702bc021800d161a006c02984c1023a124c4b4405380860034586810b06ae014c7318afe80a7042c0048b110426006c7f5811b018602e448981db1229010e0048b1104260034586822f160a010c58a863b06a6014c02a901502160da424d81050246270c22689be80ab2c140068b0d15fe03e47e64053960a00245888213001a2c3458584190de2393a021c05300862bfc004822f1622))) (q (q (ReplayFast.packedGroup 6 0xd40b2843500aa16746da803d0086040400880fb02aa01ec0ce84c1004e016c7c7822d00de008c03e8493019d01f64ed845d13d901be0208033035a018c00e8027045a36d47c7805b0b3a00f40ce808301ae105c01a814302ca10d402a808102520554008807b098200b403f80711742124c0bd8031054e0862031c0411b6a00cc00e819d01ca01bc01a80631ce22f943b38be680e339c4552406f833a021a031c0411b6a00cc0ce801d01ca00f4021810102aa018c0d6406b9f1e08c403589df13b6346420489eb13aa3ebc49040639c06370411780871f1e018c035c4e301d235c2031c98b21ae275200ec033007a05540d681411b8201042608141006600f4040811f035a050c0c481d500c6009c02f802502e60f6c00e4063808236d4019803d00860404260814103120a4c0d681d500de168c0ce8e030f3605540a18039002201ec031806b100e3d445db827105ad018e03180411b6a00cc01e8043020213040a08189052606b40ea806f0b460674040812902aa004403d81430456091c20b807100fa01fe5f48d5d18a101f60f08e71174d01c600880a700e201f40f08e71173d01f68478bdc80e301c45d08e7102bd01c60f08e71174a39fc5cc406f805a19642b5856f09be0052035c03d02aa050c01c81ad0282380c2d1808102ea01fc84383291a4a4042031c0330b4601046da819d035a13040a08e030f36010c06e40418022018c2d18033007a16840408163034e04a40a0806b0082052c037813707da3122037c48908d203fc61d40418082330a035c0630066004401e816302820204094806b008232f46228e8317b101ae0318033002200f40b185a10b46069c0a08081025206b4119806b093e01bc03880db036a39fc7288b7a80e339340fb406f893e03fc0888e4d087630e4626839d07423f92035c13700d611a45e2406b891211a407f8c3c80670594019406380c60594008809717ae004c5ef803d0912058c2748b7e80c736140b2806300de01ac01e8081023e058c0aa804d002200b4038810b028e2a248708aa080e336140b2806f00d600f40b18081033e009c02f81791d6e0262037c06302ca01bc03580630832122401e808102c604a403e8469036a01c4021813880fb39340314071836a028406d406f802201bc110807d00e200f404081291ca238d45bd407184420594038407d82ca058c01e807180e2004a037c0111b0a2e7a031c16500c601ae6c2801280c739c4031819d21dd018e01e808102c606b4016806b004e000403180b50abe2a747488ac680d700f40b181ad0466157401a8e3d186638945ce403784b2056a019ce71002701bc0398013006600dc5ee8551046e01ac2d18e1d17d101ae2a88579006a2f940548562806f00dc019806b006a39541bd8bc080d700cc2bc80370b4603641bd8371177900de01b8049006615e4035403781d600cc2bc80370982059c0a84037802603e42d1804902c6055409e80eb006615e40798037032e04bc7b68e031b82151c3cd807d031a07944d08fc5217501f65e9813517b500ce03e80a100fa00cc009808d02822f5475b8bd6811b004c046407d8066004c5ec807d011b18d46da407d80662f64260804901d600ec035825902a100ce019804901d6058c09480a11ca22e02019c07d1f9603dc0a0803280fb2f0c0a08bc10b3a08e2009c01300fa023420c8489087202742d0859b17d6169431c8bee813b004c03e8eb9011b023404e8f07015a089c2cd8bd8815b166c5e1409d813a16845e0409d844e061a046c08d0092089c0b18b78811b2eec0a18b7480fb004c05f8bbc8027166c00940338066167409b403386e62f7a009c37501ee16840098fcb17be3b0400d8b9e80270eec0198e1b0b422f4c5ef907b16f6058c0908e470026011c0428145175d01ce04e80731b7e2e42039c06f171e166c1c48b9502ae08dc27f85a120762e4a037c07d015a01cc05c80eb00920dd40088b91031200ec23d8eb71726168c0378b97020a02345c640b980222e446738b8880e7168403e8011015a2e5405c8511172601cc83d80bf171102b603e845b017201540088511083a16745cb80e702822e4a03ece6f015a02cc03e40ad88b60152039c01108b601cc5c64095918a025441d40a989c602a40568b911c162efa056c4e30aba02a45c880510092054c06880eb00d60f4409f8ecb00ba06440768efa8153138c2ae8be70342004400d8bdd20ee2f5204ccbd51f062df2048c10b00c1006e04b801a810f08bc00880d3024a05540c48dc1032a01ac31a802700be428c0d5406b824a06240ec8081021e00ec865813e803701446da8011006a006c03580a10b3600b431a81ad009a08cc0bd80910301006e0288143010e0434117854b1b6a1304008803501320dd407d80a9003604647e581ad004e158c27081aa81532dec5f08baf03fa0afc5ee89b7136a14f420389b8813302645de80bf058d02662a58cf50ac6026411e8be7206e2df204cc0bf0b4a2f141b88bc2810f0144087854b1b6a050c2608011010e03940cf853d0a8214e407d8117018e24d40c8812f082e02645de80f516e902667e5907317c10136013804c812f00d403840918a96354a03dc58d01dd0136060804c8017223c417887d00161a4c347888b19c6223203bc05d099501360d1805e806b084401a8941041601dc109829f1552) (ReplayFast.packedGroup 6 0x5c08287f902ea058c00940178d12185400b40198d12000c01a8015001605040858d65031200f404882af05e9004600080090006082c01a814109e21a2400881891bca34ac00c82a7008200c200cc689002a005e00582f4802300040048003006a13bc279804705260654012801900820564149802d03060bdc2b4812e8017000c105800b006a00bc041810b002215bc089401180421a24017827f1a9e00440828009002a005c005802704f20f447088072805f00040108003006a04cc344820b00161984014c14100720622010c0090006168401a40178422000a005c001000609dc01a86370ad604bc20b8db6800700040048041002e002c01086890052000c04f402980421a2404f8001026201e2010c0010d1201dc00083e711f6236434a88f4803f132c00f88e311c21a3446d401f803e244434d8906803f1a3c34a8904802f002c3448fa902da0da40188991062a0acc1588017003a00041f38689099602542db401d8002017200bc00100ba000401882b1056629c426580e310e1002e00480171152007444b86950016227a00ec01711520044004868900620acc44c88a50d220f4444f40178d12005604f803f0cfa05bc2c6847901090046000800d80820022005c3d111310026000805680070004008808e8003000c000819b0015000e0068009000201cc00180968027014c194400b8012000406680150026082c00680090002000c00b801d0c6e04cc0058835063609cc2f8882f0cc607942d2859d18ee159463c400b803a20ac009800900160bac02c88368017007400b8013001a000c00f800b030a2edc5d784930155002e010851d003e0c5441b8839001614f4421400b907200040068009000602ac005869d18fe31f4760829c8043007c00487131086008400680011072002c4964021976e183462d401f801a002400085a50cae371c62d401d802e20ac009800d001200044228311003a20d417c801f097e16941e9845508b2034c31a8427006e02040cb80f10a6a040a00fc0090002027c423801f106e00841b4401f8bfa095c000829b06623c2c373802f00d100760068311108a005c4158013001210d400f801d05a60bcc1b48836803f00341888009097e16942ce83d308aa034c156842502aa020477e89ef0d7d007604f8e7b108e210c345861d0bb22edc321830d0e2220dc69782a11e15005e009820b000200340048435003a005c169801f107e12cc04f8847004220dc1ab834f06aa00cc422861d005239ec42185d91e6e190c387870100da1842014c01f107e00cc41d8441005204ba019c01f107e112c41d4029803a003400f883f0966027c4238845000200240098017004220dc1a7835705a6000c21a88350bc23cdc2bc819080430b4c011803105660c3418a882f108620d442281e503be424a00fc009003a005c4158013090e05ac06f816100b200c44d88f7301e10076009800d001212fc2d2859d07a6037c069805908aa26c4213808a802f0da435b88368027004c00ac0bb0001004e4188003006900360018050801702842cd863480030004004c00300360142000c00300a2000401e8155035a06742cd81891b820022000c03d0016029400083d3006641540c4400b8016000625f84b3007a055404081ad00060f4400085a70b0e0082005c1ad007a0554040800307a6069c00580fb001a08b401380a300be00cc6e0400d806a227c41884091139002e001803502fe161c7768e03012602c4006822f1e75000e7388002801341540334003801600f40a080030012168c0d681a701020554009809b003600541e88001008a380c6e080c500cd000685b80f10002019c013907e802b00242d1800b000605040d3803d0102004c04d810f002a00740bb4015801642c402540138c0e408c08a80b107ae04aa004c0030016050400f81b10022130c00980091f920ff4772400984b609ec0d880cb07e60b7c1c88e8d146a00242894013801606c4001801f098600440a0803b01d600dc7b68ee48007002c0a085a1000609ec09681528007002c2d080030361002e00585a10026167c16581410176005c00880b305aa02244ae40138016004c243816907de16842cf82cb02820b7c075812908e60aac33683bf08d9004e00581690b420954024815501d604f40a08259025e005407e85690ada05346e0845508a206f40ea8e2d00520092005c05b0016096c02780130b462fa41ab801b017a12b405588db014a06ba027c3d101f1002e027801b0b46079402d8049028204f40aa803f021e05347018dc1020a0324005404f80b6013c07c405b80b6004c03081071b990186705801280b7096c673827a8087168402181ac80ab0acc018404d9ce201ca021ce030f3500e6023803d1e2e379c15480608067028431a80d3035a161c0bf802102ed00c60b6836a804705b40c9401b808200cc00e803d010204a40aa8011035a01ec6da819d0982050c21a8165005a018c041859d00aa035c01a84170046006c03f8071092605ec060804d00be08b474580308037010401980630b3a00f40d68db5033a020c06b8417003a02040948143005a00e4026801b02f62b2c6ae8aa8807300cc01e80410286020408f80630b3a06b46da819d0106035c3aa8023004a055401c801d006a004402180fb098200b4116819900d605240bd4023803a00cc0d6804100c6)) (q (ReplayFast.packedGroup 3 0x74a002c001001a0004002828f00ea38d416a4005809a39c401e8081035a00b45468007000a06a45c9802703d62e12003c003172e06745c88eb70b462e4a002c00305aa168c5cb40038d12002400180350282001402180090036001400b81ac800b00743448009000600d400a800b000e006c008802300aa001445d401180021a2400480150016006c00f40078002002402080130022001c09280178016000c344803502820054701803105e9004600880030416002401a81410b42044c085802880270044001820b0d1214fc84b40118006082c0058689006a050427984f1002a006400880070372049404081891c06) (ReplayFast.packedGroup 2 0x4002800300ca059400780bd019a001c06180af029e20aa003c001000a05940018065019a00aa001c001000a000c1f380b68007000c2d1800700020f9c01a822d1135001e0028165004e06b4001859d007a05540c48dc120aa017a001c001000a39c402e80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23907 : (runProg 6 (evenMask 217) (s23907,get4 s23907 0) p23907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h70 h72 h74 h85 h88 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s23907 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5546 u36 36),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R Z2220 u108 108),Z7081,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4790 u8 8) u42 42) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1381 91),(R Z6030 u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2432 u103 103),Z7531,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3259⟩,⟨⟨Z681,(R (R Z4882 u8 8) u72 72),Z681,Z681⟩,⟨Z1529,(R Z6716 u70 70),Z1529,Z1529⟩,Z2600,Z3860⟩,⟨⟨Z816,Z5221,Z816,Z816⟩,⟨(R Z1812 u103 103),(R Z6930 u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2831 u56 56) u183 183),Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),Z5661,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z2304 101),Z7162,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4807 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),(R Z6084 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2448 44),Z7782,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R (R Z3290 u56 56) u192 192)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4960,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1547,Z6746,Z1547,Z1547⟩,Z2651,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z5387 u42 42),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u37 Z1885 37),(R Z6955 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 Z2897 120),(R Z4334 u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4745 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5771 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2356,Z7376,Z2356,Z2356⟩,Z3180⟩,⟨⟨Z608,(R (R Z4827 u8 8) u72 72),Z608,Z608⟩,⟨Z1470,Z6168,Z1470,Z1470⟩,⟨Z2476,Z7837,Z2476,Z2476⟩,Z3339⟩,⟨⟨Z754,Z5089,Z754,Z754⟩,⟨(R u91 Z1590 91),Z6860,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 Z2692 120),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z933,Z5461,Z933,Z933⟩,⟨(R u37 Z1973 37),(R Z7006 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2935 121),Z4418⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4767 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5851,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2392,Z7457,Z2392,Z2392⟩,Z3205⟩,⟨⟨Z660,(R (R Z4857 u8 8) u72 72),Z660,Z660⟩,⟨Z1507,Z6584,Z1507,Z1507⟩,Z2541,Z3593⟩,⟨⟨Z775,Z5145,Z775,Z775⟩,⟨Z1648,(R Z6893 u70 70),Z1648,Z1648⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),Z4092⟩,⟨⟨(R u24 Z1002 24),Z5489,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2109 121),(R Z7029 u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2953 57),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R Z5557 u42 42),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R u44 Z2230 44),Z7122,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3052⟩,⟨⟨Z406,(R (R Z4794 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1385 91),(R Z6040 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),Z7554,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3264⟩,⟨⟨Z685,(R (R Z4889 u8 8) u72 72),Z685,Z685⟩,⟨Z1534,(R Z6723 u70 70),Z1534,Z1534⟩,Z2626,Z3873⟩,⟨⟨(R Z825 u72 72),Z5320,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1850,(R Z6937 u70 70),Z1850,Z1850⟩,(R u120 Z2837 120),Z4254⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z4732,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨Z1139,(R Z5711 u36 36),Z1139,Z1139⟩,⟨(R u101 Z2313 101),Z7171,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4812 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R Z6092 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),Z7787,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u120 Z3298 120)⟩,⟨⟨Z724,(R Z4969 u36 36),Z724,Z724⟩,⟨Z1551,Z6774,Z1551,Z1551⟩,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z913,Z5428,Z913,Z913⟩,⟨(R u101 Z1901 101),(R Z6983 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 (R Z2908 u88 88) 120),Z4366⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4751 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R Z5776 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2365,Z7388,Z2365,Z2365⟩,Z3187⟩,⟨⟨(R Z616 u108 108),(R (R Z4836 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1494 u85 85),Z6276,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2483 u108 108),Z7846,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3512⟩,⟨⟨Z759,Z5100,Z759,Z759⟩,⟨(R u91 Z1597 91),Z6872,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2703 37),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R Z5466 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z7011 u70 70),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2939 121),Z4464⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4775 u8 8) u42 42) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1329,Z5958,Z1329,Z1329⟩,⟨(R Z2404 u175 175),Z7465,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3210⟩,⟨⟨Z669,(R (R (R Z4862 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨Z1511,Z6606,Z1511,Z1511⟩,(R u34 Z2558 34),Z3615⟩,⟨⟨Z787,(R Z5158 u42 42),Z787,Z787⟩,⟨(R Z1656 u88 88),(R Z6898 u70 70),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u120 Z2780 120),Z4112⟩,⟨⟨Z1018,Z5494,Z1018,Z1018⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7033 u70 70),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z2975 121),(R (R Z4554 u36 36) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5591,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7144,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,Z3074⟩,⟨⟨(R u65 Z450 65),(R (R Z4799 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R Z6058 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),Z7699,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3270⟩,⟨⟨(R u10 Z689 10),(R (R Z4903 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1539,(R Z6728 u70 70),Z1539,Z1539⟩,Z2639,Z3879⟩,⟨⟨Z830,Z5337,Z830,Z830⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6942 u70 70),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z2858 u103 103),Z4286⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4736 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5736,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z2322 101),Z7302,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z6110,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2459,Z7794,Z2459,Z2459⟩,Z3303⟩,⟨⟨Z733,(R Z5022 u42 42),Z733,Z733⟩,⟨(R u27 Z1560 27),Z6801,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u120 Z2679 120),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z921,Z5441,Z921,Z921⟩,⟨(R u37 Z1959 37),(R Z6988 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2915 57),Z4380⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4755 u8 8) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1212 24),(R Z5789 u42 42),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2376 u102 102),Z7394,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3196⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z4842 u8 8) u72 72),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R Z1499 u85 85),Z6348,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2487 u108 108),Z3566⟩,⟨⟨Z765,Z5124,Z765,Z765⟩,⟨(R u24 Z1620 24),Z6877,(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u37 (R u21 Z2716 21) 37),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R Z5472 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u120 Z2054 120),(R Z7015 u70 70),(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u121 Z2943 121),Z4508⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R Z4782 u8 8) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R Z1354 u74 74),Z6014,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2412,Z7477,Z2412,Z2412⟩,Z3234⟩,⟨⟨Z673,(R (R (R Z4867 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨Z1515,Z6670,Z1515,Z1515⟩,Z2580,Z3763⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5177,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6918 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 Z2792 120),Z4146⟩,⟨⟨Z1030,Z5507,Z1030,Z1030⟩,⟨(R u44 Z2171 44),Z7053,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2979 121),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1102 21),Z5606,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z2278 37),Z7158,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1394,(R Z6072 u70 70),Z1394,Z1394⟩,⟨Z2444,Z7770,Z2444,Z2444⟩,Z3277⟩,⟨⟨Z701,Z4914,Z701,Z701⟩,⟨Z1543,Z6737,Z1543,Z1543⟩,Z2645,Z3883⟩,⟨⟨(R Z878 u85 85),Z5362,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1869 u108 108),(R Z6950 u70 70),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 Z2890 120),Z4314⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),(R (R Z5755 u36 36) u42 42),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z7365,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3172⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4823 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1430 91),Z6154,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2469,Z7811,Z2469,Z2469⟩,(R u120 Z3307 120)⟩,⟨⟨Z747,Z5081,Z747,Z747⟩,⟨(R u91 Z1580 91),Z6837,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u120 Z2685 120),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z929,Z5451,Z929,Z929⟩,⟨(R u37 Z1969 37),(R Z7001 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2931 121),Z4410⟩⟩,⟨⟨⟨Z182,(R (R Z4761 u8 8) u72 72),Z182,Z182⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5818,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2381 u102 102),Z7439,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3201⟩,⟨⟨Z650,(R (R (R Z4850 u8 8) u42 42) u72 72),Z650,Z650⟩,⟨Z1503,Z6518,Z1503,Z1503⟩,(R u121 Z2519 121),Z3574⟩,⟨⟨Z771,Z5136,Z771,Z771⟩,⟨Z1629,(R Z6885 u70 70),Z1629,Z1629⟩,(R u101 Z2740 101),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z5481,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),(R Z7025 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2947 57),Z4526⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z4786 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1377 27),Z6024,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,Z7484,Z2424,Z2424⟩,Z3247⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1519,Z6704,Z1519,Z1519⟩,(R Z2590 u98 98),Z3830⟩,⟨⟨Z809,Z5191,Z809,Z809⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z6926 u70 70),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,Z2806,(R Z4156 u42 42)⟩,⟨⟨(R Z1038 u88 88),Z5535,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2209,Z7071,Z2209,Z2209⟩,Z2998,(R Z4612 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4640,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5548 u36 36),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R Z2221 u108 108),Z7086,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4791 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1382 91),(R Z6031 u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),Z7533,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3260⟩,⟨⟨(R u10 Z682 10),(R (R Z4886 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1530,(R Z6717 u70 70),Z1530,Z1530⟩,Z2601,Z3861⟩,⟨⟨Z819,Z5265,Z819,Z819⟩,⟨(R Z1813 u103 103),(R Z6931 u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2833 120),(R Z4220 u42 42)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1109 24),(R Z5677 u42 42),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z2307 101),Z7164,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4808 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),(R Z6086 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2449,Z7783,Z2449,Z2449⟩,Z3294⟩,⟨⟨(R Z721 u70 70),Z4963,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1548,Z6747,Z1548,Z1548⟩,Z2656,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z5421 u36 36),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R Z6956 u70 70),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,(R u120 Z2899 120),(R Z4336 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4748 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5772 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2358,Z7384,Z2358,Z2358⟩,Z3181⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1476,Z6250,Z1476,Z1476⟩,⟨Z2477,Z7838,Z2477,Z2477⟩,Z3341⟩,⟨⟨Z755,Z5090,Z755,Z755⟩,⟨(R u91 Z1591 91),Z6861,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2693,(R (R (R Z4014 u8 8) u42 42) u72 72)⟩,⟨⟨Z934,Z5462,Z934,Z934⟩,⟨(R u37 Z1974 37),(R Z7007 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2936 121),(R Z4436 u42 42)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4768 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5852,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2398,Z7460,Z2398,Z2398⟩,Z3206⟩,⟨⟨Z665,(R (R Z4858 u8 8) u72 72),Z665,Z665⟩,⟨Z1508,Z6586,Z1508,Z1508⟩,(R u34 Z2553 34),Z3595⟩,⟨⟨Z776,Z5146,Z776,Z776⟩,⟨Z1651,(R Z6895 u70 70),Z1651,Z1651⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4096⟩,⟨⟨Z1005,Z5491,Z1005,Z1005⟩,⟨Z2112,(R Z7030 u70 70),Z2112,Z2112⟩,(R u57 Z2955 57),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4662,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5558 u42 42),Z1095,Z1095⟩,⟨(R u44 Z2233 44),Z7139,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4796 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1387 91),(R Z6042 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,Z7560,Z2437,Z2437⟩,Z3265⟩,⟨⟨Z686,(R (R Z4895 u8 8) u72 72),Z686,Z686⟩,⟨Z1536,(R Z6725 u70 70),Z1536,Z1536⟩,Z2630,Z3874⟩,⟨⟨(R Z827 u72 72),Z5321,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1851,(R Z6938 u70 70),Z1851,Z1851⟩,(R u120 Z2839 120),Z4258⟩⟩,⟨⟨⟨Z88,(R (R Z4733 u8 8) u72 72),Z88,Z88⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z5714 u36 36),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2316 101),Z7296,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4813 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R Z6094 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),Z7789,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u120 Z3299 120)⟩,⟨⟨Z726,(R Z5003 u42 42),Z726,Z726⟩,⟨Z1552,Z6782,Z1552,Z1552⟩,(R u120 Z2674 120),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z914,Z5431,Z914,Z914⟩,⟨(R u101 Z1902 101),(R Z6984 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 (R Z2909 u88 88) 120),Z4368⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4752 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),(R Z5777 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2367,Z7389,Z2367,Z2367⟩,Z3192⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4838 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1495 u85 85),Z6284,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2484 u108 108),Z7847,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3515⟩,⟨⟨Z760,Z5108,Z760,Z760⟩,⟨(R u91 Z1598 91),Z6873,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 (R u21 Z2710 21) 37),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R Z5467 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z7012 u70 70),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,(R u121 Z2940 121),Z4468⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4776 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1344,Z5974,Z1344,Z1344⟩,⟨(R Z2406 u175 175),Z7467,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3211⟩,⟨⟨Z670,(R (R (R Z4863 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨Z1512,Z6610,Z1512,Z1512⟩,(R u34 Z2560 34),Z3619⟩,⟨⟨Z793,Z5172,Z793,Z793⟩,⟨(R Z1657 u88 88),(R Z6899 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u120 Z2781 120),Z4126⟩,⟨⟨Z1019,Z5496,Z1019,Z1019⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z7034 u70 70),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z2976 121),(R (R Z4556 u36 36) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5596,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z7146,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z455 u74 74),(R (R Z4800 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1391 91),(R Z6066 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),Z7701,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3271⟩,⟨⟨(R u10 Z690 10),Z4906,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1540,(R Z6729 u70 70),Z1540,Z1540⟩,Z2641,Z3880⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5338,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6943 u70 70),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u120 Z2886 120),Z4288⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4737 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5737,Z1148,Z1148⟩,⟨Z2325,Z7314,Z2325,Z2325⟩,(R u121 Z3150 121)⟩,⟨⟨Z560,(R (R (R Z4817 u8 8) u42 42) u72 72),Z560,Z560⟩,⟨(R u91 Z1427 91),Z6134,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2463,Z7803,Z2463,Z2463⟩,(R u120 Z3304 120)⟩,⟨⟨Z739,(R Z5023 u42 42),Z739,Z739⟩,⟨(R u27 Z1565 27),Z6804,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u120 Z2680 120),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z923,Z5443,Z923,Z923⟩,⟨(R u37 Z1960 37),(R Z6989 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2923 57),(R Z4382 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z4756 u8 8) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R Z5790 u42 42),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152)⟩,⟨(R Z2377 u102 102),Z7395,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3198⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z4846 u8 8) u72 72),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1500,Z6358,Z1500,Z1500⟩,(R u57 Z2490 57),Z3568⟩,⟨⟨Z766,Z5125,Z766,Z766⟩,⟨(R u24 Z1621 24),Z6880,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u101 Z2729 101),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z5474 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z7022 u70 70),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2944 121),Z4510⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R Z4783 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1355,Z6016,Z1355,Z1355⟩,⟨Z2415,Z7478,Z2415,Z2415⟩,Z3236⟩,⟨⟨Z674,(R (R (R Z4868 u8 8) u42 42) u72 72),Z674,Z674⟩,⟨Z1516,Z6688,Z1516,Z1516⟩,Z2585,Z3776⟩,⟨⟨Z804,Z5178,Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6921 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2794 120),(R Z4150 u36 36)⟩,⟨⟨Z1031,Z5508,Z1031,Z1031⟩,⟨(R u44 Z2175 44),Z7060,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2980 121),(R Z4592 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1103 21),Z5636,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z2284 37),Z7159,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R Z4804 u8 8) u42 42) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1395 27),(R Z6078 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,Z7771,Z2445,Z2445⟩,Z3280⟩,⟨⟨Z707,Z4922,Z707,Z707⟩,⟨Z1544,Z6740,Z1544,Z1544⟩,Z2646,Z3886⟩,⟨⟨Z883,(R Z5376 u36 36),Z883,Z883⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6951 u70 70),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u120 Z2891 120),Z4322⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4742 u8 8) u42 42) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1164 21),(R Z5763 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z7366,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3173⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4824 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1446,Z6158,Z1446,Z1446⟩,⟨Z2470,Z7815,Z2470,Z2470⟩,(R u120 Z3308 120)⟩,⟨⟨Z751,Z5082,Z751,Z751⟩,⟨(R u91 Z1584 91),Z6853,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2688,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z930,Z5452,Z930,Z930⟩,⟨(R u37 Z1970 37),(R Z7003 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2932 121),Z4412⟩⟩,⟨⟨⟨Z183,(R (R Z4762 u8 8) u72 72),Z183,Z183⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5820,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,Z7440,Z2382,Z2382⟩,Z3202⟩,⟨⟨Z651,(R (R Z4852 u8 8) u72 72),Z651,Z651⟩,⟨Z1504,Z6570,Z1504,Z1504⟩,(R u121 Z2525 121),Z3575⟩,⟨⟨Z772,(R Z5138 u36 36),Z772,Z772⟩,⟨Z1635,(R Z6886 u70 70),Z1635,Z1635⟩,(R Z2748 u85 85),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z5482,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2100 121),(R Z7026 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2948 57),Z4528⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R (R Z4787 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u91 Z1378 91),Z6026,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,Z7485,Z2427,Z2427⟩,Z3251⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4875 u8 8) u42 42) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1520,Z6710,Z1520,Z1520⟩,(R Z2591 u98 98),Z3835⟩,⟨⟨Z810,(R Z5199 u42 42),Z810,Z810⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z6927 u70 70),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,Z2817,Z4162⟩,⟨⟨(R Z1040 u88 88),(R (R Z5542 u36 36) u42 42),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2214,Z7074,Z2214,Z2214⟩,(R u57 (R u27 Z3003 27) 57),(R Z4616 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4648,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R Z5549 u36 36),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨Z2222,Z7089,Z2222,Z2222⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4792 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1383 91),(R Z6032 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2434 u103 103),Z7534,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3262⟩,⟨⟨(R u10 Z683 10),(R (R Z4887 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1532,(R Z6720 u70 70),Z1532,Z1532⟩,Z2616,Z3862⟩,⟨⟨Z822,(R Z5282 u42 42),Z822,Z822⟩,⟨(R Z1814 u103 103),(R Z6932 u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2834 120),Z4250⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4728,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1110 24),Z5691,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z2310 101),Z7166,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4810 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),(R Z6088 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2450,Z7784,Z2450,Z2450⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4964,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1549,Z6768,Z1549,Z1549⟩,Z2662,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z910,Z5424,Z910,Z910⟩,⟨(R u101 Z1898 101),(R Z6957 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2902 120),Z4342⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4749 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5773 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2359,Z7386,Z2359,Z2359⟩,Z3182⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4829 u8 8) u42 42) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1477,Z6262,Z1477,Z1477⟩,⟨Z2481,Z7840,Z2481,Z2481⟩,Z3465⟩,⟨⟨Z757,Z5091,Z757,Z757⟩,⟨(R u91 Z1592 91),Z6862,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2697,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨Z935,Z5463,Z935,Z935⟩,⟨Z2011,(R Z7008 u70 70),Z2011,Z2011⟩,(R u121 Z2937 121),Z4442⟩⟩,⟨⟨⟨Z191,(R (R Z4770 u8 8) u72 72),Z191,Z191⟩,⟨Z1307,(R Z5954 u70 70),Z1307,Z1307⟩,⟨Z2401,Z7462,Z2401,Z2401⟩,Z3207⟩,⟨⟨Z666,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z666,Z666⟩,⟨Z1509,Z6588,Z1509,Z1509⟩,Z2554,Z3596⟩,⟨⟨Z777,Z5147,Z777,Z777⟩,⟨(R Z1653 u88 88),(R Z6896 u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4100⟩,⟨⟨(R u24 Z1008 24),Z5492,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7031 u70 70),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2973 121),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4664,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5569,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u44 Z2242 44),Z7140,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u65 Z443 65),(R (R Z4797 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),(R Z6044 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,Z7563,Z2438,Z2438⟩,Z3267⟩,⟨⟨Z687,(R (R Z4901 u8 8) u72 72),Z687,Z687⟩,⟨Z1537,(R Z6726 u70 70),Z1537,Z1537⟩,Z2632,Z3875⟩,⟨⟨(R Z828 u72 72),Z5333,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1854,(R Z6940 u70 70),Z1854,Z1854⟩,(R u120 Z2841 120),Z4270⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4734 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z5723 u42 42),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2317 101),Z7299,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4814 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R Z6098 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),Z7790,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3300⟩,⟨⟨Z728,(R Z5018 u36 36),Z728,Z728⟩,⟨(R u27 Z1554 27),Z6792,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2677,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z918,Z5432,Z918,Z918⟩,⟨(R u101 Z1903 101),(R Z6986 u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 (R Z2910 u88 88) 120),Z4370⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4753 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),(R Z5778 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2371,Z7390,Z2371,Z2371⟩,Z3193⟩,⟨⟨Z621,(R (R (R Z4839 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨Z1496,Z6316,Z1496,Z1496⟩,⟨Z2485,Z7848,Z2485,Z2485⟩,Z3563⟩,⟨⟨Z761,Z5115,Z761,Z761⟩,⟨Z1606,Z6875,Z1606,Z1606⟩,(R u37 Z2712 37),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z5468 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R Z7013 u70 70),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,(R u121 Z2941 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4777 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1348,Z5998,Z1348,Z1348⟩,⟨(R Z2407 u175 175),Z7474,(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3219⟩,⟨⟨Z671,(R (R (R Z4865 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨Z1513,Z6614,Z1513,Z1513⟩,Z2563,Z3620⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z5175,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R Z1658 u88 88),(R Z6900 u70 70),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u120 Z2783 120),Z4130⟩,⟨⟨Z1025,Z5498,Z1025,Z1025⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z7035 u70 70),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2977 121),(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1100 21),(R Z5599 u42 42),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z7147,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,Z3100⟩,⟨⟨(R u10 Z471 10),(R (R Z4801 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1392 91),(R Z6068 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),Z7702,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3274⟩,⟨⟨Z691,Z4910,Z691,Z691⟩,⟨Z1541,(R Z6730 u70 70),Z1541,Z1541⟩,Z2642,Z3881⟩,⟨⟨(R u65 Z859 65),Z5339,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1867 u98 98),(R Z6944 u70 70),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u120 Z2887 120),Z4304⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4738 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z5753 u36 36) u42 42),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2329,Z7347,Z2329,Z2329⟩,Z3155⟩,⟨⟨Z565,(R (R Z4819 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1428 91),Z6136,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,Z7805,Z2464,Z2464⟩,(R u120 Z3305 120)⟩,⟨⟨Z742,(R Z5026 u42 42),Z742,Z742⟩,⟨(R u27 Z1566 27),Z6805,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2681,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z924,Z5446,Z924,Z924⟩,⟨(R u37 Z1961 37),(R Z6990 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2929 57),(R Z4386 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4757 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R Z5793 u42 42),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152)⟩,⟨(R Z2379 u102 102),Z7403,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3199⟩,⟨⟨Z645,(R (R Z4847 u8 8) u72 72),Z645,Z645⟩,⟨Z1501,Z6394,Z1501,Z1501⟩,(R u57 Z2499 57),Z3570⟩,⟨⟨Z768,Z5127,Z768,Z768⟩,⟨(R u24 Z1623 24),Z6881,(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u101 Z2732 101),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z5475 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),(R Z7023 u70 70),(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,(R u121 Z2945 121),Z4512⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R Z4784 u8 8) u72 72),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨(R Z1356 u74 74),Z6018,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2420,Z7482,Z2420,Z2420⟩,Z3240⟩,⟨⟨Z675,(R (R (R Z4869 u8 8) u42 42) u72 72),Z675,Z675⟩,⟨Z1517,Z6694,Z1517,Z1517⟩,(R Z2588 u98 98),Z3780⟩,⟨⟨Z806,Z5180,Z806,Z806⟩,⟨Z1765,(R Z6923 u70 70),Z1765,Z1765⟩,Z2797,(R Z4152 u36 36)⟩,⟨⟨Z1035,Z5529,Z1035,Z1035⟩,⟨(R u44 Z2179 44),Z7065,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2981 121),(R Z4596 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1105 21),(R Z5654 u42 42),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z2285 37),Z7160,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4805 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1398 27),(R Z6080 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2446 44),Z7772,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3283⟩,⟨⟨Z713,(R Z4957 u42 42),Z713,Z713⟩,⟨Z1545,Z6743,Z1545,Z1545⟩,Z2647,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z896,(R Z5377 u36 36),Z896,Z896⟩,⟨(R u37 Z1879 37),(R Z6953 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u120 Z2893 120),Z4326⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4743 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R Z5765 u36 36),Z1193,Z1193⟩,⟨(R (R Z2353 u38 38) u174 174),Z7369,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3174⟩,⟨⟨(R u44 Z583 44),(R (R Z4825 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1447,Z6162,Z1447,Z1447⟩,⟨Z2471,Z7835,Z2471,Z2471⟩,(R u120 Z3310 120)⟩,⟨⟨Z752,Z5083,Z752,Z752⟩,⟨(R u91 Z1585 91),Z6855,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u120 Z2690 120),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z931,(R Z5454 u36 36),Z931,Z931⟩,⟨(R u37 Z1971 37),(R Z7004 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2933 121),Z4414⟩⟩,⟨⟨⟨Z187,(R (R Z4765 u8 8) u72 72),Z187,Z187⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5822,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2388,Z7442,Z2388,Z2388⟩,Z3203⟩,⟨⟨Z654,(R (R Z4854 u8 8) u72 72),Z654,Z654⟩,⟨Z1505,Z6572,Z1505,Z1505⟩,(R u121 Z2529 121),Z3579⟩,⟨⟨Z773,(R Z5139 u42 42),Z773,Z773⟩,⟨Z1642,(R Z6887 u70 70),Z1642,Z1642⟩,Z2753,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z989,Z5487,Z989,Z989⟩,⟨(R u121 Z2102 121),(R Z7027 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2950 57),Z4536⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R (R Z4788 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u91 Z1379 91),Z6028,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2429 u103 103),Z7487,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3257⟩,⟨⟨Z679,(R (R Z4876 u8 8) u72 72),Z679,Z679⟩,⟨Z1527,(R Z6713 u70 70),Z1527,Z1527⟩,(R Z2593 u98 98),Z3841⟩,⟨⟨Z813,Z5214,Z813,Z813⟩,⟨Z1799,(R Z6928 u70 70),Z1799,Z1799⟩,(R (R Z2829 u56 56) u183 183),Z4182⟩,⟨⟨(R Z1041 u88 88),(R Z5544 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2217 u108 108),Z7079,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R Z5552 u42 42),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R u44 Z2229 44),Z7119,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z352 u103 103),(R (R Z4793 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1384 91),(R Z6038 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z7540,Z2435,Z2435⟩,Z3263⟩,⟨⟨(R u10 Z684 10),(R (R Z4888 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1533,(R Z6722 u70 70),Z1533,Z1533⟩,Z2623,Z3864⟩,⟨⟨(R Z824 u72 72),Z5313,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1817 u103 103),(R Z6935 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2836 120),Z4252⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4730,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R Z5710 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z2311 101),Z7170,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4811 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R Z6090 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,Z7786,Z2451,Z2451⟩,Z3297⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4965,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1550,Z6771,Z1550,Z1550⟩,(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z911,Z5425,Z911,Z911⟩,⟨(R u101 Z1899 101),(R Z6958 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 (R Z2907 u88 88) 120),Z4362⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4750 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5774 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2362,Z7387,Z2362,Z2362⟩,Z3184⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4831 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1483,Z6272,Z1483,Z1483⟩,⟨(R Z2482 u108 108),Z7845,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3508⟩,⟨⟨Z758,Z5095,Z758,Z758⟩,⟨(R u91 Z1596 91),Z6869,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2700,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z5464 u36 36) u42 42),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z7010 u70 70),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2938 121),Z4444⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4773 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u10 Z1324 10),(R Z5956 u70 70),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2403 u175 175),Z7463,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3208⟩,⟨⟨Z668,(R (R (R Z4861 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨Z1510,Z6600,Z1510,Z1510⟩,(R u34 Z2557 34),Z3614⟩,⟨⟨Z781,(R Z5155 u36 36),Z781,Z781⟩,⟨(R Z1654 u88 88),(R Z6897 u70 70),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),Z4104⟩,⟨⟨Z1013,Z5493,Z1013,Z1013⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7032 u70 70),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2974 121),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5587,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z7141,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u65 Z447 65),(R (R Z4798 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1389 91),(R Z6046 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,Z7565,Z2439,Z2439⟩,Z3268⟩,⟨⟨(R u10 Z688 10),(R (R Z4902 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1538,(R Z6727 u70 70),Z1538,Z1538⟩,Z2633,Z3876⟩,⟨⟨(R Z829 u72 72),Z5334,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1863,(R Z6941 u70 70),Z1863,Z1863⟩,Z2845,Z4272⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4735 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5735,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2320 101),Z7301,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4815 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R Z6100 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z7793,Z2455,Z2455⟩,(R u120 Z3301 120)⟩,⟨⟨Z732,(R Z5021 u42 42),Z732,Z732⟩,⟨(R u27 Z1559 27),Z6798,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u120 Z2678 120),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z920,Z5436,Z920,Z920⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6987 u70 70),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u120 (R Z2911 u88 88) 120),Z4378⟩⟩,⟨⟨⟨Z141,(R (R Z4754 u8 8) u72 72),Z141,Z141⟩,⟨(R u24 Z1206 24),(R Z5780 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2374,Z7391,Z2374,Z2374⟩,Z3194⟩,⟨⟨Z634,(R (R (R Z4840 u8 8) u42 42) u72 72),Z634,Z634⟩,⟨(R Z1498 u85 85),Z6318,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2486 u108 108),Z7850,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3564⟩,⟨⟨Z764,Z5116,Z764,Z764⟩,⟨(R u24 Z1614 24),Z6876,(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R u37 Z2714 37),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z5470 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z7014 u70 70),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2942 121),Z4506⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R Z4781 u8 8) u72 72),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1351,Z6000,Z1351,Z1351⟩,⟨Z2411,Z7475,Z2411,Z2411⟩,Z3233⟩,⟨⟨(R u10 Z672 10),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1514,Z6626,Z1514,Z1514⟩,Z2574,Z3760⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z5176,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6917 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2790 120),Z4142⟩,⟨⟨Z1029,Z5506,Z1029,Z1029⟩,⟨Z2170,(R Z7036 u70 70),Z2170,Z2170⟩,(R u121 Z2978 121),(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1101 21),Z5601,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2276,Z7149,Z2276,Z2276⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4802 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1393 91),(R Z6070 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,Z7721,Z2443,Z2443⟩,Z3276⟩,⟨⟨Z700,(R Z4912 u42 42),Z700,Z700⟩,⟨Z1542,Z6732,Z1542,Z1542⟩,Z2644,Z3882⟩,⟨⟨(R u65 Z866 65),(R Z5354 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6945 u70 70),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u120 Z2888 120),Z4308⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4740 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R Z5754 u36 36) u42 42),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2345,Z7362,Z2345,Z2345⟩,Z3158⟩,⟨⟨(R u10 Z576 10),(R (R Z4821 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1429 91),Z6138,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,Z7807,Z2465,Z2465⟩,Z3306⟩,⟨⟨Z744,Z5039,Z744,Z744⟩,⟨(R u27 Z1572 27),Z6833,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u120 Z2684 120),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z926,Z5447,Z926,Z926⟩,⟨(R u37 Z1962 37),(R Z6991 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2930 121),Z4394⟩⟩,⟨⟨⟨Z176,(R (R (R Z4759 u8 8) u42 42) u72 72),Z176,Z176⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5799 u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2380 u102 102),Z7438,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3200⟩,⟨⟨Z648,(R (R (R Z4849 u8 8) u36 36) u72 72),Z648,Z648⟩,⟨Z1502,Z6398,Z1502,Z1502⟩,(R u121 Z2516 121),Z3572⟩,⟨⟨Z770,(R Z5128 u36 36),Z770,Z770⟩,⟨(R u24 Z1626 24),Z6883,(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u101 Z2734 101),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z5478 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),(R Z7024 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2946,(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z300,(R (R Z4785 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1357 u74 74),Z6022,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2421,Z7483,Z2421,Z2421⟩,Z3245⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1518,Z6702,Z1518,Z1518⟩,Z2589,Z3786⟩,⟨⟨Z807,Z5184,Z807,Z807⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R Z6924 u70 70),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,(R Z2804 u102 102),(R Z4154 u42 42)⟩,⟨⟨(R Z1037 u88 88),(R Z5532 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2207,Z7066,Z2207,Z2207⟩,(R u121 Z2982 121),(R Z4600 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),Z5656,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z2291 37),Z7161,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4806 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),(R Z6082 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2447 44),Z7775,(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R (R Z3289 u56 56) u192 192)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4959,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1546,Z6745,Z1546,Z1546⟩,Z2649,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z898,(R Z5379 u36 36),Z898,Z898⟩,⟨(R u37 Z1880 37),(R Z6954 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 Z2896 120),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4744 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,(R Z5767 u36 36),Z1194,Z1194⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7375,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3178⟩,⟨⟨Z596,(R (R Z4826 u8 8) u72 72),Z596,Z596⟩,⟨(R u21 Z1455 21),Z6166,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2475,Z7836,Z2475,Z2475⟩,Z3313⟩,⟨⟨Z753,Z5085,Z753,Z753⟩,⟨(R u91 Z1586 91),Z6858,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 Z2691 120),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z932,Z5457,Z932,Z932⟩,⟨(R u37 Z1972 37),(R Z7005 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2934 121),Z4416⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4766 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5850,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2389,Z7453,Z2389,Z2389⟩,Z3204⟩,⟨⟨Z657,(R (R Z4856 u8 8) u72 72),Z657,Z657⟩,⟨Z1506,Z6580,Z1506,Z1506⟩,Z2537,Z3589⟩,⟨⟨Z774,Z5141,Z774,Z774⟩,⟨Z1644,(R Z6892 u70 70),Z1644,Z1644⟩,Z2771,(R Z4088 u42 42)⟩,⟨⟨(R u24 Z1001 24),Z5488,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u121 Z2106 121),(R Z7028 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2951 57),Z4542⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R u91 Z1380 91),(R Z6029 u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2430 u103 103),Z7488,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3258⟩,⟨⟨Z680,(R (R Z4880 u8 8) u72 72),Z680,Z680⟩,⟨Z1528,(R Z6715 u70 70),Z1528,Z1528⟩,Z2594,Z3859⟩,⟨⟨Z815,Z5215,Z815,Z815⟩,⟨Z1811,(R Z6929 u70 70),Z1811,Z1811⟩,(R (R Z2830 u56 56) u183 183),Z4198⟩,⟨⟨(R u21 Z1044 21),(R Z5545 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2219 u108 108),Z7080,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4628⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23907 ok23907)
