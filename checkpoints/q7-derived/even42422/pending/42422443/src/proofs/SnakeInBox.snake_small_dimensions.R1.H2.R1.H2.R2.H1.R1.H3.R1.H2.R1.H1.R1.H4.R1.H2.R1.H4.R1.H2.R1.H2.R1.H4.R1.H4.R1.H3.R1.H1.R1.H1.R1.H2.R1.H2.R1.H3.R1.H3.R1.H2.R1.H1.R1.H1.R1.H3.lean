import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 8707755005684329529380) (lf 57349)) (node (lf 3154452519) (lf 878300894658461736) (lf 3154452519) (lf 3154452519)) (node (lf 8657575993) (lf 774706007795662878) (lf 8657575993) (lf 8657575993)) (node (lf 16846266603) (lf 1112511166905303108) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 3277149) (lf 1071964470836330564) (lf 1171595)) (node (lf 3154436111) (lf 1008913530995081268) (lf 3154436111) (lf 3154436111)) (node (lf 13758931085) (lf 1080987066341130336) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 7305649320498383061004) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 86871083409438) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 1080981571400237142) (lf 103915996881045) (lf 103915996881045)) (node (lf 778331) (lf 9298194964217533874272) (lf 778331) (lf 778331)) (node (lf 17114833147) (lf 891809492772634638) (lf 17114833147) (lf 17114833147))) (node (node (lf 6375596047) (lf 1134990677303123992) (lf 6375596047) (lf 6375596047)) (node (lf 1548349) (lf 105563586428992) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 1062947928283119636) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089857) (lf 999880487445594132) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1138823) (lf 3522871) (lf 891820490170613828) (lf 1138823)) (node (lf 1333096278779019300) (lf 1144021519011135528) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630403) (lf 810742501396086828) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 108863664685126) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3195245) (lf 1062958372301406278) (lf 1171471)) (node (lf 1071961176731410598) (lf 1008908580441292858) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698602707) (lf 8855446048566051340318) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 846753701128798220) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 105562781081664) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 1135030259721961539) (lf 2023609) (lf 2023609)) (node (lf 1567320846489043028) (lf 98418102992908) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 8658067517) (lf 8707745986390446866446) (lf 8658067517) (lf 8658067517))) (node (node (lf 8191210140077751713934) (lf 107214867234874) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187741) (lf 1008900884195442732) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 98418103189540) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 96767358664730) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 122057602891870) (lf 1409392645)) (node (lf 1342130966160048162) (lf 1116999921515298860) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12027736550504384708614) (lf 1035923582276649006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826572574827) (lf 1071986465699643500) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96766755192972) (lf 3473779) (lf 96766755192972) (lf 96766755192972)) (node (lf 132503030833321) (lf 963877535526600768) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 9298167914032467279916) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 999876089399083020) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 136352529252472) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1117019164512288870) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 1112519959240359948) (lf 140202833862871) (lf 140202833862871)) (node (lf 69827243663455) (lf 6051225691885624573972) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 15235063971) (lf 136349911965816) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 1026943870007279712) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 11812134992) (lf 16040911047) (lf 16040911047)) (node (lf 3293455) (lf 8707755000186771390490) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3244369) (lf 1062952873400860732) (lf 581639)) (node (lf 97318390243469) (lf 1035935128356700206) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695949) (lf 1135009371148746810) (lf 1695949) (lf 1695949)) (node (lf 140203907735727) (lf 7231790286609372577804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 963886881576763476) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 9371954901322555981888) (lf 16711868629) (lf 16711868629)) (node (lf 2040055) (lf 6936669404126758780942) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 837753102903230488) (lf 86322065875085) (lf 86322065875085)) (node (lf 9150449853405299277976) (lf 711652313672171544) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838175) (lf 1062947927880466446) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 96766956404756) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88255274414894044026257412) (lf 963877533244899358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 6641602569237720039448) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664420122792) (lf 999902483382517820) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178785) (lf 96768030146596) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 1071946878650286116) (lf 155655)) (node (lf 11745435815) (lf 954870334661230632) (lf 11745435815) (lf 11745435815)) (node (lf 869299194305118384) (lf 1008893188419354654) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 1071964471440556100) (lf 1941613) (lf 1941613))) (node (node (lf 147337511018500) (lf 3211615) (lf 999906878006476868) (lf 147337511018500)) (node (lf 7449468943) (lf 1080962875944468532) (lf 7449468943) (lf 7449468943)) (node (lf 16040714439) (lf 1135032460892930148) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 8781388846397831544844) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117110136348821) (lf 107213659177000) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1135024766928781398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8255168603) (lf 9298276029010826690656) (lf 8255168603) (lf 8255168603)) (node (lf 17114816747) (lf 1071953477867782158) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421577519247) (lf 86871888715806) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 131951865495664) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162520101) (lf 882803943590625306) (lf 59930162520101) (lf 59930162520101)) (node (lf 116061638510497148122693696) (lf 8707863083279293595668) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1204363) (lf 3178813) (lf 1071964475265761348) (lf 1204363)) (node (lf 101716705222821) (lf 878304193461829676) (lf 101716705222821) (lf 101716705222821)) (node (lf 6778691653) (lf 963864888726962220) (lf 6778691653) (lf 6778691653)) (node (lf 132507057823917) (lf 135804584968272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 148437156880390) (lf 3342701) (lf 122054381387856) (lf 148437156880390)) (node (lf 97318524526761) (lf 1035930178205564986) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852433477) (lf 9298167911833444024360) (lf 7852433477) (lf 7852433477)) (node (lf 1728691) (lf 846753704350023692) (lf 1728691) (lf 1728691))) (node (node (lf 10671546503) (lf 117657408987222) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 1144037463741677664) (lf 1564839) (lf 1564839)) (node (lf 191323345518676) (lf 882803942651101196) (lf 191323345518676) (lf 191323345518676)) (node (lf 114852675792889672658419772) (lf 8191246159524894654478) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092313) (lf 116561320050772) (lf 6510092313) (lf 6510092313)) (node (lf 139100906021045) (lf 864790094165835828) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369543845) (lf 891811143516471332) (lf 15369543845) (lf 15369543845)) (node (lf 3260681) (lf 96767359057946) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 7305793462074738245692) (lf 4630683653)) (node (lf 1417261) (lf 1144021519279570988) (lf 1417261) (lf 1417261)) (node (lf 1035941177349128326) (lf 837768497206870068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574767) (lf 6051171644292049518604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11812348046) (lf 3375481) (lf 11812348046) (lf 11812348046)) (node (lf 106114751733905) (lf 1026926277485690944) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248672278) (lf 9371954891426951331886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 8707863078881247084556) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270064574955216914) (lf 139651064135806) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 8120639529) (lf 1117024658312331376) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 1112473779885522958) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711701987074490430) (lf 8707556838504631844884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 24741763391523) (lf 139648446849150) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401632412) (lf 1144037460319125600) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 130853897633902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195157) (lf 1062934181703188506) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 8781650081564498575420) (lf 10134610055)) (node (lf 130304007577741) (lf 1116999921649516590) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679499) (lf 963886878959517780) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017710) (lf 8707529812508821061644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29138736029715) (lf 3473791) (lf 29138736029715) (lf 29138736029715)) (node (lf 1532083) (lf 1035944471856726100) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 9372026958916594040896) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 8707556835206096961550) (lf 2039929) (lf 2039929))) (node (node (lf 846763051944411276) (lf 954870333587488792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8254890043) (lf 864774701003046936) (lf 8254890043) (lf 8254890043)) (node (lf 8657838175) (lf 78073916481550) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 8707709960891962720276) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517413531813) (lf 1026927928028200990) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 8264916047727113371672) (lf 17114341567) (lf 17114341567)) (node (lf 136355549839528) (lf 1071960077420576828) (lf 136355549839528) (lf 136355549839528)) (node (lf 3326241) (lf 8191201135623248773156) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 8781713118765142343716) (lf 548883)) (node (lf 15503515811) (lf 1026927928699289640) (lf 15503515811) (lf 15503515811)) (node (lf 106115624272048) (lf 774711505353801768) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792478765) (lf 108859637760070) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479126669) (lf 3342687) (lf 999907975236288582) (lf 112710479126669)) (node (lf 97318524477583) (lf 1135006071473012788) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 1117024659453182064) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 891809492638416908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 95667176431662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 1026943873429831776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070875) (lf 9372063014101892137072) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 846754800640425998) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365592731) (lf 94568470110252) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311925) (lf 837756401773658142) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426148) (lf 98416626106394) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227907) (lf 7231862351899992031258) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3309885) (lf 1062958375522631750) (lf 1597587)) (node (lf 828759099802173604) (lf 954870334929666092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026937276964839618) (lf 1116987276057837612) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104127590573) (lf 130849266335795) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 3285391) (lf 8781713150650979549278) (lf 96217938927759)) (node (lf 106114751783081) (lf 1116999922454822970) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 8264952087519248678956) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 8707745985290935238668) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 123158389719136) (lf 1677910037) (lf 1677910037)) (node (lf 2023591) (lf 1117018061242564708) (lf 2023591) (lf 2023591)) (node (lf 69825498701855) (lf 76971183071244) (lf 69825498701855) (lf 69825498701855)) (node (lf 1139548161054703804) (lf 999877188910710798) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 158336117375006) (lf 123158389817440) (lf 158336117375006) (lf 158336117375006)) (node (lf 106115557138605) (lf 1008908580776837178) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074083391570215076) (lf 103366106939452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 7305793443383040573466) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 8781532987974186729532) (lf 13221601413)) (node (lf 4094009357) (lf 878307492130979886) (lf 4094009357) (lf 4094009357)) (node (lf 581701) (lf 864793393506025530) (lf 581701) (lf 581701)) (node (lf 13503521126143666995246) (lf 7305550241306580729868) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 1080969473014235200) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134471) (lf 9371954894725486215220) (lf 14430134471) (lf 14430134471)) (node (lf 16443547861) (lf 1062926486464200716) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 756688309610414104) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1144046256076603504) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 846775145766289422) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578693311) (lf 7231862348601457147924) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 55528894275619) (lf 783713205909569566) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592315) (lf 1144046256412147824) (lf 4362592315) (lf 4362592315)) (node (lf 16712081639) (lf 11812208759) (lf 16712081639) (lf 16712081639)) (node (lf 3326229) (lf 8781650062872800903194) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 1071960073998024764) (lf 13356032135)) (node (lf 130304812884109) (lf 1144021519413788718) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695883) (lf 1080980469271363668) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 7231817308207136849932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182836929063844724740) (lf 3309953) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1117009265149542484) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950489) (lf 8855446078252865290324) (lf 16711950489) (lf 16711950489)) (node (lf 1693423836756623416) (lf 7231862345302922264590) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 846763051944411276) (lf 1026904287253135384) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105016045559963) (lf 1134990678645768216) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838161) (lf 846775146168942612) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 8191237155624174780436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436549) (lf 1134993976845107230) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 8855220865286147522584) (lf 12819226783) (lf 12819226783)) (node (lf 893035) (lf 891820490371940420) (lf 893035) (lf 893035)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 103365904826428) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1116999921246863400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1008898685977493544) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 1062958375723958342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 8707863110767084290118) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 864793392365174842) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1144050655263965304) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1071953477733564428) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 107214464483380) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 1080987068958376032) (lf 1515699) (lf 1515699)) (node (lf 6510305365) (lf 806225706555179020) (lf 6510305365) (lf 6510305365)) (node (lf 8389615725) (lf 846754803861651470) (lf 8389615725) (lf 8389615725))) (node (node (lf 999886538786652302) (lf 107214061928494) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658900734477227950124) (lf 810742500590780460) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15369789605) (lf 1062947928685772826) (lf 15369789605) (lf 15369789605)) (node (lf 3416479) (lf 8781388854094412939290) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3408193) (lf 129754184122448) (lf 106501)) (node (lf 3959808035) (lf 1026927928967725100) (lf 3959808035) (lf 3959808035)) (node (lf 8412670172895966150788) (lf 954858788983832622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007368015970476) (lf 12013535312) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132504104607919) (lf 1144021520219095098) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295802005) (lf 9297996777246626889772) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 8191246158425383026700) (lf 8389566549) (lf 8389566549))) (node (node (lf 466969) (lf 131951060148336) (lf 466969) (lf 466969)) (node (lf 4362543157) (lf 1144039659006836836) (lf 4362543157) (lf 4362543157)) (node (lf 12913153249393756520478) (lf 999897532962947084) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139104597409980) (lf 999877191192526862) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6644080675) (lf 126456924700774) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472877) (lf 1116998270368809024) (lf 139101174472877) (lf 139101174472877)) (node (lf 13208400242012120989734) (lf 108863665078342) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162383) (lf 8781532969282489057306) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3293515) (lf 8707755018878469062716) (lf 1105927)) (node (lf 59927477723173) (lf 1008913530592428078) (lf 59927477723173) (lf 59927477723173)) (node (lf 745539) (lf 1026922980091658298) (lf 745539) (lf 745539)) (node (lf 140203907735787) (lf 639588121490604044) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8855301943827497287824) (lf 1135012668542779456) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430036119) (lf 8412724209487914467392) (lf 14430036119) (lf 14430036119)) (node (lf 991351) (lf 666610815545278478) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 783709907374686232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 1144050657881211000) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 891790799531458574) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148555360443547838) (lf 891809493175287828) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 55528894341157) (lf 878307491057238046) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 810733705034629144) (lf 4228341807) (lf 4228341807)) (node (lf 16175112361) (lf 103359462211635) (lf 16175112361) (lf 16175112361)) (node (lf 3277083) (lf 891809494249029668) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204805) (lf 3539287) (lf 8781541999571487998020) (lf 204805)) (node (lf 1062952877965025420) (lf 954862086377865268) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794187) (lf 1080981568782991446) (lf 1794187) (lf 1794187)) (node (lf 70926084202577) (lf 8781343810401557757964) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10182981059645284720644) (lf 107212585435160) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447589) (lf 1144030866671910996) (lf 103916265447589) (lf 103916265447589)) (node (lf 136353804877976) (lf 8855446079352376918102) (lf 136353804877976) (lf 136353804877976)) (node (lf 8523849851) (lf 8781388847497343172622) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595983) (lf 1080971123154092056) (lf 2080595983) (lf 2080595983)) (node (lf 1126004373065261234) (lf 94568470151212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 106993846205060452603936802) (lf 98416223453204) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926889525345) (lf 891794095449096212) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8412526037914533249156) (lf 878296496611885096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 8265006119719660945432) (lf 1581121) (lf 1581121)) (node (lf 876643) (lf 107764152664132) (lf 876643) (lf 876643)) (node (lf 3457321) (lf 8781532974780047196196) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 8781541981979301953572) (lf 155653)) (node (lf 6912548903) (lf 837761898996252712) (lf 6912548903) (lf 6912548903)) (node (lf 11806492703664705601592) (lf 783713207050420254) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943843) (lf 1062957276212330564) (lf 16040943843) (lf 16040943843))) (node (node (lf 1269899) (lf 3293533) (lf 107760730112068) (lf 1269899)) (node (lf 7449468967) (lf 1026919680415924276) (lf 7449468967) (lf 7449468967)) (node (lf 15906480269) (lf 1117015863360159840) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 738667310071709708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339658901) (lf 86871082819614) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460773) (lf 1117010364661170262) (lf 134702859460773) (lf 134702859460773)) (node (lf 745555) (lf 9150666047623862812768) (lf 745555) (lf 745555)) (node (lf 16980599019) (lf 96766553358350) (lf 16980599019) (lf 16980599019))) (node (node (lf 6375858207) (lf 1135014318682636312) (lf 6375858207) (lf 6375858207)) (node (lf 35738222026805) (lf 116558702706772) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772442787) (lf 1071955127537877012) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 1062930883168305172) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1204359) (lf 3359035) (lf 107763951337540) (lf 1204359)) (node (lf 97318121824421) (lf 783720902490964012) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 837764099160358956) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314358828) (lf 122052099571763) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 25840603750407) (lf 3244397) (lf 1071965571556163654) (lf 25840603750407)) (node (lf 1071953480082833550) (lf 1008913531397734458) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134419) (lf 9371954882630858309662) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 8191201122429109239820) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 107215269789760) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 1135030264486920288) (lf 1564851) (lf 1564851)) (node (lf 191321466421332) (lf 135801498337292) (lf 191321466421332) (lf 191321466421332)) (node (lf 8389566573) (lf 8781532962685419290638) (lf 8389566573) (lf 8389566573))) (node (node (lf 4362330137) (lf 105563586388032) (lf 4362330137) (lf 4362330137)) (node (lf 139101174472891) (lf 1026915282704957484) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676901) (lf 846775147242684452) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 999895884635029530) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 1071986465498316908) (lf 2483134469)) (node (lf 1342130966965370924) (lf 1135001673426501676) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127008023044231) (lf 1116988375569465390) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856929839) (lf 129754385612908) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731948684) (lf 3506547) (lf 9731948684) (lf 9731948684)) (node (lf 106114751766673) (lf 1008911878976176192) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 9371954890327439704108) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980582645) (lf 1062926485121794060) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738740763) (lf 138548129915004) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543129) (lf 1135033563021803622) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 98415686975500) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634747998) (lf 7231817312605183361044) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15235080355) (lf 136352529350776) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 1080987065535823968) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 16577331280) (lf 16040911015) (lf 16040911015)) (node (lf 3326223) (lf 8781541976481743814682) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3260753) (lf 1071960072789819452) (lf 1543626759)) (node (lf 130304007577765) (lf 1080959577409585198) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679555) (lf 1144016570403504186) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 7305577262904345001996) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 9298185939426093072448) (lf 14430150809) (lf 14430150809)) (node (lf 2089207) (lf 7231817309306648477710) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186389) (lf 878304192119652376) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 774702708455473176) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1071955127135223822) (lf 794719) (lf 794719)) (node (lf 70927023841377) (lf 7231970434992514236436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044227608580) (lf 1008893184392585246) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 6862963498122637312024) (lf 12953575611) (lf 12953575611)) (node (lf 131956832239784) (lf 1112511166368432188) (lf 131956832239784) (lf 131956832239784)) (node (lf 3211553) (lf 7231970443788607258660) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3440943) (lf 90168544067620) (lf 286727)) (node (lf 11342766215) (lf 1008898684836642856) (lf 11342766215) (lf 11342766215)) (node (lf 869299194305118384) (lf 1080950782457413662) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 68727060930667) (lf 1112519962998456388) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 17985536013) (lf 3277151) (lf 8781713136357328388164) (lf 17985536013)) (node (lf 61026049777679) (lf 1080971125033140276) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893165199) (lf 1080990364876013670) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 738667313292935180) (lf 958547) (lf 958547))) (node (node (lf 6641530511650192507012) (lf 94567664803884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 1144031962425442390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 9372063005305799114848) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 96766553751566) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218076311) (lf 107212988186654) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 136349912006776) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745918501) (lf 891797393312735258) (lf 64328745918501) (lf 64328745918501)) (node (lf 116061638501487749844697152) (lf 8781650059574266019860) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335435) (lf 3195197) (lf 107763951730756) (lf 1335435)) (node (lf 11879653541) (lf 864785695783780396) (lf 11879653541) (lf 11879653541)) (node (lf 11953940565910645915652) (lf 1008900885000749100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 129754385449040) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 148437157003279) (lf 3162479) (lf 1071986461069115472) (lf 148437157003279)) (node (lf 106114751783085) (lf 1080966174479351866) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704818709) (lf 9371954888128416448552) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 7305793435686459179020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 117660831580246) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 1035953271707844708) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 1112496869495832588) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 8707754993589701623822) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 158333969612824) (lf 117658214293590) (lf 158333969612824) (lf 158333969612824)) (node (lf 103916399599773) (lf 1008905282241953844) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079493) (lf 98417297195044) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326217) (lf 7231970438291049119770) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 882808886426894396) (lf 4630814725)) (node (lf 4094009381) (lf 810743599766863918) (lf 4094009381) (lf 4094009381)) (node (lf 1035945575395639430) (lf 864790094971142196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324271) (lf 792711609138135052) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11812348044) (lf 3408249) (lf 11812348044) (lf 11812348044)) (node (lf 132504104607913) (lf 1026927930309902400) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104419007622332438) (lf 8265006135112823734324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 8781650055176219508748) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270064576834289691) (lf 85772108652568) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8120639513) (lf 1117024662070427760) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 806234502782550030) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457101795695841518534718) (lf 8781343814799604269076) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29139809902627) (lf 139651064234110) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298010295745849426076) (lf 1080989264559079524) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16175128805) (lf 135805659381870) (lf 16175128805) (lf 16175128805)) (node (lf 3227925) (lf 1071941381092147226) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 999902479959965756) (lf 11208351879)) (node (lf 103915460010125) (lf 1135002772938129454) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695939) (lf 1008922875233304660) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 8781316788803793485836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466531) (lf 1035944475614822484) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 9298276011418640646208) (lf 16711950549) (lf 16711950549)) (node (lf 1693423836756623476) (lf 8781343811501069385742) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 86321998758028) (lf 963853892469833752) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341787) (lf 1008889889079164952) (lf 4228341787) (lf 4228341787)) (node (lf 8657838161) (lf 806229005626982420) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808577) (lf 846758102396534804) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905692598437) (lf 1080950781316562974) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 8412490000317058220056) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 103366106546236) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 8707709969688055742500) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 1062939680603734052) (lf 548899)) (node (lf 11745419399) (lf 1035935127954047016) (lf 11745419399) (lf 11745419399)) (node (lf 106115490054320) (lf 783718704608559144) (lf 106115490054320) (lf 106115490054320)) (node (lf 68727060930661) (lf 135802974240838) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112711552868493) (lf 3514795) (lf 1062958370958999622) (lf 112711552868493)) (node (lf 131403519221927) (lf 1135014320561684532) (lf 131403519221927) (lf 131403519221927)) (node (lf 7584096337) (lf 1135039057962696816) (lf 7584096337) (lf 7584096337)) (node (lf 2023669) (lf 96766419140620) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 95667175841838) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466967) (lf 1035951068926492768) (lf 466967) (lf 466967)) (node (lf 14698569883) (lf 9372081028500401651824) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 8191201123528620867598) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 94568469520428) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 1008893187614048286) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604253569890156580) (lf 135800021450778) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260675) (lf 7305649328194964455450) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3326269) (lf 1071965574777389126) (lf 1597603)) (node (lf 3959808045) (lf 1008900883859898412) (lf 3959808045) (lf 3959808045)) (node (lf 954875284410613892) (lf 1135001674567352364) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9298240007368016167116) (lf 130853897093200) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113810124972175) (lf 3309935) (lf 1062971566440939614) (lf 113810124972175)) (node (lf 97318524493969) (lf 1135009370007896122) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916693) (lf 9297969755648862617644) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 8781532961585907662860) (lf 8121131093) (lf 8121131093))) (node (node (lf 204823) (lf 125353990381668) (lf 204823) (lf 204823)) (node (lf 2023575) (lf 1117018065000661092) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 98415686582284) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105000128700) (lf 1062927584633421838) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 158336117375000) (lf 125354795688036) (lf 158336117375000) (lf 158336117375000)) (node (lf 106115557138589) (lf 1135009370343440442) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 135802303938620) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 882790194729222170) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 882808889648119868) (lf 11074183301)) (node (lf 7315365933) (lf 954870335063883822) (lf 7315365933) (lf 7315365933)) (node (lf 663623) (lf 954865386053599290) (lf 663623) (lf 663623)) (node (lf 13503584177088541573166) (lf 639588118269378572) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827497320616) (lf 1080971125838446656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134423) (lf 8265006138411358617658) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 1071933685718958092) (lf 16443547829) (lf 16443547829))) (node (node (lf 120407194837147) (lf 878294296514854936) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 1144046259834699888) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 882803942785318926) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 738671708118220820) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 810734803673841694) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1135043455203901560) (lf 4362592303) (lf 4362592303)) (node (lf 16175128745) (lf 16577331328) (lf 16175128745) (lf 16175128745)) (node (lf 3162395) (lf 8781713113267584204826) (lf 3162395) (lf 3162395)))) (node (node (node (lf 891803995751956615) (lf 3424599) (lf 891820483728162884) (lf 891803995751956615)) (node (lf 846773498580074636) (lf 837768496066019380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794243) (lf 1117009266290393172) (lf 1794243) (lf 1794243)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 125353654517827) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 1117009268907638868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354475983060) (lf 9298167936022699835476) (lf 136354475983060) (lf 136354475983060)) (node (lf 2040053) (lf 7305649321597894688782) (lf 2040053) (lf 2040053))) (node (node (lf 103364630315148) (lf 1026927927625547800) (lf 103364630315148) (lf 103364630315148)) (node (lf 138001528627387) (lf 1143997877900525592) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843422) (lf 882803943187972116) (lf 1843422) (lf 1843422)) (node (lf 70926889590897) (lf 8707745989688981749780) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6641602578041397330052) (lf 1135014319085289502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 6862999526919656341528) (lf 17114325167) (lf 17114325167)) (node (lf 7449960547) (lf 891820486345408580) (lf 7449960547) (lf 7449960547)) (node (lf 3326245) (lf 882795692287361060) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 999902483181191228) (lf 1204357)) (node (lf 1384489) (lf 1134999474403246120) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1080956280015552552) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1112518863621029958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 8781650087062056714310) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 878307492936286266) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1144052854287220860) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 96766419533836) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 102264246198330) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 1117015862219309152) (lf 1564857) (lf 1564857)) (node (lf 8389402715) (lf 806229005090111500) (lf 8389402715) (lf 8389402715)) (node (lf 8658067573) (lf 7305793436785970806798) (lf 8658067573) (lf 8658067573))) (node (node (lf 999903581552459926) (lf 98966516621364) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11658900736126696718380) (lf 837764098355052588) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 130307497681093) (lf 1071955127940530202) (lf 130307497681093) (lf 130307497681093)) (node (lf 3482023) (lf 846773497304154138) (lf 3482023) (lf 3482023)))) (node (node (node (lf 172037) (lf 3440961) (lf 130853695766608) (lf 172037)) (node (lf 7181033507) (lf 1080958477897957420) (lf 7181033507) (lf 7181033507)) (node (lf 1630279) (lf 963865988238589998) (lf 1630279) (lf 1630279)) (node (lf 9298226494919463764140) (lf 16576938064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600842271574581174410) (lf 3359091) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 132503030849681) (lf 954868683447631936) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416725) (lf 8265006130714777223212) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 8707754992490189996044) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 131951059927107) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 1144039662764933220) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932669026334) (lf 1062947927746248716) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 2089087) (lf 8781713106670514438158) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 131951865454704) (lf 319523) (lf 319523)) (node (lf 139101174472861) (lf 1135012668878323776) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911075) (lf 108863463284806) (lf 16040911075) (lf 16040911075)) (node (lf 3211535) (lf 882790197950447642) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3342667) (lf 8781541995173441486908) (lf 122887)) (node (lf 59926403915789) (lf 1026916381881040942) (lf 59926403915789) (lf 59926403915789)) (node (lf 876611) (lf 1035930179346415674) (lf 876611) (lf 876611)) (node (lf 140203907735783) (lf 6051198665889813790732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 1135014321366990912) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 118211661586583) (lf 8855446067257749012544) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 8707529813608332689422) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 878297595049787416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 1144052853146370172) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1112497969141694478) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148553160883421374) (lf 96766956011540) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88253503491431971867082756) (lf 954849991749959710) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 837755302798901272) (lf 4228341791) (lf 4228341791)) (node (lf 16711983273) (lf 103366106153020) (lf 16711983273) (lf 16711983273)) (node (lf 3293467) (lf 96768029753380) (lf 3293467) (lf 3293467)))) (node (node (node (lf 335897) (lf 3178845) (lf 891820486949388356) (lf 335897)) (node (lf 1062952877763625100) (lf 954870335466537012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925259) (lf 1135024764311535702) (lf 1925259) (lf 1925259)) (node (lf 70926084186193) (lf 792723703766220812) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516071190675) (lf 10470162571) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 1008923977362178134) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475983000) (lf 9298167937122211463254) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615675) (lf 738668412804562958) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596059) (lf 1116976279800709144) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029082) (lf 95667981778990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 81371847065620) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525313) (lf 8707754996888236507156) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8412526040113556504708) (lf 783718703467708456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575999) (lf 8265096191712208519192) (lf 8657575999) (lf 8657575999)) (node (lf 1007723) (lf 107760126132292) (lf 1007723) (lf 1007723)) (node (lf 3522857) (lf 882795695508586532) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 999889283538616356) (lf 286725)) (node (lf 6912598055) (lf 864783496760524840) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421873) (lf 837756402578964510) (lf 106115691421873) (lf 106115691421873)) (node (lf 16846282987) (lf 1071964470836232243) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3342685) (lf 8707863109667572662340) (lf 1155085)) (node (lf 4228243471) (lf 1026927929504596020) (lf 4228243471) (lf 4228243471)) (node (lf 129756131000460) (lf 1135030261869674592) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175194289) (lf 8191093036038052151308) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190661) (lf 107212988088350) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 1117010368419266646) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007707) (lf 9298240000213807661152) (lf 1007707) (lf 1007707)) (node (lf 16980599003) (lf 999895883829723150) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882915343) (lf 1143997877564981272) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 123155772473440) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 806234503587856410) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926084087873) (lf 1071938082557263892) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335431) (lf 3440955) (lf 999906881227702340) (lf 1335431)) (node (lf 11342766245) (lf 878297596391964716) (lf 11342766245) (lf 11342766245)) (node (lf 1859779) (lf 864785696924631084) (lf 1859779) (lf 1859779)) (node (lf 139104127639781) (lf 122057803939920) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1215997190170861574) (lf 3260781) (lf 1062971565098647632) (lf 1215997190170861574)) (node (lf 1071961176731410574) (lf 1026922978950807610) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 8265006128515753967656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 8707709956493916209164) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 116557897359444) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 1144037459983581280) (lf 1466535) (lf 1466535)) (node (lf 191323345518682) (lf 846775145632071692) (lf 191323345518682) (lf 191323345518682)) (node (lf 8389566525) (lf 882783600880680974) (lf 8389566525) (lf 8389566525))) (node (node (lf 6509813785) (lf 107215269888064) (lf 6509813785) (lf 6509813785)) (node (lf 103916399665325) (lf 1135001673762045996) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547845) (lf 1112492473059868708) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 1062946279418331162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 129754184286316) (lf 4630618117)) (node (lf 1342130966965354530) (lf 1135014320024813612) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1035945575865442498) (lf 1135002774078980142) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 69826572574823) (lf 5460875833932270125068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96766755192972) (lf 3539315) (lf 96766755192972) (lf 96766755192972)) (node (lf 132504104607917) (lf 1008911876090257472) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 8855446057362144362542) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 1071933684510752780) (lf 16712114405) (lf 16712114405))) (node (node (lf 50031738707987) (lf 138551552508028) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120705081) (lf 1144040758518464614) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862863) (lf 806225706689396750) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747966) (lf 7305604288900155785236) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1017911383462019235) (lf 138548935221372) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7084401006900703232156) (lf 1117015862554853472) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15503777959) (lf 122057804611678) (lf 15503777959) (lf 15503777959)) (node (lf 3490067) (lf 891797397205205018) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 103362683600956) (lf 2617368583)) (node (lf 103915728511117) (lf 1080971124630487086) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794253) (lf 1008911880117026880) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 666609716033650700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 1026937272601968724) (lf 417811) (lf 417811)) (node (lf 16711950551) (lf 9150666030031676768320) (lf 16711950551) (lf 16711950551)) (node (lf 2023655) (lf 7305604285601620901902) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 864774700667502616) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228358203) (lf 810731505474502680) (lf 4228358203) (lf 4228358203)) (node (lf 70925010329681) (lf 1112519959374577678) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 846758099175309332) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517413499043) (lf 1008913529518686238) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 7084324427007554584600) (lf 12953575599) (lf 12953575599)) (node (lf 136354878750888) (lf 1062952878165819452) (lf 136354878750888) (lf 136354878750888)) (node (lf 3277089) (lf 7305757420083579682852) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 8707863092075386617892) (lf 548871)) (node (lf 15503532199) (lf 1008913530189774888) (lf 15503532199) (lf 15503532199)) (node (lf 106115624304824) (lf 1134993977985957918) (lf 106115624304824) (lf 106115624304824)) (node (lf 68726792478821) (lf 108857020432435) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 147337511018500) (lf 3293535) (lf 1062957272789778500) (lf 147337511018500)) (node (lf 61027123585039) (lf 1116991672963498036) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040845519) (lf 1135033560404557926) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 846773496364630028) (lf 1007699) (lf 1007699))) (node (node (lf 7822122132367603810436) (lf 94567664214060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 1144031966183538774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 9372081019704308629600) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 7231970431693979353102) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014032031887) (lf 92369446854696) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 138548935262332) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162274341) (lf 891811142845382682) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162371) (lf 8781713109969049321492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3244349) (lf 108863462965318) (lf 1597579)) (node (lf 12416524453) (lf 864785690951942188) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 1026915283510263852) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057627309) (lf 129750358917200) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1215997190170861574) (lf 3211631) (lf 129750962896976) (lf 1215997190170861574)) (node (lf 97318524526737) (lf 1080971125435793466) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852433429) (lf 6862999537914772619308) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 882782498147827724) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 123154967126112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 1080989264223535204) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 891811141905858572) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 8781541969884674048014) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 158336117096472) (lf 117660831678550) (lf 158336117096472) (lf 158336117096472)) (node (lf 139100906021037) (lf 1135006071808557108) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497435301) (lf 135800692539428) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 846761397710192666) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8191237177614407335996) (lf 10000375941)) (node (lf 3020201997) (lf 878300895061114926) (lf 3020201997) (lf 3020201997)) (node (lf 8486466157489704943750) (lf 1008905283047260212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 6936615359831718608908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 1035933476740448320) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104422856248573974) (lf 8855446060660679245876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 999876091680899084) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270064576834265106) (lf 107212853936152) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12953526453) (lf 1135039056821846128) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 98418103009294) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 693635715065659412) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528088969251) (lf 756691608145297438) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 1117024658647875696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16711999717) (lf 11812208691) (lf 16711999717) (lf 16711999717)) (node (lf 3277077) (lf 84670985928730) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 8781713131959281877052) (lf 13355835527)) (node (lf 130304812884133) (lf 1135014320159031342) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794255) (lf 1026937273742819412) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 666609719254876172) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122323) (lf 3178881) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466515) (lf 1080980468130512980) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 9372062987713613070400) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515448) (lf 693632416530776078) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103364630364308) (lf 1008889885857701912) (lf 103364630364308) (lf 103364630364308)) (node (lf 8254873627) (lf 1080947483117223960) (lf 8254873627) (lf 8254873627)) (node (lf 794705) (lf 806234503185203220) (lf 794705) (lf 794705)) (node (lf 70927023743073) (lf 7305793440084505690132) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 125906229469349) (lf 1080971123556745246) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 9297933715856727310360) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 135802303545404) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 8781496945983028166692) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 882808892869345340) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 1080956278874701864) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 837761900137103400) (lf 1597507) (lf 1597507)) (node (lf 62129722662957) (lf 999907980940656710) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112711552966797) (lf 3309923) (lf 1071965570347958342) (lf 112711552966797)) (node (lf 105015240155279) (lf 1144013270727770164) (lf 105015240155279) (lf 105015240155279)) (node (lf 184725470445649) (lf 1144046257217454192) (lf 184725470445649) (lf 184725470445649)) (node (lf 2056437) (lf 999895883695505420) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 107214061830190) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417815) (lf 1080987065200279648) (lf 417815) (lf 417815)) (node (lf 16846119067) (lf 9372081032898448162936) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 8707709957593427836942) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 107213927710764) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 1080956279210246184) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906676963) (lf 999897533902471194) (lf 15906676963) (lf 15906676963)) (node (lf 3318163) (lf 738675006653104154) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 108863463358534) (lf 7158066364012550996100)) (node (lf 3959791651) (lf 1008913530458210348) (lf 3959791651) (lf 3959791651)) (node (lf 1026932878448541828) (lf 1144008873822109740) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298240007368016167084) (lf 130849870561360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 1071978765695696990) (lf 6420178585566483398790)) (node (lf 132503030849705) (lf 1135014320964337722) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 7084387488397454164012) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131061) (lf 882782501369053196) (lf 8121131061) (lf 8121131061))) (node (node (lf 204821) (lf 125357412974692) (lf 204821) (lf 204821)) (node (lf 9076653869361316282518) (lf 1135032459752079460) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 76973800554508) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105000063164) (lf 1071934784022380558) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1335331) (lf 125357413072996) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 1008911879311720512) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400242012121219110) (lf 107764153450564) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293453) (lf 8191237158922709663770) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 891816085681651772) (lf 13221666949)) (node (lf 7315234829) (lf 963865987097739310) (lf 7315234829) (lf 7315234829)) (node (lf 663621) (lf 963872585308356666) (lf 663621) (lf 663621)) (node (lf 13503584177088541540398) (lf 8707502790911056789516) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1116998270033264704) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038151) (lf 8855446063959214129210) (lf 14967038151) (lf 14967038151)) (node (lf 16443416757) (lf 7231790287708884205582) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008776339) (lf 774702708119928856) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526441) (lf 1135043458626453624) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1112496869630050318) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678942) (lf 846773496901500948) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528357437477) (lf 837756401438113822) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 1144050654458658936) (lf 4362592287) (lf 4362592287)) (node (lf 16711999657) (lf 882808893070671932) (lf 16711999657) (lf 16711999657)) (node (lf 3195163) (lf 1071941382300352538) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204807) (lf 3473751) (lf 8191246189211708604484) (lf 204807)) (node (lf 1062952877965025444) (lf 864790093830291508) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925315) (lf 1135023664799907924) (lf 1925315) (lf 1925315)) (node (lf 70926084202605) (lf 693631313797922828) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981059645284720658) (lf 83572548526104) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 93091568025198314593337364) (lf 1135023667417153620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159665344664) (lf 9298185950421209350228) (lf 123159665344664) (lf 123159665344664)) (node (lf 2039993) (lf 738668409583337486) (lf 2039993) (lf 2039993))) (node (node (lf 1302559) (lf 1035911486507892760) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 86871888756766) (lf 138001394393243) (lf 138001394393243)) (node (lf 1859683) (lf 891811142442729492) (lf 1859683) (lf 1859683)) (node (lf 70926889590881) (lf 8781532965983954173972) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8412526040113757855906) (lf 1144021518340046878) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 9297969744653746339864) (lf 17114325151) (lf 17114325151)) (node (lf 8255299691) (lf 1112497972765573188) (lf 8255299691) (lf 8255299691)) (node (lf 3375401) (lf 8191237164420267802660) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1071960077219250236) (lf 1335429)) (node (lf 2751782949) (lf 1135014319756378152) (lf 2751782949) (lf 2751782949)) (node (lf 811075) (lf 1134999475544096808) (lf 811075) (lf 811075)) (node (lf 13429734148749317144620) (lf 1071965574978715718) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7527046286980976582794) (lf 3457383) (lf 999907977518104646) (lf 7527046286980976582794)) (node (lf 131404458745999) (lf 954870335869190202) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 6862963501421172195358) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 7231970430594467725324) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 102264245608506) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 1117015865977405536) (lf 1515687) (lf 1515687)) (node (lf 8389353557) (lf 1112473779751305228) (lf 8389353557) (lf 8389353557)) (node (lf 8658067565) (lf 882783597659455502) (lf 8658067565) (lf 8658067565))) (node (node (lf 999903581552459918) (lf 107214464581684) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187765) (lf 864785696119324716) (lf 106115557187765) (lf 106115557187765)) (node (lf 125909316706469) (lf 1112519960179884058) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 882802294323183642) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3473729) (lf 11812208720) (lf 303109)) (node (lf 7181131823) (lf 1080971124496269356) (lf 7181131823) (lf 7181131823)) (node (lf 6912925767) (lf 1008901984512376878) (lf 6912925767) (lf 6912925767)) (node (lf 9298240007367613317292) (lf 1062971569863491678) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600842271574514024582) (lf 3391859) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751766697) (lf 954870336271843392) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 9298023798844391161900) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 8781541968785162420236) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 131954482741360) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 1080990367493259366) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932668993566) (lf 1112518859728715788) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023726687) (lf 1062927585975828494) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 811043) (lf 131951865233475) (lf 811043) (lf 811043)) (node (lf 103915996946589) (lf 1144019868133081152) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007367) (lf 135802975027270) (lf 15504007367) (lf 15504007367)) (node (lf 3244303) (lf 891797393983979546) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3178833) (lf 891816088902877244) (lf 188423)) (node (lf 59927477723149) (lf 1026927929101942830) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 1080966175620202554) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 792714907673067532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1144019867797536832) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 8781316789903305113614) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 810731505138958360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 1144052856904466556) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 98415820800014) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 999895884232376340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 954870333990141982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 1008892088639291416) (lf 8523341883) (lf 8523341883)) (node (lf 16712081577) (lf 103362079621180) (lf 16712081577) (lf 16712081577)) (node (lf 3326235) (lf 999895885306118180) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188972293469028356) (lf 3195229) (lf 999906875724660804) (lf 1188972293469028356)) (node (lf 8707709976289488437388) (lf 963869285632622644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478226382986) (lf 1144031963566293078) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1657395039200723052) (lf 6936714439023520940044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516339626131) (lf 10470162499) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 1026938375871692886) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354475966616) (lf 9150621006130030886998) (lf 136354475966616) (lf 136354475966616)) (node (lf 8523833403) (lf 846773496498847758) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080563215) (lf 1116999920173121560) (lf 2080563215) (lf 2080563215)) (node (lf 1126003273486450842) (lf 98966516662324) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772459235) (lf 135799618797588) (lf 15772459235) (lf 15772459235)) (node (lf 70926889394241) (lf 8781541973183208931348) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113757855876) (lf 878297596123529256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362575929) (lf 8855446045267516456984) (lf 4362575929) (lf 4362575929)) (node (lf 16040960235) (lf 135802840023108) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 891802891542118436) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 1062939679261327396) (lf 548869)) (node (lf 11342766243) (lf 878307491728326696) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 963857192145567774) (lf 106115557171377) (lf 106115557171377)) (node (lf 1126030764565946594) (lf 1071964475467087940) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 17985282052) (lf 3162463) (lf 8781650085962545086532) (lf 17985282052)) (node (lf 7449600047) (lf 1035926879670681652) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1144037461124431968) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 8707601870102859120652) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136316053) (lf 92368641548328) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 1135024763170685014) (lf 134702322458773) (lf 134702322458773)) (node (lf 745499) (lf 9372026976508780085344) (lf 745499) (lf 745499)) (node (lf 16980598971) (lf 1062946278613024782) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572064459407374) (lf 1144021517937393688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311931) (lf 125354795728996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 846775146571595802) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148659695712) (lf 81372451045396) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1062957276011003972) (lf 1597575)) (node (lf 11879653543) (lf 878300894926897196) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 954857689472204844) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 122053777408080) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 148436083138566) (lf 3309933) (lf 1071978764487606352) (lf 148436083138566)) (node (lf 1071961176664227982) (lf 1026927929907249210) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 8855446054063609479208) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 8781496932788888633356) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 116561319952468) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 1144037459110920259) (lf 1466519) (lf 1466519)) (node (lf 191323345469524) (lf 1112492471449255948) (lf 191323345469524) (lf 191323345469524)) (node (lf 8389500989) (lf 891790796914212878) (lf 8389500989) (lf 8389500989))) (node (node (lf 6510092319) (lf 116558702665812) (lf 6510092319) (lf 6510092319)) (node (lf 103916399665309) (lf 837768496401563700) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547813) (lf 1112496871106445348) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 1071953478673088538) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 130853695914094) (lf 2483200005)) (node (lf 1342130966965370914) (lf 1144008872681259052) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 963883583311200390) (lf 1144009973333737518) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856897071) (lf 5682236762817187397644) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96766755192972) (lf 3252619) (lf 96766755192972) (lf 96766755192972)) (node (lf 132503030833297) (lf 1008913531800387648) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672326) (lf 9298167915131978907694) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114389) (lf 76974404534284) (lf 16712114389) (lf 16712114389))) (node (node (lf 1270046982769172498) (lf 139647641542782) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3825541145) (lf 1144040762276560998) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 806229005224329230) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 693635711844433940) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 138551552606332) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 1135030261064368224) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 129754386006124) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 999883785980477466) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 8707863105269526151228) (lf 4764852231)) (node (lf 130304812916909) (lf 1116988374428614702) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 1135012669683630144) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 8191020978444014092300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 1026937276360065108) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 9298239982621621616704) (lf 15101255833) (lf 15101255833)) (node (lf 2023639) (lf 693632413309550606) (lf 2023639) (lf 2023639))) (node (node (lf 103914386137229) (lf 878307490654584856) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124059) (lf 837753103238774808) (lf 4094124059) (lf 4094124059)) (node (lf 6510338129) (lf 98415821193230) (lf 6510338129) (lf 6510338129)) (node (lf 70927023808625) (lf 8191201126827155750932) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229436579) (lf 1026907585788018718) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 7822194189957278826520) (lf 12953575583) (lf 12953575583)) (node (lf 136355549855912) (lf 1112518862949941308) (lf 136355549855912) (lf 136355549855912)) (node (lf 3293473) (lf 846766895268331556) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 8781650068370359042084) (lf 286739)) (node (lf 11745419427) (lf 1026913083346157608) (lf 11745419427) (lf 11745419427)) (node (lf 106115624304816) (lf 1144001177240715294) (lf 106115624304816) (lf 106115624304816)) (node (lf 59930565189677) (lf 108863664291910) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 95118293082253) (lf 3318163) (lf 1071964472044535876) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 1116999922052169780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972559) (lf 1144040759659315302) (lf 14966972559) (lf 14966972559)) (node (lf 811091) (lf 882802293383659532) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309074) (lf 107213927612460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 1026943869671735392) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846151899) (lf 9298276037806919712880) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 7305757407988951777294) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606218076303) (lf 107213659275304) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 774706006990356510) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418382426180) (lf 1112497969947000858) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195139) (lf 6936714446720102334490) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3277117) (lf 999907980739330118) (lf 1335443)) (node (lf 12416589993) (lf 878307491996762156) (lf 12416589993) (lf 12416589993)) (node (lf 125907840311429) (lf 1080958479038808108) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104127590605) (lf 135805524607056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 3260783) (lf 130850474541136) (lf 96216999387271)) (node (lf 132503030849709) (lf 1116994971498381370) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308434414017740820) (lf 7084360466799689891884) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 8191237151226128269324) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 123154966773827) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1080989267981631588) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 1112497969007476748) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105000128748) (lf 891790800135438350) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1297089473536049176) (lf 123155772432480) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139100906021021) (lf 864793392700719162) (lf 139100906021021) (lf 139100906021021)) (node (lf 134705543946405) (lf 999897534573559844) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 846761400931418138) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8707746011679214305340) (lf 11074117765)) (node (lf 7315234853) (lf 864786795295408174) (lf 7315234853) (lf 7315234853)) (node (lf 5436399685) (lf 1135006072613863476) (lf 5436399685) (lf 5436399685)) (node (lf 13503584177088541573222) (lf 7231763265011608305676) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 1035935129564659776) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038163) (lf 9298167918430513791028) (lf 14967038163) (lf 14967038163)) (node (lf 16980549813) (lf 8781713105571002810380) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421711769747) (lf 711652313336627224) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 1135039060579942512) (lf 12416622761) (lf 12416622761)) (node (lf 140202699514015) (lf 135801498353678) (lf 140202699514015) (lf 140202699514015)) (node (lf 140204578824383) (lf 6936714443421567451156) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078338083) (lf 878294296917508126) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564735) (lf 1135039057157390448) (lf 1564735) (lf 1564735)) (node (lf 15504023721) (lf 12013928576) (lf 15504023721) (lf 15504023721)) (node (lf 3293461) (lf 8707863086577828479002) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 1062952874743267388) (lf 13355901063)) (node (lf 130303739076749) (lf 1144009972192886830) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925327) (lf 1035944472997576788) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 792718206208000012) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801155093) (lf 3211649) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1080980471888609364) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 9372081002112122585152) (lf 16711852185) (lf 16711852185)) (node (lf 1693419988264583224) (lf 6936714440123032567822) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 103364630364300) (lf 1008913529116033048) (lf 103364630364300) (lf 103364630364300)) (node (lf 94905178124558541550665754) (lf 1116976280136253464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1056865) (lf 98418103058452) (lf 1056865) (lf 1056865)) (node (lf 70927023743041) (lf 882786896194338836) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229502117) (lf 1116999920575774750) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 8264925054926368129048) (lf 17114325179) (lf 17114325179)) (node (lf 8255283307) (lf 891820483057057843) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 846766898489557028) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 891816092124102716) (lf 1106053)) (node (lf 15503515783) (lf 1080971124227833896) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 954855490448949288) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 1112511167039520838) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 108860241739846) (lf 6346382602072256233604)) (node (lf 131404458762415) (lf 1144021519816441908) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1135043456009207928) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1062946278478807052) (lf 2007251) (lf 2007251))) (node (node (lf 1677910035) (lf 98965711314996) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123072213014) (lf 1080987063388209219) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1126021967331868826) (lf 806222408020246540) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067579) (lf 8781496933888400261134) (lf 8658067579) (lf 8658067579))) (node (node (lf 855771350710796430) (lf 95667981738030) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11658900736126696767532) (lf 783720902826508332) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15369789637) (lf 1112511164086730778) (lf 15369789637) (lf 15369789637)) (node (lf 3326211) (lf 8191093043734633545754) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3375425) (lf 122057602613328) (lf 1089541)) (node (lf 7181131821) (lf 1026915282369413164) (lf 7181131821) (lf 7181131821)) (node (lf 1026937276495052932) (lf 837765198671986734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855504637150434525356) (lf 135805658841168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 1071986462277091436) (lf 7600770206283894702214)) (node (lf 106114751783057) (lf 1144016569262653498) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 8264979109117012951084) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 891789697402585100) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 126453502009446) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1135032463510175844) (lf 1515577) (lf 1515577)) (node (lf 12913288357932669026390) (lf 135799081926668) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1139548161054703804) (lf 78073916162062) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 126454307315814) (lf 303139) (lf 303139)) (node (lf 106115557073053) (lf 1080969473349779520) (lf 106115557073053) (lf 106115557073053)) (node (lf 13208400238163494748198) (lf 108863462883379) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326221) (lf 8707745992987516633114) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 8191246184813662093372) (lf 13221798021)) (node (lf 33538124849165) (lf 1008901983371526190) (lf 33538124849165) (lf 33538124849165)) (node (lf 180325276237892) (lf 1008908581582143546) (lf 180325276237892) (lf 180325276237892)) (node (lf 13503584176538450182190) (lf 8781289767206029213708) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497320592) (lf 1116999922857476160) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967038103) (lf 9371954898024021098554) (lf 14967038103) (lf 14967038103)) (node (lf 9298276040562678857908) (lf 7305577264003856629774) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 878296495538143256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 1144050654123114616) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 891790796242968590) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443678910) (lf 882802293920530452) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528894308389) (lf 864777999202385950) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 774704908015599640) (lf 8523358271) (lf 8523358271)) (node (lf 16712081637) (lf 891816092325429308) (lf 16712081637) (lf 16712081637)) (node (lf 3244315) (lf 882802294994272292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335879) (lf 3490135) (lf 8707755023276515573828) (lf 335879)) (node (lf 1062946280693858444) (lf 878307492533633076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925339) (lf 1008923974744932438) (lf 1925339) (lf 1925339)) (node (lf 62129856946257) (lf 8707556834106585333772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645083369476) (lf 83572547936280) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568007182266614972436) (lf 1144030862913814612) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867253227672) (lf 9298239993616737894484) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 8707601871202370748430) (lf 2056315) (lf 2056315))) (node (node (lf 2080595991) (lf 1080947482781679640) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 92369446895656) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913040483) (lf 81369229582356) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 882786899415564308) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412490009117514285188) (lf 774711504212951080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751483038) (lf 8264979098121896673304) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 909419) (lf 107757508788275) (lf 909419) (lf 909419)) (node (lf 3408169) (lf 8707745998485074772004) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 103365905219644) (lf 1597573)) (node (lf 3825541157) (lf 1144006673658003496) (lf 3825541157) (lf 3825541157)) (node (lf 1614019) (lf 783720903631814700) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 1112519963132674118) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7527046286980775231620) (lf 3178861) (lf 8781713137456840015942) (lf 7527046286980775231620)) (node (lf 855780697969049742) (lf 963872584167505978) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916691) (lf 8264916051025648255006) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 7305757406889440149516) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 107214867136570) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 1135030260728823904) (lf 1515671) (lf 1515671)) (node (lf 8389402709) (lf 1112479277309526028) (lf 8389402709) (lf 8389402709)) (node (lf 70926889492541) (lf 8191237152325639897102) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552427150) (lf 102265051504698) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557187757) (lf 954857688666898476) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443613413) (lf 98416626499610) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 891809493577941018) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3522881) (lf 1071978768916922462) (lf 565253)) (node (lf 1342104577880981538) (lf 1116987274916986924) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5839052807) (lf 1026916383021891630) (lf 5839052807) (lf 5839052807)) (node (lf 1957999) (lf 1071978769118249054) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 3424627) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318390276241) (lf 963875882702389312) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098995421161226388) (lf 8855446056262632734764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852564533) (lf 891789700623810572) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640532) (lf 136349106659448) (lf 101165338640532) (lf 101165338640532)) (node (lf 8120639541) (lf 1117019160754192486) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 1071955127001006092) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023726655) (lf 1071934785230585870) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11208532131) (lf 131954482839664) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1026937272937513044) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007335) (lf 12013928528) (lf 15504007335) (lf 15504007335)) (node (lf 3260687) (lf 8191246166121964421146) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3211601) (lf 999902477678149692) (lf 319495)) (node (lf 103915728511141) (lf 1035923581135798318) (lf 103915728511141) (lf 103915728511141)) (node (lf 181426532859970) (lf 1116994972639232058) (lf 181426532859970) (lf 181426532859970)) (node (lf 140203907735759) (lf 6936642381429482881036) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 1144021520621748288) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 9298167925027583557696) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 792718206342217742) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 878300893584719896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 85772108693528) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 135799216144398) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 1062946279015677972) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414891845003001860) (lf 963857191004717086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 6346391613663047041048) (lf 4228243487) (lf 4228243487)) (node (lf 136355549855972) (lf 135802303152188) (lf 136355549855972) (lf 136355549855972)) (node (lf 3440927) (lf 1062946280089419812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155211) (lf 3244381) (lf 1062957271447371844) (lf 1155211)) (node (lf 1433647) (lf 1008905281906409524) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 1026943870812586080) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171728) (lf 7231862344203410636812) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117108525670547) (lf 13087506576) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025301) (lf 1080981567642140758) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 9371972933313251541088) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 882802293517877262) (lf 8255266875) (lf 8255266875))) (node (node (lf 4228112399) (lf 1134990678310223896) (lf 4228112399) (lf 4228112399)) (node (lf 1126004372998078618) (lf 102265051545658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 999897533499818004) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089889) (lf 891794098670321684) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1368103) (lf 810740301231980584) (lf 1368103) (lf 1368103)) (node (lf 8657575997) (lf 9371954879332323426328) (lf 8657575997) (lf 8657575997)) (node (lf 15906726115) (lf 999906881429028932) (lf 15906726115) (lf 15906726115)) (node (lf 3195179) (lf 8191246171619522560036) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p41740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e28d4c07f16a2469452351a785ce0d3418651a58c5609e28d1c955058a25da8d0c2f5233f203c3cc88cb0ddd46761da83bf233728ac3c18a32a33316640fb51978466293a8cad18b14fd464e33082331495464650587751435463e8c5918d94fe1dd4548518b86921b6416f86b503a6462637782f3230f45ac4655185a30a2c7c3bb8ac2a30b1dd43c18ad8833b28cc3ba8a4283330664195819c926f1b8c49b5183810601fc8c0c16b138145fe0d687af22fb23643f1517b8d3e1cba0d0c3f5034145e63678732a2ef1b3c8bac7010e651e7e3cf883ea2e70b3c063517187d210428b7c3e306ed45b636a83b50e65068604180810256068244ec8b9113922ee3d088bb0d2120e641c916b91ba203a8b4c31f0636020c0408196a2cf1c343ac51638f42205c18b514b91ca226a511c02b00421d5c3ac86610cb6135c51142a5854a44bc48348b7917222da49bc3e90e02455c3ac42a5926e0a948a5912f22c545963c2876d15b9458e490876f128d45864a3876d1259457e3b689c8a297020403f80c32295457652b8a3304662a828a5c08300fe251c3b0894311f645261dd816e92f718dc39742a5a2ba45248a5893712f60a94040807f018624b2152c08100fe1de415287010186250a152c3e90dc61d5c8af847b08e219cc3359161010201fc06282a4a2c30adc152515f8dc60fa43ab86f50cca1de4339808100fe104420680c305aa0ee44a1497b80f625ea8aed14b225e45241f486e3126e24fc27491570eb21c0449687791285455e23c847101060204016802b004200642a9811f032d4526040807f22ae13c48a4515b8b860cd28acc6d3061d455e8a5808100fe030c49f83e90dea13ac206915322ab01fc04080c311f5454e041807f005200641d9811102d5454637183f30eb21d6c35182930669453e278893ea29b01fc04080c31241452e49b912f229624fc27882a4a29724843c2892ca25b1c0439782670e653f7e56a87851635299e5338fdf147d44860f985b094ab04b419a4a2384320cd249bd12d2242020403f8a23126e1a1452a914b01860b628a5c2c31271295689782d49447299c4fd8a630bae174452f8911058e0b3c5118341149d288e52d857713f6080c36e8a2303aa08843fa87a1113616dc21e8a5509d201ec4ac4937810201fc49b9149818624fa0d0c54d0341434617490d0a2770ba4371870d0d5524de896847108d200b4010801922761a1c2eb85d1086a112449b807f120e0b1c4fb9141228e114475b82552125451e03f8ead04aa41fa8a0c07f08aa114c755825520ed24de896913b0402008423885d1089200b42eb8469003210d403d914109d213bc49b514586461aaa49bc081225e24a44928937126610f4214907905123c6a8a1cac903aa28aa8a0c469003200b421a802b12e225d415285770dba0b1c16781f712aa25940ea834104421fd43d0889b0b6e114c89fc4511fe544f6173830a861f0b9c187513b927244be040807f018544b6896912ea2731c0439751378e3a409a89ac24d049e3a5a868c70d21a13f7e1198aae9cf73f7c12a8e7aa26709dc1d881f8a25b11c4234808100fe00b40108019018a24fc48385d70ba210d44998937089201ec47a84e909de24a4492843d08524082890c08100fe4484896912f0cba19840628907054a020403f80c5126e251c23c847108d200b40108019089224fc2eb84e909de13c421a8551126624a4492892d0a5a10f42149074a263020403f80c6a25f020403f80c5127144b6890808100fe1a140618938a257075411051278ee22b42891c2550be2187a890c081054644843728215054e0f948918a15224e2d22891c2bb0ba224fa890c081054644848918a1516921b8449c82b7224f2b448938b1509e201ec4bb512991ca21ba893c77d0ee22d345a883f3224b1c043ab51238576175c49f51218bc6179415d82af057224dc48382030dba24cc490890b0682075411087f5224215dc3d08929113610f42db512189d20a9603d88f485470a8c19482a4a23f06fc10c511d90921f3645887cc86130b9c18447398e721a5439a511b85d21c1c1be511985d20dda209c6cd0e6d103e209831b081d445e6708d070f02342a687cce51a1e1d94688511587d21d62889c07f009a0262888c4d5088d443e03f826f0906013c04d510d9146211e4638846899b1b7c26650c980a24322405c28f062e202c467881a88931084224510b80fe0144240809aa2132d5c58d877115a9441e130809a823f048408f855308f200d2882c08101711ff646b87fca2070d3420651018a4a43fe3d98805916222023cac79510091fc644787f0a1fb143435547ff91b21ffa87dc0a921bf437c3ff50f98a2211f286dc04321b6022287bc51d0c4143d61ab8410a1e7237445e484f91ae213a878c317101a43be4728816a1db04d40d650eb8ffa235c3d650e980ce02a2873c3f50e024352872c7ad0f73235c3dc50e391ae1f4a870c7d521bf23643dd50dd914e223c3da50db83ba43663d887ed918e1fb286bc4990991435637185470eb1434e372820d066943461f7837ea19f0fbc386837aa19b124405e50cb875e05ca864c4810869431e3718665218b08542e450c38aee1642860c08f02e542fe19c82df03b20e3c17950bd845e089c19a4cfd8dba1b7c67e50bb86720e0c20150b98aee16d2375c6d90dd5) (q (ReplayFast.packedGroup 6 0x254433291c892a3020c03f894b82d6268a332c89b070200a400c82ef2316042c1e18a2a89931c044a58aff12a21324366916d0e66274c1c083bb077219924a5c08300fe25540b7894a92ab0e041da83b912ba462c4aa49518e02020403f811909921b348b6873307020eec1dc80c3122e19968c5899089931c0437183e90eae18fc5ad8349005200644ac83bb076a04344cd895105be1ad433284c9136d256638086d9010601fc0b787330d5a1bbc46487a110de269c86b89aa92a301fc041816b076a2c1a347c3f90f021a3c0d18976902f1c0437191150eb20f3c1f783f507e61a3c4a8881712ca1e044bb4951940a1e0450a481782320d2c40b86cb0e5e18c44a787811556290c531494f9532293c1198a2a9137268c1e08a74902f1b6444d87811532293c40b8ac891371b645558a63165a205e17082010d622aca347c9d70f0227aa345c6270e7116d6163827685bb1c048d482dd0b6a1ab4358872f0c4e2b244f381a312e116d616e91a90b6a1a3c4a845b58e021b8c2da89610eaa15041f983ef079e0b748d486d906921a2c37788c90f42205c44d894f12b225ac100811d062d226e38086e30eaa15048d48aff113525863a9857291370d241f983cf23521b6437788c90f42205c18b8201149e068c4e8468b85c22a6444d89608b6b0b748d487010dc62d6c3ab87590c7e196c330852b0a821a2c1a58aff0d1e16d41708a991137068c4ea468f940a068c4e642dda35219cc380871507d246d45ad89f105ba27dc4fd8a0285bb1b8c88a8541236a0fa45ad852b0eae196c3458aff069618fc2da82dd05be29541a68a4a8b6b1b642648a5f155208041ec8ab289931b6410186ef11921e8440b886f11360c5c2da868f09922a7c1ed89de94971b645258a7304020f641708ab29523239446449f18d5a1ac435a87330e5e0ed43138a828d171b644a8894f12b225844b5834904020f64170811d062e205c40f87a10f3a232443b86ef0d161322060c0c113e1290e1198a3a93e31cd4521897f15b2068c8d489f094d7196c1f982a694870a943bb914c917322e43fc40c1854a020403f8a910182290c3b98a3b22e6242a060c3e9054a03045358b4d054a0fa40608a6b236a2442535c08100fe46bc8b98a6aa35f020415b8411063a0a7a060d1af07d22d6c152808100fe03041678233238d46be1f48b5b235708cc48d51a9810602042a3819894ab1b8c01480210eae1d6451191cf0a8e29525adc08305d21c341bf4a9195220edc4a58a91076e0a945ad91a3938a1dcc4dd4b5b87620edc1cf83e9236a0b144c6841122d22c1e4cd834b0db20b7c35a8997133e262410083d902322ace18b88170f4223243774a9187d20a945838a9114361dcc50a82c515652c1e124897f0ee625dc8d18ab384f20d342054a91854a0fa4559910315212bfe08d811913bd2a4613c8a6b04022a4408d8119160e1dcc57f81a113d52ace04082ab053e0c742054a6b94c61dcc535427980fe0b14559827895230d248b786d9010601fc8e382e107b20c5c40b87a1119205bc4dd83490db21dcc54886b50ddd2d364a1877312712ace03f802b00320b1431481f904e51cd6152807f005600645598b5b14662c7c39a9185169a0fa416291a904f209cc2058629069a07e28d4d185076e26ba39aca33163e1c048d48ac30f022c543158735233626ba8d4c3b90e721ccc36791af23552c7e58f8b250ece46dc8ea8b1496b72acc152877f0ed246cc8df91bb16b6291c1dc91a893ef286c4fb8a1523ab0ee48e9c62b0e7146fe8d982a50eea2acc8df8a43169a0b14040807f018a250a583c11b02322c1c0d089f0a37f46cc152877f1566020c03f91bf14760ee48e4817113754746340872ea37f46cc1f486e30e021d5c55982a5237e1a0439c51bfa3360ee44c851b3854a1e0c3b4877f156646145158ad115ba18ac38087350786268a559c2a5156646dc8d991bd95ba1e0c59251b3854a2acc8c287010b22282c561914314fe1b3c39983c1135d233646788cca2870e3c8c54591854a461412480830efe1e0c5688a050b2229d48c583810712446c54c459186921c0437186d908f211c417386cf0e5e1824313914315921ac437788cb0f3222642c885750aee1aac566865b0eae1d548c7c3f5099e154a559c2a5236646448df8381231e2c7c1ce834d15652c7e5ad8b250ebe2c7a5adc7750ed22d6a559cb4d237a1dd455991b5046629aa8dac081057246d28dec3e92379473e01580210cb6198410c51bda37a10425a6d1cf162a1dd45a651cf8ee61dfc58f51c795661dcc55551b3854a46fc1c083bb076a0e8c8d991cd238e462c53951cd935e1da44e451c78dc60fa438087572327462c53f877f23262a228d9c2a5237e0e8c505877f0ed2287c1f48701236546fe12491bf0efe1dd43b491c7239627241f489c523631b8c39c87012361472e041807f02dd472601480190e021ccc36686cf0221471e23d846916a22d3439c8701238b18dc8e1c6cb0e65470658a8767164946fe041807f02de26ba8dec2cf125946ee3bf876916a20b14523519b87760f0c8cd431185ce0c428dcc389231546de3b4876b1585468635a91a0a36b198415151b39406285450f86e30eae19844fdc23313f545be04182e922dd46c63408756a35f0b0c49651ad8ff222e446851ab80fe00ac00c82730c62) (ReplayFast.packedGroup 6 0x17642e985850ff31fe41aec7010eae0d748a247f98e0247421aec70108f211c44ea918f0ead0a961f9866104120a9a13cc0c1054a177413c86cf22ea0d72345caaf15321e0c550435d93120a96060827905ce0d3c367830b03da07a423d84690c6e1ce213cc0832236030423d847908e211a4040802d005600a400c82790d160d7436185dd0bb610cc4f882a50ff22c545448aab15da2cb449b8429129e28ec1c481d91fc51fe63fc894f126e2b0c3b78b2493e31b0c37085d50bba1c043988591094a133c4efc75913aa27461f9866a929f01fc15e827308160fa415247f9803211a401684330106446c23d802b0c6e07ec39889df0e021db45238b39156e2a5457b83890c2a10a4827468b8182253c4c6835513a21fe458d876d0d162d5a3fcc9d10182253c4c68355005600644ae89f107d2102c15e81fb0ff12746060894f131a0d540158019169225741f4840b057a1fe44fb81fa931b263458a8b490f062b424c6cfdf131a1dfc56147f9929e020c88d80c113a227dc4f88b1b0eda1fe45ab49f1818211ec238895d131a1dfc371870113e22b0a4fbc0c108f611c458a8b490f06257456886e30e0227c61aa83e90eae102c15889e78b9e19aa4e8c9df13a21dfc3c189e715a20d5420583e912b92746234847b0c6e2abc5468b31147e27445a449e793be26343bf8aab15a228ec158823314c5277e234847b0c6e2a8453f8b15161e28cc4e8c1d9071218547f5498d8f021e0c58a494f8106446c0608989131a274415a82c114ce253c3c1915c93a30304015801913a20ca44ef831b046217640fd49df80fe46924e8d1b1131126be4d789a30f0627024e2c93f125a1e0c490498d86aa0fa4165840a931303044b582cb081d25ae4c4910884f3020c03f816f04f125768e0877f0ed22d42189c93715860c4c5924937a2ca449c5a842a5810201fc11580c5125a251c3b6893884f31b3413c917505491fe65a48fdf06aa1a2e1f4840b059224fa2c8c6e30bba17542ed85850c6e1aac19183250eae19ac154829e86271dbc58a42a5818227042ee89c9135e1db44dd42798d9a1ccc38091cc834319ac2e78636833b29fc3c18a7481830a9413c8783018206748e589a2833b067415283130182262413c8783140a1dfc56881a114ea16448ce41a187020d2436c807f05be1ad48c586ef1456232c3158799101e0bcc0e38277058e2482060c2a504f21da43bf819d062603041ab81a1142a2d4437183e90e022d6c3ab840d15560e041dc83b5232628ea0d0c2a504f21da40ce831301820684345881702062722345c769143e1a2c54a8381077225aa3cdc6d90d66435c37784c7952221ba0d0c3570dc624dc1f4870103421d5c20884c70d061cba345c08322361da41ab840f081a0fa41f28ab713a246ea13cc19d062603041528a0b0f361fe45928767162a09e418982a501820674505879b0ff22c943b38b1506ae00ac00c82e70d9e0ed4207830b12ba1a2c0fb4279941629fc4c6916f04f22a848dc8a32931b0e041dc918b14651fe61ab83e9081a0e041dc83b5232a28ca3cdc2a50626282c1a4819d01821b6403f898915861c043c08b15131a277c37788d10f361fe411081c7138a29fc8a18a330c5609dc163892c938b071c17386cf06a20c2c8ce81d51389277e35686b1138b2c3c313872e936f0c5c87787f4931b02040ff820304022c4c5358a56931346dc8de495d849246ec58f419d854a0c4c0ce89af0eea27120cec2a5062646148c8808300fe05bc1c083b3076e46348c5819c898f1b8c23c84710d2a1a643ac8a230aa50c4e06082a5010601fc263831302d519961f78b5a8627020c04083130332139c27680e70206199435986b514f10bd616f808300fe0bd2332c6650db225644e98a7914fa047424c86ef1192232c3d0879910de21ac2658451095d256616f86d9010601fc37788cb0f320bd640782f5070205ba189c4e709da1b64041807f02de05ac1c080e7020644bc332831314f20b7c8d043138cca1b6435989590dde23243d0886f06260c5453e49598d66199436c919e8ccb0d2419f89fe862b0b7c17a43138a561b6486b8313062a1acc36c86ef11961e6440782f5122d131e06084e709da0a9436c898d134e26ac1a486b30dde23243d0886f098e14ac86b8959023a2622263c0c109da269c27389ab09320a94359898d06921b6437788c90f4221bc4ae84c7138a468c332843d0ebe26dc4e486e50cb60fa43ad49d58dc61c043aa49d1846629ba4e6caf70ed62aea4bfc8dd119525c646e886a92bb126436c84c7087a26dc37289591312047486b852b0a6a27243808755222a196c4d18781137525660418081033204842a3819713920f9c3b589a2898f020c04084cb098e04742958199131119964e287771345030615280c10cca25644ae807b143d25ae8c58a4692bb0a94060866512b21d7c03d8a1a92b325fc3af89848ccb199439a915492ab156c2b9489b8d661bba40bc2e7076a0d34367830c8e6b020c03f91488d1f020c03f868f02e2268a347c0ef1135199606082a50cca1dac50f807b130919964b2807b14091326041807f005200640868111078205ba16ec07f010605ac3b589c881830a9439a80c105ba020c03f88170a8e1a3c2648a050cca05bc4c6466587762632264c2a50e6a030416e88170a8e14ac2a0868f0992))) (q (ReplayFast.packedGroup 6 0xee41ae419d833a09e427386e7054a020c03f84c902d6268c16e87010a821d644b089d484f303040d0879d11f603040ce81a1054a177427c879d0106020403f873502de05ac1e183af02760bd435e90e7032e27341f883130ed609e48cb8a9886271acc03f808302d6039c0b783c106261a2c54a42f580fe020c0b580e702de0f0449487f90ed60c4c492891711961acc3cc82f48ff3047403f808302d6039c0b783c10db22aec53a86b305ea1e6443888cb21ae14d4189479d859a44c235ec07f010605ac073816f0782275c4ed89d30ed61acc189868b92fe0bd21aec997133e08cc4c843138db20c4c38086ef0d5a1ac4359872f0c4e2b92189c6d911362bda152c19d0ae6067426f86cd01820684040807f062618ac1ae82a50cca1a1c063890b235624421aec0c10342067426f84710bba11e42ad916906ba0b2c1668921127e1dac4a3435d810201fc063893f128e1dac4a78920862711a400c802d08e211ec01084470bb210d42ee847901021cbc380855b0ba60c4c344867107e21fe2189c2cb058208ac35e895d04f328ac3b58a3e834306740d0827915a20c4c27584ed169225dc3b58b5121ce068c4f54313810601fc189816b062606840ce827915a2039c576808300fe05bc26483c109e22a245a483390d822562189c1a1137509e639a89ba83430674060847b08e211a40408279062613ac366835d0dc61c041f487330e5e1a2c89283b903410c4e060827906aa1cd418983e908220b2447d431384f2030418985db06bb1cd41ae89c08d7b25745234497865604fa189c0c104f2067439a831306bb1d9c4e4431388f611c4040879d0cce125c1ae86bd09ca11c423d86670e6a26cc4e4831313551e7639a85d51381125e27885de862711c4016802109821134234801908721cd401485df09e2043440b8497087a1914189449794be2a1c57489750c9203bc2148f7486bb0ac41514313a0f210a44d3427984f20674060847b08e211a4016802100320c4c4eb90e715ba1d9c56a85d509d613942ed844708662b343338abb157e2b2421e8645085241e2189c279033a030423d847908e211a4040802d005600a4010801902ea0d7456a85d509d613942ed844708662b3455d8abf06262b2421e8add0ab610a429a907486bb09e40ce80c10ece2b743718701092e0d72347c799101e0c5224bc4df157e11c4010802d088e13b4366872f0e6611ec234802900322544259849710de18dc1df810a892f173c31885a30b2a2b3451586ab087a1e721aec7010dc611ec23c8469005a00a455d8497157e129408e835d0a561e6c19f8a750d9e1ccc39783bf0c6e0b9c2c8c5950d550d7655d8497157e1264016802908f2129435986d9010601fc2c8835d0b9e1b3c5648a7508520cfc37788cb0f3221ac25780e71295125e35987010dc61b64273854112ca1d644ea859106960cac2e085cf0dde137456488cb092e10a43cc886b095e039c3474897823a1264265458fa30e0c5213cc19d01821e042c7827890df11ec234808300fe05bc39787a1878618da2c7c7010dc611e4238808300fe00b401480210b1e1b2c2ed85cf167e11242c885410e5e2c0c31885a30b2a10f451f879d0d56129425991808f3b01fc6d4824d1a591af626491828b231c04371847b08e2277a2c7c47b08f211c42348081005a00ac0148021062617542c791110b8227522c7cb310e02163c34b86ad0d9a1b3c5788a8d0852164437185410eb20cac26e459195e2020c03f8b030932164440a879d10da12bc07391808b23020c03f90bf147e27041e1816e8b1f1c0423d84690e661cbc31b83c313810d7638086e30eb2275419185bb0d550c4e38085df0d8613ac27284a50b221cba13cc76f0f020674060847b08e211a4016802100322d5c2ea84f109d613942ed84350892199c5a2898515ee2c2c59c86dd0aee1af424c843d023610a4265907910de19d43d088970b1d06760ce82790626008423880c1033a09e44c686e10d861754224802d08f600ac2ed858508d2006421a808106ba19ac1f98209053e08ac15482b30c6e24e44ae8a330f0a28aa4aed141228e27fc228824f1ff909e60ce80c104f2176c4d78b49138a25724d7c0c104f2176c0ce89c512ba26ba4e2c47b08e2020437183e9224a279c345c20905620a7a13cc19d018209e449c808100fe0b240634279833a09e4234847b077218dc00c83b5005607ec1d18381138a27dc3458b1b151a2cc40ec86150ae2401a345c77f154229fc58782e10d6a1a2a4ffc07f1d8627ee126900693ef28fc3bf8a32938b030413c819d077627140608355010201fc20880c707d2457c49649c588e21754370847b080a0ac4164866b224a45824d7cb570eda2c6a4b5c2df126f1ad449b494f87ce10423fcc209053d067606085dd04f21fe436684fd033a0eec4a782cb06b645c2345c1d9126d067606085dd033a1a1489889c4833b03042ee87f90d9a25ac34984fd06b61b3c13c86ad0d2a17641c0802b00321d5c19483ef0d160b844d783c303f608c4166892d127e466c0ce87831592076453a419d833a24de36c833f23111fe6016847b005603042ec85d30b0a177449b832106aa1fe44b549378182177449b832d0dc625ac1658410926f03042ee8279126e25ac1dd894e93e308c44c4c3290821253e8e689c0926f00b423d802b0182) (q (ReplayFast.packedGroup 6 0x2bfe04090cc817b020405e47558dc61d521bfc2e906fd0df6174837c8ebb1b8c3ae47578dc61d5a0acc08302b1129621184a4813b01fc04e409f80fe027a04bc07f012d10ce20f84328eb71b8c3ad40e585da0392186c2e706192bde37290c48b931b942e4444b8842112a223c421088d161621285848863107c2184439883e10e221bc41f086d10d620f8434838b0bac0e240bb810202ea05bc081016d026e03f809a813301fc04c44dd8dce137205cc49101712bc636c8cfc9163107c86448af915e222e458888a95db0bf40854ae9891211f2572c58703ed2b76148911e95b30a4419a48b3911e22ca56ac5970b4a1aaa568c5f104aa245a566c73d0ca52b0e0e580f0957f124414c866a8f5f23643d78abb84aa02223d5c8350f552ade42f8ab394fe021a557c7270a492aae18b869121e620620fec22d066907d60fe801d03e902e6040806b053602e2554c49d0a2d2a8609a8bde953f062419a4a99801e053254ac9390c412a46088816c951b1e543ed4821862e210441047d591b21f52466c8cd0dd521f68be887c951317a42f3857b0b912a1e3f181b294df0204288818f14dd29fe46c87ae94fb107c02b843494f31c748294975810625d253ac2e9219d29ce5638adf0ed22b5a440c88111622122537c159004602da535c70b06152596393896494cf2ef45da87691771298e2b7852486f70ba41bd4a5f85de04423e9c7d301e6235c3e34a578b5207e252ac7270c3d293e00b8a229497126c3554a478ade4192521c71d20c922f645e869092cb25946334a3f829a003c1224a3b809a058406e811294670d9c7e64a2b804a07da511c02503e5287e013847c9437148c50ac98d10bd228645088d910bd1f2646c87c894171ecc3f281b28f97231c3e54a0581a20532439c8cf10e5280e10482a086f30ba41bc49ff8fa6235c3f047e9906a1fa24fbc47d13d7181430186aa92ff02044bf49e79006277e3ec814a93b704d401d89d781a203c24e9c03108f92736097810c93931d4c2ab49c58d9a1aaa4e0c70706f126ee21286aa935f086c09a807c9057236441549ab8ac214920f1c11105de078a4d3c3550815268e17e8110933f1ff444f499b8e722e924cbc4a70a4d20be458882e93230d9c1cb47b7906a1eda3f2c8b10fc9263646c887c930b2014292497f819602ea4bbc41f090201442d4843492eb0374288815892cb32f40478bba92c300e4044495d8dce1b8c2ad49598dce1b8c2a8495188ce11842e086850cd5253e13f824292970954045480f9236034440747d991621f624a3c1c704ed24964928088928712e4086493f8c3e24e6488888292530bb41758034924b437430f48a7911e229c30f49218b821122014c0290036120c04f491b8082021a48bc041011a437430e4911911e229a485c481013d156602b84368aab156423685548eb3197c32c847c86ef1b8c1f7916686171b8c3ac41e585d20e94186830b06ee014c0f280dd0069240637c86db0ec219243a248f585ce040c1a8830c90470ba441148e3836e436a44dc5c30431216e42d845e908b1edc41a886690470fb41bb47a7918e1e9a3a1c3bb081d0d7646c88a0805b150c0169131033a250a016c35d010601fc04080c7125a00b43a1884511ea0694411916907ce10240cb83b707420cbc485891b053e08cc4884845908a00b41ae808100fe031c496847109c6147c492447188f211c48ab83e90aa121160418081033221144114743810201fc06388fa805b0d74040807f018e24b4490877d00590d7603f808106ba226c47188450e8611e4238890108220fa42ad8917081e01fc04080c711f6137c8a949178e8611e4471884508e2240420883e9120f139c2ad49018a860d5406048e38e86208a470c3e906b210421b7c2e106dd1d0e040835d00fe1d0c44dc0c7124121be18f831b032d1d0e04180810e850d7603f80810a861d941ae91a9018e251a1aec35d104521ae47288e286bb150c3bb817500fe0204063914f06b9208e03f8081104521160418081108a3e8c0bc8f04908b020c040817b03023b7a3ccc50b030a0522378c32b08211af606881488a8701fc378802d81023c2c6e88dcd08f6020c03f84710d7a2404016879912220a141408289208e23ec8d48199128e19b429585430e9224a447188e711ca233c41b881b02d6211447a811b062e0d2c1a3893f0bba241a422c083010204840818197122e0fb41f3891b2176248241fc8d910891e6635e8901010602043cc46bd81061af2411c0c7120100b60408083226200b4490874387ce104418f8196805b44c40408f0b11f6020c0cc852b1ba23ea423c8471005a251c2a883d70256065c1f683f1123624441b68367051208cc3a1901f1216238c1de88e5122e20dc85d48118f5a021a407c1490ff3438c3d6479d8f6e20d4426479987e20a7c19781968e6b141c0a446f18102031a35ecfa9010205e4785468b80ce022c264d0e5014d047e41f884111c100b6041802d005600640108471010213240cc854d07ea065c08f892d035223d2264c901034e24b21aec901034623d2189c8cf10210bd6077831485bb239441142a58db21bc213cc11d0f35068616680c6833b03040d085dd033a1e7449f419d818206840ce8345067e09e439a82cb081e0ed44cd42798f3a24820cec1a10182067439a83550596104420783e507c6) (ReplayFast.packedGroup 6 0x5d458f526189aa121c288815f248b24842ad49379d42491401c89371eca1144825925f80aa497623f925b897210ca92ccea1169a1eb43dc8fad24af05e458f52558a0e05e40a489ff93fe06b2922cea1169a1eb43dc924520aa016c916905f090e135422285c123dd494e283817923120522928c1b7247d49167508039248a4182927c02503f149360db81e0a4970a24831924993d643e2922cea124523eb403380870f5a1ee4916905f0a22029c0ba89371eca03740af9245248f1144825524586c6015425c84370b523f9c0db90eaa48719b42e58670a48304f409d8334926f02840618ea124523eb403380870f5a1ee4916905f0a22029c0ba87b10f961e9c20c8dd901ce04d40b9807d02b22d7c06680e1027e1e3407886f5039624dc5c5523f86c643ae2f88255048a43ac045523da1be02aa90ac421242948ee0ba80a6a47348b491bc1ad246b1f943df523380e20cd2918c179014d48be06880f2a45b0604053522b899e1292914c067244f05e4912c0a721ca021a911c5ed0c8e1872910c5fd21f3020c87c521f87da224a90ec13516bd46d62d691b4a3e747cc3dd521b8ac214821b5c36b06da2aaa90cc5c10bc5485e241826f009e027a90ac5fd15d1484e3ce90c4a4231f343d9520f8b8a112a906c8c520a9482e0c280aaa413042c36a810ca40f1eec53f8088a40b1804901c5ff0d5548063698310a3ff09fc2d9866aa3fb1c5429051fb849a44562fb81b7222947e63db885aa3ef207c44451f5883e11fc23e51f38bee207a8f8c7a3161f1ee4587494380aa250a8f7cb1320c5045623f8114a3db09fc592c5fd09121a0459251eb805e07da08ac5ad14f9043e08a801b021d47a628986aaa3cf0fac44951e58bee206a8f1cb511f5946d62fe8263236947860c280a6a3bf09344b091dd8f5a1ee458951db84d2406224ec41f086a10cc23e859b0b56127428786aaa3b312ac07948cf8f6a1eb43ca87b9119d475e3dd91d594fe022a8e8c78d2395473e2d088b0a39b09a488549c5884211fc2d0847d0892111c21886330b7a126c38289c4a3971eb404651c980ae16b421c51c7a34a10c23aec3ef0e1a1d722c8c59f0b21470683185f7237946fe1f98756a37b108420b88c5220e417a8ddc46108de18da8dcc4b9087146de2fe91b58d0618da8d9c7d908bd46c62c38636a35f17f43408636a357465c8d4c6010bfe469625884b70d55468e2808522a34321348cfc7b7010d467634385a30c6d2b960da8ae4a3371b34399519788fe1a1c2d08636a32b01340895193809e098404b499f8b1a06dc310899f0481451e0249146a323127c072518f824a04a401a518d8f72029a8c4c7d90f7e029a8c3c67304360b628c2c7bb014d460e20b87eb107e1e3c8c0c1e101da10aa8bec0ad22eb437c1205173836e09028b7c6d1097e45b635285b0a2cf170422251658b0e22c28b0c2ef147543e624690f8a2bf09fc054515d89aa11128abc5f1036e45563cb885aa2a717c440f514f821a1b4c0f78351227945068a08240a29b206c8a4c87b0a45451e30e910d218945163e888a8a2870a240db858d0482267c30e5141900e216a893c48100a2026258ac1c116294496348821f104144561448240a223130422048d78a02235a884c29506f1441e280885aa1e7122c036827f017943be0df8034a1bb141c0a550db896a1aaa86bc0410119433e2e1866aa19b117429250c98b3a16bc35550c5895610aa85fc5bb22752bb65768334a17722cc3284bdfa1c6141c5ef8148a173140440f4fdf8f8a239a6e8c50110353736253852299fb438c283814d17bf004440d4b5b8a0e28125abc5b30e76193a5a8c0dd02b12d3601c8086969342f416c4b458be2206a59fc489164b17043354b1f80b6029a58dc29901752c562cc85bb0b092c4e02d8b0f851202a2585c05b015129be245806d0179272644d8334938313fc40f49218e1a0fbc1bc48f1830a1e64472c009014d2376036884091b7122c03680b691b3016c3d687b90151235e20c881a919f02a40058240918f12344e448978dbe225a462c4872221230e03f910691831b7485c45b78dba16da2dcc6dd0b7110ae20b842a917f1b7c86b46ed8db21bb2377c6d90ddd132e36f84ca8e8f1b6c3a347498db61d223a5c6db0e951d1636d87448883106422042f385be0bca17bc2df05ed22f61e890ba91270ba44e04855891e29ba420c4891241209e42088268ff721043fd4835919e21523e2c8cf0f891e5e41a8796906720d44194807906a201a3f9c8350fe51f7641a87dc8fa320d43e847c3906a1f0a40fc8d9103d1e3e46c878e8fd723643f540d99126036243bc89310ed21b6449886c9157237445e489991ba236a447c8dd1131202647288088af3223c2bc4895911e23c2418c88f10611e4646387909037235c40d478d91ae1e32443c8d71155216646b88868d232314348485791861a4242ac8bf0d21214e46086908af322542bc445f90ae117a40fc85508bd207642c845e9037214c22f4317903e0c5a40cc81d062d1f1640d83168f27206418b40d98f8a036200ac79300291e3e3c780148f2f1e5c00a47918f2200523c6c78d0029242e03f890a92030f844804b078dc644922acc41f0ab12c0e371911482b7020c0ad41578106055a0aec08302b9057e041815e889b108422644458842111205ac0810169)))) (q (q (ReplayFast.packedGroup 6 0x431403e82ef0b0e163410d9276948f45f482a8f1100b63d9409a917520be121c8ae85c122fa41542108f1100b63d9409a917520be06e482588c5004a008c243915d0b7a12ac02481e300fe4a747d6851108fa291c5df80c9203247bc3dd87bd0f9220fc3d380f9218a01f4177821b03ae49de0fc8fe6a033016c09a80490b0e172c2e790c5108621243dc87e501522c7c0d9827f02ea0fe4169808f02b12efe0dc8f6500b604d493b901903c6026c8258f650956230c1348fe720c2181c2c686a10d2a12fc5df52778372412c7b280490b0e172c2e790c5108621243dc87e5015206cc80c827f24b30fe416c524787da05728f8c28921f644528bec1b9248d4536134809a851b0fe40d741b9a29a06e4036848b1eca04d40f180510902107c2198447118a138c26f905f0ac64aa45b541b9a29a3d9409a81e300a2120420f807f1bb6377c788805b22ea417c24392591f5a144423e88b1086615f495581e31eca4534788848100a210cc09a805b22ea417c243841f00fe49647d6851108fa376c6ef81b9235241820dccf1120c6078c7b2914d116212040288433094e04d402d917520be121c20f807f24b23eb4288847d0b0e17ac01d8dd91bba16a47f391f100fa45f4146800f002600ec09a80f30f9a06e422f517d83c622c42d4824f1fcd0a3683181e3116212040288433090e107c03f847d0afa016c24381e30902107c03f847d0bd6376c6ef91a509aa1c242ad8175051245f20dcc5050a06087410f805b026a00ec07987cf0f8e24443dc878d01522c7c0e481b9051a05f431087930e4622aa92cc03b03c6014424080d10a0e05e40a487d708661f2c93b51758302158c91c514d83c601442409055253e45d44588433094e3d9409a81e30902376c6ef914d20c64ab4957905f24b2468a958c5150a26166a92cc1e3110a1fa492c8b1b20314abe20f90f90c0a180c8d252ad83c605b489392a9817e40628a6c061083204d401d81e300a212042d485a11fce41842f687d11f5a406405f926b0136417c12485010ac64532935c481083e01fc05f8ea08fa3034428380f30fa2216a8a6c5f1036e10640f180510902453440e9157094e1fc407684390b0e0782750c18f0a2202dc05d847d00460a54750815e8b37166c2d586aa963702fc58d5175a53e415403081e30902107c7b2807f1e224a747d688b1255a418c2d485a11fce4184954926b0bd60a240db824f22ea43a2956c1e31eca4154788848100a210cc2538061253a3eb420f92ad21f24a9c82f52ad83c6120402884331162376c6ef857d255718148d2529fa0aa10640f1805109024a7c247849120be418c28085630866129c80c914d83c602fc04d826920c217b48a652a3900a117a94fd05500c23d940f1805109023c444588433094e4a7c7f385a120c24a9c82f848d25454aa60f1848100a2376c6ef9282a54f468c91692a58f862212951cf1120aa018409a803b20c617b414490e90f761ef43e487ff0f4e03cc07c807d001e074c12052a1a22a437c874529f92ee078a94ec0d124a54a6e10885a903894a6620c8067230b05e43c79184a52f01f4177821b03e51606108858103894a56282836ea52729fc48d449da3521272948c50724e2158c871914895b302dc56c9104a51f0d44186528d8fa22212945c3eb06f14a262148acaa50f064c0ca833495b30fc456c5285894e468e2b191a2a4d7145423e525181ba0572884c47d02ba3a863878378926f29fc5a641e39d4200e449b8f11010e1eb442c81e32096114482a8421221147062b191bd8a0214e20f1d1bd1d4200e404387ad10b224dc788841f03c64154884c48b00da2314223905f0982158c280910902ea14e2884c9371e2201b424591bd1d4200e404387b50f2a236c05e80cb049a06dc93541e39d4200e404387b30fca1ed43f889371e22106403091c122123d9425c805501ba10cc21b925d08ca161c830825b03c64964928815e83c704bc03d81e2a2133a8401c80870f661f943d887cb0f4e1eb449b8f111bb6377c073813502e601f45619019019a49640ac815708ca1c44941846d002e442405e5283886610d42cb91a4a4b305d40c781ad0ac6417a8e0c06108323a8401c80870f621f2c3d387ad0f6a1fc47d6816f24ee47047b2805524ba10dc830858704b6496493fc0cd001e044c17781e0a383018420c813501a22b0c03e51bd926e3c447f391bd209649fc7f391bd20963a8401c80870f6e114482a884123814a0619a86f50bd146f68de811520c2015c7508039010e1ec43e585a90ab210d425384b908ca05cc7b2813501e60334007923f02b949ee0f38034a37b24dc78891bd022a412c93f91bd022a412c7d685071d4200e404387ad10b224dc788845120aa108424588c5088e417c260856302f614e28dec9371e2249ec82591bd24ff01b493ec45120a946f67508039010e41843db845120aa210483185ed237949ee7d68ea10072021c3d887cb24ee49e62d48558a4ef129c25c8f6524eb04d49174827843617a2348c8270d2149ce18d819aa4e305ec937c50b029149b639e906495872b0c3c649a3827a268a935c27f0532418c934c5f70481499e034806b066946d623f91b4953f063454f52658bd611f2930c6c90dea44f292cc1b70f1924de750805b169a1eb43dc922d20be496449b905508422314011926124c7) (q (ReplayFast.packedGroup 6 0x2aba94cd0e30ffa052c11f817525314dce4408520a6e3168c31a536f8a4a467e8cf8884a6db038c252530fa61e02329b5c7f9010d4da620382d2a6cf101c11482daa6cb4c3c0455363823a22fa907c071241d48ce0379232a6c31204219535f87ea057a9aec35b027d4d6e0c7815ea6b31cf4327535786d22aaa9aac8d50ddd269e16489a6a6a7014421c535180be458a9a7c22b03e94d36017801d02214d2e11091ad0ddd4d26167840ea68f0f9c9a04ae988422ba29a2c06d0916111a8b3c48922cd4d0e16485e8a6830d5c206533f83aa075c1cd49d393a60572927c017249d125e1ab849708194cf6161840ea677103c1b05339830a2c7a99bc25701194cd65c18429170d4cce366872ea663151c1fa875aa65f432402b8438984b308c6108383184932d6068804126560532657c06d089132b66568cbd19660e0c65c4cad995a32d41c58cae995b0e1c1c88caca65b0114044519585ce0bb48ca48f1a1c61ee4478532b8fb21ecc046532980b60292993c0670159184e6178c2d0c2630ca992c47708da4c8e37286e30ccd4c860378448a63f014c085520ba4164c768708798a63710cc2d853198bda206a98bc05b099114f60ba84c10a794c560ba8552a62723940a4531192364c3e87f8522a61b141c292530b87e20a824c2c98508bd3a860c78ea1004e02da984c73d0a754c1e28386bca60b2204293483390662212981c7dd11094c062419112a5ff211424a52fd85f6042a97dc5f104894be60228086a5ef04d406880f30f8e4bd63dc9256a5e71244882463d8bae07da31ac63508ce18f2978c54116054bbe288815a841f00d4494820f06691c16381870508f94bb61f08744a5d7005c01281faa5d31ad437752e78dfa0dba972c3b308194b8e036848b22094b8637c8744a5bf0fcc3308b06a5bb196c3ad52db878223d296cd1db01514b5e2fe8638a5ab1c0418549ab8a0226aa788c1850a163c4405352d380864b4612d8088a59f098404f52cd8bd64b2e38a8638a593206c44f861e9187013c46152c78676075c1798221258b22e44095247a48e2d42961c4770c6d430e13f90e88fef0884861888f0fed436e25e90daa583144495fc16116a14af62838522a577117c4028520a5731b842f052038c7a18dc3819202a56b08ac13182daa3a309340db91d0a55316848d74ea1891e3a8294cc27f0175478e8c6885ca3b71f0c4334a5f81a2141c8ab47f381a24a623f5c7f31151077e3f5878f03be033452f48e3849a238a8a7c89302bd418e2d68263087246a431b5061836e077282fc48f0aa54156283881e93ef10844fb504b8a22067a7d6c5fd0cd93c463e1885a92eb168413a44a9831e25d20f1c051229d06e60dc906123b6078a0dcc4a9256a122c03684211e22412c20b92a908ca3eb4462905f0ac6418c82a81b902ea05ec8f152a9895241540f181b9009a4aa285dd0bb10394aa695480989f5b119482a84a90372141c2808fad20be063c5a852b7817e464a831c841088e418c26085ed257141560f181b902c23eb42838f112096105c2549055091601b495b905f02f6158c420844720c613042fb92b9a3ee14e21bdc70706f549f60978110a0ab49f482a904b03724aec95c9060a577078c8258481256e417c20c81b902c23eb42b18507009a17c440d887b0a46129c21952b983c6013492e52b7895247bc95a40fd806a03f40fd51dba3b6078c24181b909520134954809aa56b3c4493e904aa4972b648f9c193016d3f9e287850d0b353c460f181b91bbf0134240925a9bbb143c23e4c3f809616342154a4380ce029a254c1e309521204825846508c206e46ee87bb131a30fc7d6816101ba2d440ae83ed08a24154521819f0252376e26c8446948711940dc80dd03c605840ae8b5107da062c0f1848320c206e40268ddb1bbe13548be8071066a04f437a810d09f6129c5214c3f9bba1eec254850703c612048258417103e078c2418c3e9bbb3c440dc8b1f02f237747d649cd894e27326eec1e302c205d40c08b510a22417a61fc5f120c112a695a904b082e3c440f181b9009a00fc02d8c3f20be48b43dd87eb107e12a47d681610132027c064824904c209a47f39061036e16343c78dd98856129c93f44a99e224ad4825805b187e417c0c0922d0f761efc28587d502961e6406a80d708a2222c20b8dd91bba207c37f8563254e12a429c84cb10e217e44554c3fa56a412c78881e3037201346ed8ddf23e63eb40b080dd0a22026404f8b5102ba032413482ad04c206448308fe706f2163435086950d3e16c44da924b187d47ce78892b52096114482a84d502f2141c2438417088a170483191f3163d453e06e8a3b229e242a95ac1e30372013492d52b38956468c28092a293ef12244fb52af8be2090290fc15d243e0562956c00f04814aae38e929f8ade14a2521c55d148614a293bc7b91ec949b619f86ec9ecb0a248744a47865e0a820dcc1b920963d942558a4708a24154210848b00da111c26088c51082417c83185010ac6468c43d885924da14da906c70f251547be036917d8842231280cc0d124e12efe38683ef0ead291e7b281350372412c788805b148e005c00f917520be11449064a479e22016c7b281350372412c02481e322fa41542108a4708c2120c83084ab22ea417c8ae85c1118a00948f787bb0f7a1f2441f87a701f2) (ReplayFast.packedGroup 6 0x2d5c7549071108223748b380591e3213548ba906a9d5315b433b937f10be093c6f54ded82c212a26f5c98d06ba148c22e861c96af24cc2408051026a496c7b54933a03e12748378ea900722aec0dc8d6920ba127483787b50f5a29fc45987b910be24cc838937f16ae3c64036917d0ace41aa5abc49d20de06e49bf855d0bda19dc6b4905d00b6029c0ba8b57271241aa5abc48709aa45745ab8554926737b46f5848911ba459c42085c10d0a3c6426a8023002e016405480a7126609fc0ba8faf0cd219ac9c0815f07de1c241854d6988a606e249bd22d126e1eea59cc4df08892cd62c38430965b01548dc449d893a41742299064893b06e424e848720d614042af8a8300aa01445648f6b1d52129c988449d893a473c7544a8388fe168421a449d83722a0c24e8b2d002e01548be8f6b20d614049888b31894e2b22596c47f083e37b46f5843324ba129c8d48f6b08fa13fc988449d88fe37b46f5855f20d645f400b849d08652b2623f85a108612a9600b917c95070204010807f01063c647548faf00b62d343d687b922fa24ca52dc47f239128de02d8a0f8302158c28093a49367056c0af80dd02e524ce05093ed014d24b6026809e8cdf060491c44c7823649b426384cc8cd319bc237866891e7120c04f48df81ba055a466c42100e243ba41ec4d70aa51d263ad837707d20f22376c6bf0629199636a8107251d0eb6081892c854b081432388c084e70d2437640c183b20bca051c8cd11bd00ae01580c1033a2cd405182731671028e01580c101460d541f484110056030405182c91265028e015819d166a0304564877b0eee028a139c7610ebe028e59685dd166100ae2a1802b146e020c03f80a304be05bc4d940a3805628dc03f80a3070209ec3328ac927e62a0c9308b31054a2a941c38b350c5609cc52d82ad12650a9604193de84e70e040158a3704e6283c1a4860908f611a40418081165a18cc1d682a5154a23441b388b727c23bb2332c02b0cca28da051c02b146e028c5648665858624ca051c0a307a20f5c9fd40a3805628dc03f80a3150626cc1de8ea91fde010c0db823a814700ac51b80830672100c41b82dd01463ebc4d983ab07862a949f88b3481470ce4201883b062600ac51b808300fe028c75489b307862cd435d831501ce05aa051c339080620f445b883710d60b7441d831305be00ac51b88f3010224cc15f82ad058e283c52d8b2d040200e40518efb1ad21f1406a935123a1028e14488f3011a1eb447887491672199455280a30cf900ae124847b08d200ac31b86870a8500ae124807f00560064a02901303f607dca038ed104a2150c837893313660acc1d38a5b04662a92a03c02b003209240fd81f700fe095412985431d52501c59a83c11365501e30b8b2d059a24caa02c24d049e3b42809c07f2026095474553f387064fcaa01c8b70cf9500635786eca7ff080411053fd8d760c5208fc11f0e514fee552866516714fe635a82f2a7ef0d349fac6cf22794fce1c88aa5075a2cd29f8c6fb06dd4fbe1f9875aa7db3c640c2906aa62f0fac336512d8d8644b2051c5f104aa02243da87ad1222438c31086fb0d760dbc18a8507260e034405152d1a62e2d321d6c083075a446a52fc04714bd2a663fe90e3048608fc22e8a98a47b48f488a50d990ca12523cec04525a21e7461f423b811243640f040a381461e3411d881aa7d7129c21553e98dfa1d1a9f3c34f0da607b418753e587ce10329f1c35306194f86144867c85830d9c0468399105e1eca139c47b08d201fc1a781e904e609ec89e82c10da61b3c31953dfa2320df418d869522794f768ee8b4ca7b71b5408491a6a2ab228430f499f849e17dc144899e925b020c03f8170846b08d411b9154915f24c449680348cab19544578536a74b4e9429c53d98f8622429ebc3b7081d4f560b3810ca6a301749a853d380da00d29e8c2f9045a07ca9e7c16122254f1e02793c6a79b15b424a53cb8a0e0d9c0a6800f25314f2623a8670a78f09ac04f53c58cc21a229e1c3f907994f06245806d11b6111c0ba84c10a714ec61978230a75b0d44184468f8f261afc34748c5a04e41fc462845320ed231683f8421275a01b44629085091611242d9867327621a14845908d0e7a12549c5c06d10ca4e2c459845d0c9d4eb683f86731e421a149d893aca77f121c8ae53ada75a1252587c05b161e21729d8d3b120fd4ef614c93bb817e4b8a9dcc3670bee33f250aca150a494ede23a8034a76b41dc84593b385324b8a031c06302fa029a9d8c57121194ebe36488f4a75b21743dc8b1321154bce14c92f2a7573ac4128904ea75305d49d3c3f9036128ae00b8a2aa74b22443e180a6a74729fc2b8885f09294e86283817902954e7e021939d849a02229cdc3d310154a4e94987baa7331164008845b029a0d9c9cbc7db0f2a09120a6c36702994e5618081f2a727058c2545391a1fe022a9acc5f726b14e3e24780b6a71b4bfc48d538b8916219442e88b310b214ec29b8175098202f4226827f0b6619529c4c55f09294b0e23292c2a70f1c9c2f6892487b70b841ed8820a70b0ee439c538382fe2c7a9c0c4650a2a4a0a9bfc6770929274e041851506ea274a9bec5a3090609bc8d7537b8be2094c1b3845f103a1f643ca814d001e4bea9bcc3630e2a0f2a9bbc48304e202729bac5630a02))) (q (ReplayFast.packedGroup 6 0x54be1788c20a6074c0c293552d900a149aa95d17d277e005c03780710dca07cc9e882e7066954a638e85ed082e15842808dd12576227c2149524aa4f1a8439755258bda19d430d552381a21e32a90c6e30cd1547e13f85b329b10ea61d4815caa3b00bc00e8112aa371c745e754af8cea52baa8cc25f2815545e13f8b0aaa2b48cc8be551386ce4372a88c5ed0cee187aa87c5ed0cee1872a86c289119f233c044550ba842057aa84c51d1035541e2d386cf03e954162f485e70af616c2a81d0bd0bcd54062c6862095330d9c54c91caa9ff04f425d84fca9fb01b42234a638e3a298a93ed27102f649f2a7dc6db0dba193aa34c30128d115e60de8578a9f31bcc18384bb0dad53de23b84a513d53aa62b18ea8a9eb0d9c54c54f38a22512aa78c175260d215e065910487470f8c1d1889281b3036442b54ef8e3a24924d1c053134553b654f8a6ea6d74dac93854eb884a070401a54e985ce0442284c5f50a12206aa73c845010d53961a68334a9c706fc0e085c8a9c31ebc42f54df80da122c224930ba5c6085498554dd8dea179aa6dd4d326064c1aa6cc5ed0ca1535e0ba88daa9ab13040ba91bca9a7141ca68c4ab0a45533e17d8360915b207c45654cd89161122a65c6f50669532637084fa93af04d417889d6a21b443431054c78bda3742a62c8dd1ff9530e1ab813ea63f059c180947b005e4c7aa60c5ed103d447688e91d8a97f0fa43ad40df8966037a419c833073552f626786aaa9771c3c1be54b982f6142c29d54b786ce50c206fc0df245552d62809152a967210482c54a3809e528aa58c363072d52be2f6861ea95b1d34389525182c24942a55d49b25c532be2458caea4fb06b4066927ca953212c3ca9490a94f142c8fb8538a94b0ef40fc4a478656291aa51c26b293d52860018734a93f059c04b549d8faa1cd2a4dc27f292152664f5866ca92f0d8c123549582c60572a49c1210669516e092945aa92317c41279172a91f141c9bd548d87d60a82879c17521e5522e01781f2a883122ca2051d9807e04d406891d8a84b123c0c7942502bd42ee85d948588aa5212a44c5f120c21fae3f58620a90f15bc84b487d836621f429452b3882e4acaa42c4512059520e14e819515fd520646b887b26e951fe2e185e6a29314042b184ab229151f628393cd26322172a3dc26b24d907f611281fca8f34f345ef885ca8ef03840af54758be250eaa39c4a728e304bc27c546f8bda518a88fc5c3223d42ee036845522fa42ec81c47d3826a406406887d2a8db2444310453982f6142c29c54638a1646cc80c493fa6ea1c9c49f50bb891601b422485b3088e130446e903b217619d481e50bb882e17c481d903728c602f413f90baa8c740dc0ba9462a8d703740b0810ca8d303740b1931ea8cf09aca0d54658956468aa31c50108be222c2b18538a8331444a0c54618b4e1aaaa2fc86527994c2e46d930b25c542ee28090baa8bb4e2485c885ea8b70fb40aa819aa8b315bca2bc3ff0361515614a80bb07ce0b5a93dc1f124f5514e0fa881705b547ae00d91eaa8a308a417e81f4a89f05cca0c816ea89b43fc04651f380d247caa25c18f15fe5126011815ea88f119423b8638a88b01ac56c5443852a02eaa20c6e50dce01b4226543f849a09447f644d7845e0b6a06dc0690326135c06d813b025950f6372844ca4d306dc934540788c2501aa1dc50b103550e60fa92eb059a0ad488251e58a024792a1bc68726e150d6114941aa867141c2808fc6a863142c0bd814aa85f10a4294542d85ce0ba41e5542b85da0ba40ae5429816e062456c5427891e063c05b82ad0179509601180b6a84703740b180530602044aa10c51523d1507e23284770c754bfe97f8086a83b007c01981f2a8370be40fa541981ba057aa0bc46108de18eaa0ac6d32279504e373812b06694ae637292b8a823101c16d540f90021fb40f0540d8b0e1c5431a540b860207d2a04c67925f2211642293cc85830944160538784ba4e1a8e8c04323a1131e35a84c68e9327543a4523d851248f20f1c1e326a549ae247926aa2bb00ec8ae414d8a0e0532a00c77328014e660099398a74b1ac437752f780764bda95ac68725694b961a692e4a33b098c8ce4579883a15e206cc2e501b1431602490c48b07160c9d250ef890643ba9fcc33f27f14fa61ee93e8a5d30cfc97452e787ba4b9a915c50d24552c6e2488b1aa4b7015492d53db87664f6a9fbc3b527ed4d860289360a6a712049a952db8d9e4b6a58ac6031629501e2378638a80b0b8417193fb8bee09129f9c121033d4fb61a68410a7c31e5497d53df913e18829d2c70f0c0d192e20b850125f2158c0c087ad0f72216440d80ab0c9614ea9cac5f726a14e063d688590a754d46280841710b61edc97c52fd827a4bf24e8c9d10ccd49b60299394a4270114909891aa4bb12e493c52398cf615ac24a51d5895630fa8e4c481118546e62b6852292170144485515d85ca0b7c888c13501e143be138809aa0e3158c837c501262141ae3e480f2a0cb16cc8888552a0bb4f348ea885ea0a705b4893501f84ea442a809c48708f93fbe07d80349f5f01648be449d893a414c7b5c45503713c6626a91669df7016c9164ea98a0214924ddc42313752d5e3f290ec926702fc979449d893a41bc49980510372114c458936120ba161c25389771fde) (q (ReplayFast.packedGroup 6 0x2b2434385a1094e12c425b84352346480c00b93b91f02509c7a340d3abe6018409a889301a6099c56486870b420934253803d011a1ec43d387cb00fa03e410d81d70bd213bc5f540d393f600f404687b10f96106403087ad026a1e9c03e8ac3019e0344007821f043a45743d988050fca1ed43ca80a1122e38b4856856f035a06cc1fd87c50fbe061c46b8ea9234614242f9871b01da034a48bc4190bda4c6427f89170cea3f346e895f72151245e2f68925122e075c28e80f8912704d401e81b902e6095c178889312c21ed43d887f10f96571c07c800f094e07842c3843108fe09eaaffcf87295e3e0aafec01b2455517e488945eabf70d8c0af55f988fe16843438ac909625612afbc48f031e51260db949125f609fc1b19449017957ceaf995f588a63fcaaf9c4532be337f40a255ef8ae219e424a55e99d6a1cf4757514d89064532ae4d0bd28214e3e12595c8895317dcad881b908321ff48f2881b2772570476084ff1cea0d8c0c7944f095144960bd853a828b11440a240d38f6a1eb43f8878d03b6034c0679124850f033406980cf02be22ac3c9817506820d1c0d54145850e106483f8061007a051405f848304d2027404d81b7002e01347b795e902ca3ecc06885070f221f5c80c814920fa05d49c755e98d0e06dc0dc816d0496557caf4907cabd72e649d68b62abd314042fb84192bae450438a827f2bd105160308ead2bd62d343da87b70f2a57bc20c85f7049a4744ae0885b019a0d8c0a284ff292a3ecaaf7cead169a1ed43ca87ad0372095c20c91e52772570483e8fb306c657b60c79418abd73ab401e806108323dbc09a8b4d0f6a1eb43d887b70f2a1e9c3e5807d158603340688fb30bee09348f295c110b641f41b184ff26b557a6a039104abcf0d9c7d955e5849a49a2af1c2f116fa4eb45af55e18e4e575aaefc0dd292957760db85ed12221fc43ca862103c20e2cae055c986ce5702143c451050d4d5e2838a62850f0a1c7f9841926ae00f4756825b01121ed448895c3aa7a420aa92c71f2b394d5e05f804d293e06e439395d720fa37b4a478fb2850f114414351f38e3a5492750c2591d39224e5eb93ad18410a1e2f684191fe63dbc03095c3017e57240db828704ca224c52f8fb302ca025c42a801720fa4414280827f2281224e230848f013a41f40b294631f650a1e05f8135008e37ec6fc8df7010206e41788727050e575cae389d720fa03347d9848f23e62154aaf818f0a223a8403580bb02be025414a8893066a2fb41a88cb2850f0bc40db80470f9e1f1c3f887950f1a07840ed949127f6034c06785890b16087410f828726ad570e7b7813500c23fcc02385ed08323ab412d90d70f5a1ec498c87a70f9613fc03e8ac3019a003c0688fb3247e057c0c795c2abb70d2411055d98e4e14a2aebd1e510f63aa27efc6cf06210ff61fe8fdeabab1c9c0dc55d382c2449aae8c50727324deaae7c50b02f64dac04380110f5a29fc42c943b10be14ec3209388a66f010c99b55cd849e095473f55cb944e075c51c55c9849e3fcaae3c0472b8b0bc407855c391ae41f2ae0c1b727f556fe48d8a7f10be12549c48571211156f612e825b1fc556ee17881e0a823099ca08423b85e208eaadcc8a12a1d527e132949ea0c3093c830555184a655420a3ca8d028d56de24791f2ab6b19e433b8ed09a3b347468d8334ab67092c74f55b1849606e2ad7c7d5111214eaad6c84708551fbe3e687eeab5750549fa8634ab53093480255a7801e0782ad2c15f02b20e841d582daab471cbc1e355318dc21b94349869d2a6155ee12a957a93f709544fd55a183ae25aaacfd0a928ca3e1a7f5c2551fd5052e0a3814b001e1174122559d87fe0e5aacdd04b02b956661de81109fd709447f542298452088c19a48e582f2239439a559784ce05caacac3a102bd514e1319452ab2706e412b8f52ab23083c1098334a8a71a1c11585a328a650daac4c31d2b11563e91586aa875307d48f592c30751563627885e8ab1709440dc533f8e420ffc99f551382f2544aac4c31b054d561e3618732ab0b099c31a872d24055136022944d2b071c844d5558182f63b9aa86c5f72a1955fe3908528aafb05e439a557b849a4002abcc5a32a3155de2b5849caaeb1a141694feb849a3faaab9c5db0c6955c629283630e2a0f22ab7c68723754c262858185261155b66538cab0ede3292ab5c191118d55a69ba8fc6a70f19cc9c3556787d219b2aaec2932ab953a617694e8aacb10141694b5182c62d42ab1c6e50dc2179aa86c0452a19558617382eb03e5557e247818f016d557614b8334a57301a41f392b8aab705e4aa85555a17a0b5295cd2b92aa9556620382d8a50342f4940555784fe19b2aaac1f929cb0b9ca724add80da088c2e38adca9331ecc402937485f70c1417d9498aaa7105c6e85499866a1d4c06f9498a23f01ac88f555186ce4bec0078146aa9f0fa41ac840caa9b1c7c1ff839aaa971cec533876b0ee22f12aa4c45508a2425aaa3c6e10b62177aaa2c4ff02bd550e8f291caaa83086c16854af8e3e52baa1ac25f28694d2e1a4934aaa7f163430e4d9d9b36367419a553d8e3a52baa9cc5c1108212248b392190bce13442d386f513d654e2a9dc25f05a554e64e89232aa6f17b4a8653a3811219ec9d1553591b22582a99c8490f9a03e2a98c5b10bc9) (ReplayFast.packedGroup 6 0x15b49bf445781a6115c7bc806d22fa034c7bc806d091611242d98f810e823e1a22bc45701a63adc036917d110d4e1e36986aa910f034c75b848b00da11242d98ec10e823b1a428c1ad237a21643f047418a0217b433a873d14c6193c443887a8ca315a47634457a566115c069891b0f621f2c3da8911007604d42f68651212e47cca77858704b64e1c7fe465181a6570a22bc06d091611242d9891b0f661f943da88b3026a17b422b864f0ca209fc5378175035a06ac3b8806d22fa14ce2b190a888af4acc48d87b10f96457401d81350cea01b421380d322fa115c42890a9091601b422485b312361ecc3f287b10f961ed445987b70bda158c0d68175017a09fc32b86db0a661d0442d841d0022106c07980f10d8222aa959d2b301a6567c22a8f6d1d56246c53f885f2bde41eaacfc67708aa567c036848b089216cc8f78f710ace4e249c5873d1eed567e33b959f2b7d57560eb81d32a1d56fe036848b089216cc8f78eaf0ace4e24af4938aab3f19dc8f795bea7870bbc9e1461d849e1872959c5ed01a64acc12a85ed01a6567c959ce651d5a3adc95995d4ab3f034c01c80890f6a2444acf95ddaa7a425aae1c675212d567e01c80890f6a2444ae1803901121ecc40287b5122247bca9e959eabab47bc76055ad953e0cd414a80bca8bf18844a7c587286912a6a2f861c81a712a40698ddf08a612a4069804d017e4534a4f8451083206e483f894f291e4adc0b08fb2a86b0154a1a5579849645ca254c4530951538e029825f04560c04abc4b2d84364962254c0d308a212a4596925f129d51be43d8528965b18fc0298263087608ac34385a303ee538c2f149fb8b5a11fc59644a98bee114403080d3083212a4a3795ad13f657548038b4d0f6a1eb48e8879510360334ae084ff0a0e0d8ca4a8fc8abab00e42fb841915761ed43d689110f2a206c27f953d0a0e018420c900b2b8247441b180cd292a3f32ad6c45101a612a4a37894f0bee018420c8ec31d0600f40db824f24b61194aea87fd10361e34ad695c0abab093c44f953d1d8d56b628380cd06c6525473a546fa8de56b49ef907eab5b00e42fb841915761eb440d93df23ca141c83e93931f6555e6089802f24d951be75693df845616a4a8c44a988a201840698419037251bc4a784a9007209444b087b50f5a1e549ef9007036e570492d91e527721e341b18465214a3f24066935aa7bf09444b087b50072244402a94af201657742c394348953034c228946f129e01540dc85f71d863a0c12984b90e4e10dc254858727bd51be0dc845101a651bc12889610f6a2444abc925d20fd55e62fb8251295e1c9c310858700a650d4841546f80a63ab42d49435897210da935c0bf249b0134a4f4817845655e20a2c22b2ac1034e229881701a610649268d7d1ea6051405f910b04ca06e41348f83224e05b4393926b2bae3e02926c81701a602fc20c803b026a11444a7912722164d84458824904d209942538587037205b49359435249a401aa1ad435249b0bc407c87cf0fe24932a1ad5e120094aee2539360929f57c47f94817902e034c05f91c908a23dba40bc8170b0e034c05f88c308ca11848e492b7221e1064228907f0bda4aec84191f3113e1ff498c85071f6605940c79425037202ec1b18253129d4aee20c907d2576575c0b295d4902f034c130804f0456558405f92b7221e106451594351f0e35f47c1871d2bae205c7c054358876034c05f91c90456013c040826123d628aca75863f118611848828af703ee06fc05b9561221e179437086f5250e2a7c22892bb883241fc83e946f1f65205eaaf924b286a05b21fdc81705a5034e22983fb01a636b62288eac81a7114c1fd80d31a6634dc6d68ec31cca16a41158ec700ae10dc25385f7007604d420c871d0ade575c29492bb1d8221fc28387cb2b5a39d2af9c55709be156aad7c18f017956b602b8559094e03e417795ae960f56b43d843fb88a2034c229803907f604d401c845301a6246c3da87ad0f6224443e58b072be657fc2c385a923e6420aaffc03908764e1c84195f78cea1c748915387845618fc02b8437094e03e417781f503f2097c0e081bf037217249c385e2abe7034c1158453083241fc02b85a9086e129c8f280f301f2429406882ef1f9256be0fa81f9004a509a583c84f00c2034c1158453083218fc13194530b461a1ca1b811503ea55bc2f192c3102e47942d982d320fa110414a80b109822c1c2ad43fb9afa3dbc6bc8dad1f06095404487b512220feaac9c795255d492e247924aa0bf14440c7905ea71b038c915520390c64f328d5c56d271936b613187de922f16a42f440d388a2034a449d5ef1da1034eaf980d308a63a0c7a9803b1126401c48d87b5122227eca9e900a912736ac6d6841908fe1684afc87df086a06e4ac5801712c2550c3d693b9200a509c7ca47dfa3562b22069c45301a5142606891d081a700f4af980d31a6e34cc73281350a1257e4761824f1a6634dcafc8ec31d8e54f438e889f114a1ff44028a631d5213fc2838ec12bee39d23e2d1e510f517ce05e82b3016d1426ad88e6503720bc4763872107fe0e6c416882f0f96229407c953d094e2b24761418782f6406428595ae81a757cc0698d7d1af22d343da87ad0f66244440281872bf23e0c12d83fbaa7a3e1a0c3c1b92b2657fc6bc8d7d08fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc44880ae8627360c0698d74815f0c9c18c813f0ace0ba4173816b17d21f8c4448453015e05ec68d8d6b062604d46c381b317b20e0c5ed4be9864a0c8c18c832714fe1f545a68d1d203234625b7cb6f00592f0614c84910bfa1a0c3354b6f8ace020417582e905da2dbc229845517821084036803500aa013469488dd15662d344228e0702ea1ecc339845702be236c53788051c06119423b82ad25963aa25e0c2e705da37c402a84b924be28ec0898e191a5a058c5a694991bad2dbe18c8327027e2dbc448c0bf0ace0b9c2298455112235d46f881352392442c5b28da904ca0bc46eb48918a02020417582ed084201b49e088db006a22440ba80510fd243b46b94b6f8ace0ba41768b6f1a32114c22a81351a5a34a49a288dd098234fc428845702ea34ec0af8e6711b629bc2d082ad25852dbe1938319027e159c29582e905da0c4c0b98157285605d42398ab3169a1ecc40291a3094e2dba559c08105d60bb49a2806d098200d48de8037156622225b7c6a9064e2dba189c327063204fc2b3852b0d522d3422987ad0f6621643f2880523463aa42538715015e05d41898b6f89ba2da62b984f486270ba417388db14de0ab415b83c6815f46f487684c1268a35d2016c3131ade2da46e2802d05d60bb409a845308aa36e46da8421015e014401a805900da45d46a640af815e15745b48dc5062635bc2298db9026a3484065891b0f661f940d681750302236c6a64313805a2dbc2108bc1062624a25e0cb6f16d2371402c806d1a9a48b43dd8a7f08aa36d492d8b4d090234825b4cb6916df114c6dc4b69a2fa01b40648b691b9e1a8c34c8455277e36d42e0925f1b92371c39786890cf2546a5b4d17d00da0324351832306320c9c6b7813f026a4efc2088dcf0b822da46e487570cf22dcc5b6876b0ba22dba189c05506252e862889424907714440af483798ce0e2c628431388aa36d2057c323063210445f78d21015e2fdc6d88cd30ada2e141898bc7078620dc5d086a30d321cbc12685a31b4120de2b680af17de2e145fb8db119a60c4c5e383c317420b9c5d582eb178207646d081fb00a62fa2189c2e717560ce41748bb107a22e143518323062622f438e877b0eca371c5e18bc90d021d5a189c6bb0df620ec41b831305ba0c541b780e7028205aa669d45b17692fbe5f78cd297ef02bc17482e70ada2ec45d5838317692fbe05786a70d3215b45f781672602528c8938dc71b4216c46da858d17812fbe2b68be99ade02bc18c8327027e04d45b540af805a0c64175832705d20bb4669856d019603248ca8d6f027e115409a8db517ee2f744b78051011e00d45f480af04662fba8cac167009a465425c8db52176533613888f299a7334ca2dc5711b9d334e6d8832306321024351869905d20b9c6e783ff1996334c1c5873319bd4f7e0868351022539b612895428ca3099c11585a3286e0f040fa445781a6115c3288e6d2b3e4d4433b93cd10be0d74a1a858723e63afa9a8c4551d554ace18e832908193a867508e7e9cdb01b48be84570ca239b42b6806d091611242d994fd0842020402a8929288219dc2f6937f10be21941ae88b329b2193c13f873b14de04ac2e285bd00aa19dc2f6925b097250d4268846508ce161c2d285cb0b9e186ca8786ab0e2a092438982d328b60fb4a72819b02a2044a736c06d22fa194473692b30ada217442c8865116601b42458677299a16cca7e94d9098209fc537817508aa46f475752b38cee4e2422a8eae9cdb01b48be803929c219dcaf79389110f115484446519cda034c32884571d6e00e444381b927263ef404387b3100a4d5c84b4887910e3ada736c0d30ca23adc22b8e6d01a6221c0dc93df1ffa096c5a687b512225772736d0911d6e17b49a89072910f00e404387b512224acc84b465188ae221c7368650a95f161c2538436a93b438ca1d801124e139b602a806d091610842f6808122fa12e4760843729fa11242c3857b0982527473a80dd006a08442d48e6d1d064a6c0dc549d8ac605eca53853900225274444549581ba0dd4a4a529ba6ea1c9c12c8a948ca3221c22b8ead082e34cc036848b288217b48be94cd1d821714a7e84c109b2194473a95ad027a08bc37a929b0372101ca67529b9d5a105caf046518ca2529a736d3df0389399e73388da910f01b48be803908ae221c04387b50f6624443f2848b00da112425c8055086e161c2108081125217142e691f30ae6122ca7e84d9288213f4097813d066a0a5453781750a6606b26e8c48b00da112425c8055086e15ec210808101ba4a6c01a48878072115c2f68609090a39b404387ad0f6637444028fc70a0e298c4434e6d80722aec3d988050bda1eb4aa987b5122215cc03694cd0b8a510424594fd09b256b437a84d10b7a0374210808129fe1aac28a847d0e1e52540dc92b3295d37468718e6d1ba1554e71295531bf152be9ba90a8a5670974a574e6d882e00449388fb2910f42a48418fcd082e50ea22bc88708ae4acc069959f0ada19dc9e6885f06ba263475f871d23e654f42948587094e15641278e80908b21145a6488780da45f44434e67857629ba443c88708ae01b42458677089216ccacf8e670ace4e249c5873d1cd9567e01c90f38ada53849bf488788ae04d4036848b089216cc2b6867726fe219443387e9116606b487994d88e83) (q (ReplayFast.packedGroup 6 0x48b46ca8f190e82367241dc313169a1eb453f87b910be20ec17482ed00b64b44585922d02ea09fc0af84770a2215b49e68e1526fe19cc59f8e3e9077016c968922d02ea0ba41768d99107638f2189cb8f16c22fdc18986a30d320c641938d2902c2059409f873700b61ee417482ed014e48b40ba815f09fe14446f08e3d1afe17c439381351302206a694cb8f16c20c4c3dc807f064a0c8c18c8327163e016c0c080a91b2a11546c4841f00a224a40398f19051236725fbccd317ee3664351869905d20b9c893890b04ca0b0c39b8d870e4e3184627838318cd0c4e5b08b8f0fc2217443d831319a636649e6867b1b3d0c4e2b683131b324dfc22a84531b3636246c68f1926c24a146ca4313a79a15b417482ed02c205941899361094e148c29484ff02be05d40d681b10ef634a43938e429a5304d46b84313862611546b943138ada115418990ec9a4b06dc68dc0472b753466132816c96c32e3c68d8d3b163e1ee442e8b6127992e3e5c78d3b0a0e4bd443d8a631a852e3e5c88b8e97df1eec3dc885d131a15b428393cd103e182c2924b9182f22c7c3dc885d0f76263402d856d0a0e494c9e685250022182c40f4b8f971e360422a8ddf1c052e3e97b8455094e4d84701414584c2013c0a24b6f90ba4dfa559d1530f75054e057802d1566054c5b78d1702f20c8c1938141032e0ba4061890317222c7c1b387c31a4a099c5c782370a0e216a5b7cb6f16e20004001925296e3021c97a87ac96df05042b6850716e2351468c84a717de05bc133856d05d20b9c5a687b30fca20149868715078e0fe40d9812f16de53a268cc523110a1edc5a64bef85ce0bb40898b6f80aa2dba5b8c14101ce034448d816b0f5a1ecc8718805029a4c346a8871504ce50b20a9cab3005a02bc5b880e702a6346c68c816b17dd346648d87b3100a05d407382e905da334c0af817304ce13fc2b691ab1a32149268dc17505d20bb468b8d1b0302057c2888d3882a72dc40a98d17163e15b4690cb570f7d346638a8673288d054e5b8815317dd334e191832705d20bb40ab904b2855054e48d8a7f10be1ecc40280e7064a0c8c17482ed02d605cc0a9815f08ca13fc66982a71a32347633993cc9a33099ca2383bb01860b5a669c2670d064b5c38a856d0a49054e041891b14fe217c3d687b906460c9c0cf815319a617f424691f516de246c3d687b91486029c02c884112361ecc40287e51be238842b69213285e46ac3bd81b099a734640558a4319a60a2470e4d199ac657bc6b34cd39f5e029a5f7c3270632039c061813f24392dc6191832705d20bb45b88bef1a3235ac22a8d73083e11fc08a8d6d0086021c3da879523f6360c2fe90f9033e465cacb815697df115492f8d2906264b425b8cd4524be2dbe22a8d5296cb0bac17385ad03f52ace057802d08aa09a455991cf1aa52ace2b691cf06262c7c3dd87bf0faa1f948768d73009a23cc0b081671b12544c6ea4a5785e2092c09a8be086270ba4176817502f206046c4883b1bfd050e17582e714ad02be01680af02860c4c20f808105d60bb45b2806d006a015c559917d1b5d2ace2b6841f01020bac1768b6500da00d402a917d1afe34e448d87b50f661e543f290ed02ea29bc13f82992bca2aca5b2c4531c2a34b401c856d169a1ec43d987cb0fca20145b28e1908ae387414c8b6f14c638825b7c2e909fe141ca258d8c96cb0ba4176925f159235d4253813521da03cc291817501a213fc0af8d8c96c319ec6a14313815e11546ff91ef06252ace8be8e3e828702bc01686a30d320ba417382ed017e050c14c92f325c6005c8a68ab316c22d945d08e3d1afe527c0b08a3b0ada378439b810b09da1c9c5e34b6596ca35d42278d7296cb45343518699293e1cdc5b28dd7089e37525b2cb651c32113c7014b6596ca0d9c6c6844f1b112d96174872717652d86559802d017e02bc5b0802d22160994240925b20a52d861748ba12ba635fa559c02d017e02bc0a192f3002e453414c92e30d461a6418c832705d2039c09f8ab32392442c1328b61174238f46f08737026a1c9c5b84b6185d20b9c09a8b6516ce2d8417883671b092d862298dd6956702fc0a1829925c6224622a831388a637c20a1c0bf01020bac17482ed02862e8471f80d31c2a1084036803500a211546ff414386460c9c0a18175033647bc05f8319064e0ba418980d31b1a17dc448813f1aea04d45b383671bae099488584551be12246026914d28f219dc70c4143817e236c0a1831388a638720a1c0bf11b6034c70a8d8d091e02dc05d801700b2453470c86770286141c448414391b60c6419382e9027e0c4c6ba803b026a03445b688f716ce0abc0a1823516c502be0168b6f015d0c4e46d8319064e04fc5b0813506251bfe285817b0ace00e4ae7936b0022035c06a8b4d0f5a1ecc53f90e310b250ec3f2885f286214e429d86ff03624e241e8876f0e8a114c4738873099502be19183270a56066c04082eb05da1404057889108a62fbc210806d006a01545598bf788aa3622559c42101020bac176806d006a01540bd8ab308aa34a2559c4210ace2aca5f7c56705ce34b46c68b4d08aa1eb43d98df121c61f9402a84b924f9224605f804d1636236c8a6949f1122363470c8dd717d3094cae84891864a0c8c18c83270832034c7208de926f63672057c3270632) (ReplayFast.packedGroup 6 0x39f2752c67720393a8e91691db271137860bd8de099cf1cec6734db58ed636d2721c225223d39062d394f88fa700ec3e94e2b84be4d9a0f1c16103c51b0606e924685ef1b0417b45798bf215e270ec263286d37c61a494009bcf00b47154ac3808e2b0a6f2c083221135d6025918286d70b841b54d4788fe418a07ec05301f93486001927e8af715ec0dc4aa58e1211f249bc05b126d283e09a917492db0344905457b9be21154827841f1bce37945078f150102122c8f79345195e112c2b38501154a1204458936124b615ec25384e309be46947b4813523462f744b6887b02da206c28a9264954b37c45078f1500da10ec7528b4d14fe52cc42f8d4720d9283e22a904f1be2016c507906d154a12047528d7510892a966f88455209e15b470e844b22fa008455284d5090e016c507906d083e379c6f2925b25063da4287847d0e120a242ad80a902ea348270ec05b030248b43dd87bf14fe1f945a690ed1d4a377c7b44a0f9e32459c22584c1141d2a965528df188a641626f1c7b9103600349164de1a032159c4ffc13513fd35fe20c93189aeb19e424e4b3990be35fc42e493b82f23022225c44b16723c4c6ba8b391e26020449d90670372378c6f0845308aa415c8268421091611fc564925f235211f42538f6709fe55dc9884d47abde127259cc0a10896030c80d893b20ce09a459c4951817e42ea49dc93b1be2112c0648d4720d22544751844b0372378c6f0845311624d8482b85a509621a144f58de89a8f351c7898df1889625446bacea3017e406a6a3cf6b209a016c0dc867712a23a8c2408d471fd200f492d93611ece129c9e6813510be21841ae87c90f4e03e4aea807c9a8f25444bb8ea292a3112c0dc808508a6415c80d80c308ae3872254c6052505112e225901b1ed641342408ea3007235d483381b9095241a42f6867704aa37c2254cf6b209a120475180391a8e3c4c6ba906700b606e425480890f5a1ee4054827f08a6254482b4d479a8e41a40dc901b25e601b422990569c7f4bcc03482990d0a5154aaa4d47837235d48338e3f049239046a38ea29c8306e433b80390112114c3da905711664b8ca8f8cae9c7f390471f8ea29c8306e46a3c4811a8d38fe0dc8d7520ce19dc2f68039157609543d68a7f124a243498c885f0a364dfa6bac1b908fe351e22a904c938b17dc6ba444ba036112c4e28249167306e46f18de108aa1f7c82649c58896406c0dc8de31bc22ce4751803901121ed43ca845308aa415c826868715922a0c08a8e3d2352005c00c8fe920d227148fd848b1e252ce680d844b229a014449dcf6b2099112e0dc90671a8e112a254c24922160954751444b967241a483385ed03723dac826845320ae496c7b3803b1c7e112c49d8e41086a161c2d48fe90952092412d910b1d4539060dc805700a23fa475192d304b624943d68a7f1036217c28d84948897419c24e844b00ae01447f48ea304b653ba225c49d20ce06e421a84330b961ce4225856b0e3a137c5e34e3f8372419c00b84350b0e12748f9856b1222436259cd01b1ed641340dc845320ae12242e088410d0a005c24e8433167215ac5e14e3d9082388600b8a829c3b23748344975916225dc4ba4e1992ee09d270ac9d1053d381e2e092151c07199c4e88a6a9bff11bc3194df1924a1c7424e4de99082170459f806f05665374aae4dd784b619d42f694ee9b931c74393849c9b8f440486b4dc5a94a07da6dcc661237d280e365917b0b610ad615a8a029a2b344c6878ceb9a263452673cceb1a1e344c6734ceb8ece1dbc3b08cea9a2b1dec68a4d138f021dac6894ce78ece1d7c6734d138eee344a6dac75f0ed2337a583c045160e02326d7c045234210aa6d4c515292936868bf891a9b3f137427b4d9b8b0e4d4a6ccc3ff0365365625391fc9b1b15ec8d24d89875605ca6c3d44f25dd361628880830842404a6c1d0df048d360642e93cc9aff1f543dc88e49aeb011420b8507103620426b9c16510a935c60b391129adf557c0c78ba100d6523405d4d6d921a206a6b5c165278d359e0bc8a429ac7022c3da87b3122220146b0d0cd0c41354e08c83db26a90bde19e80ef05ed354664a8c910ed23202612cc251aa231241c28c4a9aa30e3c1c48c509a9b35346a88cdd0ede342a6a8c76d0f0a33b26a6c7810efe1d9c6704d4b80a60c040fd414faa962f22092c5ff0b0903fe092814f01fe46426a3c67b0939351612a950c8a8b44141f880b68947151429f847c824f128c09380e4947f013c96748078fba201c51f4d43805a37e269fc3e907c61c4a0a1c0570456050a69dc0d1036e1e443eb814c943f02042488a1f15fd34e61738d2d84c608ac2d181f49a5317042f34d1781020bac176842127a52ec646e94de97572ec45d5838b178d2fde3d6939c975f03440a64ba988fe4aa25c7c55f20dd25fe248897e96cb431c2f34b6188fe1684319483b82ca334a3a0d0df29210c4e5d48baf07162eea0a9c05104de2d92057c38b25f500b601680af02a60c4c6b087411075260603f841f00a224a241dc83b0f9a480a41dc3131ac220ec68b84551aa6120492d8d45026a4d8425381451a9600f407980f901a20bc46a38bf702ca354241dc8450e8319ec6b343138e8205e496883128e83114c189883b1b32363412a805b064a0c8c18c832712c21eb453f87b910be))) (q (ReplayFast.packedGroup 6 0x42f431a809707d24cd463b458583de1b4c364830726ba17a2223c23318c5110e2d185e883df44d49a083e507d20ca4196934706a244f40e388f518fa199422184470bd2245c0f785a305aa1ce42c284e71d9a12743758c97183a326c6068c7518f60d2408e85350f351bae79c838d18be30dc3758c149e73304460f8c310dd708043754ecda2f63584746838d185e1d8461a4e8d8e3a15ea63bc73918ee358453cc72114f215ea6b0cc93192e1d9c64d4c778e7212748468c771d69161689e85e90b461ce40f780c314de3544aa48ea50b0a12726a8cd510b321de43b08c868b33325c3bf8c848b0b09448c18eb4888f31f447a934106a20c34196832907d20f9489a8443268e237c07d8105227a199427484f1180e444c2aa844704c6168c8dd82d5145602f4061444787d20cb41738739088e1184236846f086644040e085990b0a16f4766444787ca0fa419682e7088e53dc336444787d20ca41968d6108ce10cc7668329088a16f42e684469ac30b9c746843322fe358422385cd088a3b368c195492111111e2f185c9268a111c515824923063b3479c90892a1a42d28c1c7210ade32128bfc47d084a4402746c465220216642ac848488870d4418680fb020a23d489e866505ce28fc90b826108c2118c23284670e7219b422184e9220207048cc4443a27a0b9c2f485e715123a342cc8443220145ee62e8c5f0ece318a89ac351045644f2895c46d2889447e1f390d8a2271554603844a92ab10cc230846512a9442605d844500e5440625287130d55439637183e929c9437e1f286e5042a539286cc157032d4076081813ea02f094c74e4157ab36055a7f7cc8918b20e346164f5584223d527cdc38d1e253d5610b820a98fb0f8c9a046ebabb61abc8d686ea98ef09743938c32981f0974604c7271ac5301e6038c0918ee14d46434c098a6214bc63e4c079812301c2968c0e816b01ac14880b497072e345c2851f17053bf608e83490f353a966158c330a3e309a746d27b2829082e0828fee840f082c1034e1991321abc37d8dcd849e1ca26d9c35b27624d726d8c07f20a5211642281b89b4319841504bb18c0a11f24bacba1241a02ea422c8451dfa25d480a8db108a22ec480b4bef8a024f024bacda11eaa01544ba8e8d108a3bf42b68b4d08a629fc80b885f150623745f74da192ea3a344228efd0ada36c448d87b30fca114c87694d7202d2fbe2bd937f203925d66d88975221521166d08455202a016c02a8db1108a3a3445895d30b423e6c5f7857a908b114c42292d1202e0604541844b0af63c647524da19b663d5422a90151b62373400b81351b42112c5418f190af63a948d58e8d1c32442a6e6cf550ada016c09a866f22fa112a6d0c455202a15b428081811b4206b474687e326c226346e650d7a8ca22143f481ac9b6336c406549ab8e3a26aa6d8cdb10371433685d80c89b6336c422a90149b6306e46d88db388a6405a6d8c1b911624d8436884a700a2120403f8db31b622a0c2bd84b115aa4334225855f0a02435c80e848913ee27ac42085c10e16199c921867311ba016413f938925b23bf286bca1b26fd43368f780c8a0df1814574506d8f72206c05384ff262941ae13781f6a0d31f0c77d5067a5f2418e872922ca0b30114903922ca0af174427e504b93a24b52823ca0b16992fbe0bc9253014e00445f74207840e00d2822c7090ea940f620b91e4a06b12ac988502b8ac24c4280dc72116d53f86af78b6a9f5319ec5b54f61ab4e03da785c6d503f53a6e1dd87389c4300f403e4a8d86ce52dc0db8a8d25f5373e7f183671f21338e1ff8ce29ac31a9434f8516925b26341ae8d60917b4b9408848398d2a1a7c2d846ed867222f41c188390dd923a645b88e89153059c4964807900e22a25b5d03d0a872dac2a18f6108aa373a64fc80711092dae5b5904b20552dae64f8b6b2069327e74d903d0a863d8492f9045203615b464f904125a629fc42f937f1e32411a6f5c5fd091a47d264fcdeb1e16060464f92d11d35327e2a18f61207a157c6f58f0b0a5615cc64f8fa902c203245c24c9f830214ac0a088f103321f8443d8b93181206c475480c7011e059c64f8393093937ae2a18f611bd63a6c8258dce9bd700e46f5904529c240f42af8b6b206a4dfc46e90469bd7150c7b0904b24be40aa6e9d31916dd373e6ef902a96d7114c81e454396d641142a18e9b1fc2412c8158135169a1eb43dc903d0ada114c6d0903502ea236c7858efb208238848be4b6ba07a150c74d8b4d14fe217c3d687b9026a3f842b684531b424dfc81a8175208e236c7858efb1e3241022a1c1351bd640f47f0904b2056373c2a18dd30ada4d84829857316d6114c27191672069414e028904f895212042468ddca09b56e49bf4fe19fc2032c6f5d03d0ada04d401d903d208e412c81591cf26c222c482284a726fe37ac42f801120d53f8681e80c908a6237481a4deb8b0e15b42d485a11fc241149bf867710be37aca3e824904b23ea448581650939412e22a903ca03749747f04ddd883e377494144a988ce12a2809c29d15fd3fa628a851315a924b62418271125934ee0238d3a9f5f0804895434f869e4fd27b4c1e924c13d9e3b78d0c9e2b3c541c4839518c13c56624838d189d39ee236846f0e25344e89a8e7a9a1f339c6878d1319d13c4e2bd8feb049e) (q (ReplayFast.packedGroup 6 0x1d7ca72840516d5111e28f84ed016a07bc1d883b3073a0ed41a884468cfb3ebc3578c74888f111c1198b7e888f19f420883e916d622dc617875f088d19f61c08405059e1acc33e8c2f84663182480c8c9170519f633e88b78466317a33ec67d0466305233ec67d1be11ace6488c9318361acc5c1867d8d5e234446588b7113208cc62e87730c2e11c4394867d0dee18fc3ab451f816a07bc1d883b3073a0ed41a88c311866308c60886d906922de46148c1f186a0b3c617851f1202232261acc33186210441f48c350ebe2daa614c3e5056e1042480c86b05c224041ec8201186a458c2738a0b185204746004c5387ca0ae42084b8386921bba505c3e90a8e0c2c5bd8da9027d1bf62a385728d671acc3578cf68c8f1bf41ee886b04661d14622864521be32322aac6fb0c2e1ca47d786af18e5147e6188df1186511c66118c5d18c2318c6298c5f0c2e1be47d780a30e5102d627880b4838722a448585b0816b07bc1da83b31d42041c5c181ef076a0ecc750810704160ec4752839d141613a437080b50192101415b94e50b9a483c60b8c6d038610f4637851f1919070e634851f18f502d60f783b507663a84083820b016a0c0450584e9020a175c1a881c322e215546038c7f07ca1734334903f2082191c2b78c3c83871b4c2eb86e107620ed420282b705921734a72806b017a0864230940703864c6a05ac2e703de0ed41ce83b304161b4c75081070602282c27480fb020a1b841d8835107ce447ca72934500d602d405880b31d4a104405f82c90b9a08640e1918316f6037c355850f0aa21d342388c6d982e124ca434c1798ae08cc61e447181a6114c107d009049a3b1205ad11f00d60f9c27486e108e202d45bd9171091e1544239820e9417175c3a349898092431425595328e8f31c4640851f1925082e10581071d41085e3dc87c68423013c04b420b83de0ed41d983b106a23a8408280fb06021d1c108809f042e305c105846108ca31b45058437131203244a88fd698db2e1c208421783de0ec41d98ea1020a084404f846300fe1d1c21b830113120b24a988216981b05e46064c1788d208c2105c21103de0ec41d98ea1020a027c23284610e8e0ed41a882e718da2e1c278820b08212e1e1f383e9120d16fe232846107ce0fa42ad42118e8e3a840f7830107660ed41a8833104222e1c636421186a23a84082874703de0c04198843704220ec41d983b50b7e39fc5c38a0a8e930b3c06545bf842207bc75083010e8e0d4419885bf0e922e1e06582cf2b191d262c683b107660ed475286191d1615bc2148cf28b7f26240f78ea10602084408284370b7e1d22505cea503aa305a3a4c3511d421d1c0f78301066208444c480cb080a0b3ca7285e30b8617147678ebb01a6030a3a3cea1020a10dc0f7821113120ec41d983b5012e1d1c99a8eb118ee2de23a3c1ef07662e1a2dfcd3d1a3e1634695447191be577c88f8a9f08da11cc89742179d4207bc20282c9059e53947aa85e284230d4409f821703de0d44180821106630b244f8421183de085c108835105ce0cc40f7847104220ec41d9839d076a0d440458c31185a30cc611899318221eb435886fb06921bbc8b888c9186a21ac3af83dd0e8e47949704471842e08444c481ef06a23a84180808508e2344a23cc041203911c61738331880a082e167820a842f26240f783b107660ed41fc8351025e46442ae8b79027e04141808437171a2e1c99a82170c32010c7fb42179416021a108c1ef07660ed42788b8309d213c436486e1131207bc1d883b3073a0ed41a882e7027e041407d83010662101416482cf29ca178c90785c30b7e084410b917f08f244043a484711eaa11ac2a9911f1d4a55ec6368c1701a6075412a9010866307bc1a8813f060213c4042898907620ecc1da8d131d4902d61988ecd016a447c0cd848f227946460f783b318330ed45c14c17983a306428f8c16a307577c6d491e8a2ff11ec9db447988f211cc01a420b841617a224fc58d1745082e86985de838b0c040e2820a81cb049c072849f09e526261a8813f020e07bc1da83b1283e26248729417076645fc208913507ce2e0c483c9070ae545fe0f783b1076a45ea4c4c1ef076a0ec44c4917b8d0e18d289ec3312889435e2b190d6a26b032c454813ea25f01ac107c3290662083a895c46308ea18ea107c081041e4412889c47f087126261a88988a03b246c90880f898ff0d442084c6d991231b428f8c7e88d311a42318206991f11ec23a82068c8f19243238c8e805726d401580349fdf11ac9e448e991d219f27d7c6b30d72325a79cc3491f5d3c4e0dc845320913bf664b8c0d183a31ec77e8c74992b120c31941ef83de103a63ec9510191155e23084650aad2a661288a9896f70f9c0cd458583aa161247dcd610ee61d7c64a48f58eea324a2ccc7730b310eb61a8901c860f06fc0fb41ef860e44bc0f7430783de0eb447d41ef98fa07bc16282b9060e23d41678b7916fe08cc5bd458584024d2a183c1ef0d9e1b4c7508105058a0b3c08180970cca10dc1838c7d0d0e1612766c8df02ba44ac88f4ea186a204fa63bc619171916165bc8c771e263fbc214858498ef2314ade8ea08b0b309c629838d18e907be0f786d30d924d0c2c246eba17a17a22c2c1ef0da619942c293ad020a10dc08186c90d9e1a4c17385e9057a) (ReplayFast.packedGroup 6 0x17b43a3802d0232114470781451b56163437d91ef2536389237dc02d1b5616340a186a70d3218242d88747082e082e10586fa8e8f00b401f81191a66097404484510f5a383c3dc867d1c66115c6ae8b1f24ae05d43a38d908cfb237478c8d5d1df63892264c02d1a65082e01686090d461a6419186a9064e0ba4176883b02ae1cdc0dc81610e4e35e425f867c82a7129c95541438232132401681431b56054c01c824d01121ecc4028153028636ac126820b1132379c56484a726ca15bc71c48bb85d20bb4288935a916f09fc14c92691c65226610588988993132408c47318a02157c9b744c982a602140618731099200b46c8808502d62d3428387b3100a497c6f3889994c638e2264c02d1aba016c3a3817509922d323a3c05b05d20bb40af8511169a418c7124731805a3574191832719a636440cb817916e9082e10585011c49054e0168d3302a6383c0288731017e126c0698145229a09241328e331b56379c0dc8b1b036e05d43a38d9106ce224697d88030fb243723a3c1b91bce1a8c34c8319064e0b9cae987371af204fc393813505e22fd2398c15313020c9419380728df7523c6c8415380a2345c37d8731107606e412582531b56054c6f3473180a2345c6ae84811b221ca492d8d788e534aec97b46fb80a2345c24086a30d320ba417386fb0136242c39881b90e52054cab08737059232b2398cd5d06460c64193816502ce36440cb8d79027e05e455047299b56242c02887291506379a394c1b90d461a6417482e70c121c9c39b8cb919660d9c1788d9102c235e237dc0511a2e1a8c34c8323064e098413282690e6e1bec04781b91aba379c66987271b22065c60646fb8d461a6439b848105d20b9c0dc8dab1bce1c9c5d68bb305e20d9c6bc93cf1b211ace6738d1519dd06be08c8687035d19f62558cf48afb36ac12d8d32835f379c2be81af005a093c6d5457d835e1a1c0a28de7005a095469941af823206bc3438de6835f00b433e8119035e15f406984571c1e014468b467d8cfa1acc22888911bf11ace4488e0e8cfb04642be81af0b321824351869905d20b9c97182b9055e568c30486a30d320ba41738731195a06e422a8dd48c8f172c6574599817e115a24dc0bf221506be016857d0b32357469981af23be36aa0d7c1190afa00b46ae85991a6600e432381af064a0c8c153950d051237e45cb80570935191e13195371bcd166608c8145005a36ac0168d5d0b3215f44c0805923e11666016857d023219cc34381451aba37e46f38dab0bda450a2bec1af0aaf00b4719449b859a558223dc949046f1dac4a0420b85d20bb427f850726b636420f7ce0f1e3238920e2cbad07062eca0d7c685023300b46df41078ad62daa082c841002e459c2338605086610d424d8ad4816b0f7c08c916281470d440f783b507660ec410586d3016a028c23d813f020a0c0408380c9082230a41f383e914de032c48588f3013e070c4a8846108ce155c352924309ba1a246a88c072111041e0f7847b06a204fc1808237038a0adc08380a307620ecc1ce83b51d4a06bc2b6824d201508de23d82cf03de028c05a83b3076a08da0e2c47b059e07bc1a8813f0602041c08280a3016a082c36983b107660e741da857d038a1d1c2cc8c828afb0adc2be8ec70ada06ba2bec2c9059e242c47995048aeb15245354555978a2f1c3af8bc888f707bc1d98351027e041c0518c1888d3095474743318846107c25f4237838a320c2cc8c80838b071464b8779192107b673d8550838b1dfc47a41af982e30aa07dc7131375028e10580a306a207b44f8822706a2028c17381ef041607b44f8840521a60ac49f3810507620ecc19884e7073a17640e280fb09da157436983f9025e4394a7286690d3a16c4219895508c205d40cb8445035d0716238857281f7082c05185d927ce07bc1d8839d076a511caef81ef076a0ecc1d883510416028c0f685d9288e501c9f380fb020a0cc42ae83f9025e0b9c0e2846708d22e1c2b990e529ca104486984e7277e199c2ad8175032e06be2aa8b79035e15d43f187d5046e43720e2c1ef076a0ec41a8820b014607b42ec9447280e4f9c07d8105066215741fc812f0c724b5c5c3857308f617ac23a857d191e173c20884e7277e0714a7282b1221201cc0ba85558aaa15d66ce80d31b1d15560d7851f97be1f82238c5112bbd111e20f84630c7216c2139c4670865028e22380a303de0ecc05a835118522e2a051c0b503de0ecc1a8844718a6147c276839d076a0e0433e8273183a305460d877301461552139c1ef076a0ecc05a84ed0cfa0d442238c530a3e0e742388c61192615d447d8c9b04e6191c464457587ca10442738a0b22a214ac77e4471869207bc1da83b3016a13b433e835107ca104462990df07620e741c082e708e21b8c87284e714164544aae81ff0a561d5c37b85750ee631c463c8279181515d61a4838104e6234446588b9113237341104471869219f447d827308e2234446588b91132155464582031c320882223c1ef0766111c60984ed03de0ecc61c80b518860ed462286af1706232c44c897111a222e4464912906921b641ce8c370df60b8410586d307020d443598221038e04fc27380e71876126445d84af0aea109c22885b1112e1824601872914161d7c62346b3876a0ecc62281ff040643946208c470dca)))) (q (q (ReplayFast.packedGroup 6 0x263c4ce81d7136902ce1cf865b07d20b3c208916906b20d5419b831f016643d499e83b718e6131c185854b0a9a2bc427b89470cc2196c1708759137226b44a689991826267408d83d90e8913de1f482cf267a0edc208831f073e131c185854b22d20d6427b89c30eb113de1678946898f197c32c874d12c6066a1cfc3e9059e10441ac90f5267a0edc63994bf0eae4cc42a7854d0d2a00c400f84f681672f6c31483e9059e10448b4831f21ea4cf41dc83b7073e0e0463984c70e1218b40cf819b0166258e4e989478126032a316c629267a0edc1cf874d1342153a263c30b0eae152c2a3854d098e2fcc4b18759012618b44a3896a898f131c6244c0591964ba2263c65b0a56318462d8c5718aa1dd421e84c697b70fa4167841106b24cf41db839f18bd153e384870b07d20b3c2089169297e153c63a4629a67a0edc1cf862918be0d6416791708c530fa416790f517b61d5c32d933d076e0e7c1c08c7308220cdc1aa862897b74cf41cf82cf07d231cc5ed833f06962fca5edc7090e161a7c99e83b7073e0e0416783e918e61044898831d06aa31dc314cc4917b6316c6028c1504061ad416f86d90dde25ac46481d7016a316461b86292789304e1018205182513de085833109ed31de32d92dd0b9210842438c7588fa18b43444c73869a0ec42054c718dca085419a46678cce08543364c6f8bfa1a0433344f589fa13d437994bc98db15bcabf4c2187163082634c6e72991082610488b698c7340c682877719b5150e33c8542988f1a0496b4c438dce1b942224c419a1634343bb8ce098771a0c96b462f863e0c6c0cf46258c4a18bc23e4c39ab32043261acfe71bd530c60b393c6985f306431c461d8be2187260ec26d1a95306e25f85a71e153066395872d1375305e22e861a981b140438e921a98171b3c1864beb890601340b093cf17d60322603c16504ca242a601cc011046308a5fdc2050c9a23023a2c82111aa4ba2346c86b22521d1434684ca97eb12ac20b852310f621fc40d88470bd646c48624bf1931a207c966852497d709a44794be7837236946d1807f17ce02fc777805b0ada11547f1848100a2377c7a781350e52114c3378f8f1fca112c28884d511624d842438d85277e483c2d0928320a6172c2bd87091fda156c2a886770512064427682a717e12f9e0dc8be7090211547f14be79ad23f940dc8da51b4601fc2b68f6b1fc6014488591271bbe4534124816d116215ec2c3904d25063fa48378fec979714440ac48cf8512093c95040018bda095414488cf000a000487d92ae978b0d646b04b35894e2cd25d9c26109352e5e2ae904c8a93041459f44a18942152428b423186aa08241184b8b876e10325c3d31d26712dd6071950a96e72dcc64c877119052dce3b58783190d171e2a2819a889301c42e3844895430bbc4c44a558be2094c52a4a57892238fa505cd19224d27c6393936e93031cac35549718532390c248868504564bcc05d82d9002e009495c4955a20a01a416a94550451226616f83d521e2226247dc3e914d523d620693e507c6056a45bc3f12925226635d839105e5216e24c80ef095d20ee28785508e8f0f048bc46fb8d924f8a354c15110451a9e3648353061d1a6608183b30d924a3a1bdc3af06f519f682289d50c71127e393951085db02fc46141ef894e366a0abc10d02220c040b741458e2a4dba08cc145005a04646f3815703de34cc1738d2d1b56093401f8417011a1ed43d68795116e0bb424f457d8bee216a176cb2523de38cc8f28e2485d701ec82341ef82ae05140168de70232050c34c83190d520c9c05f914d002e01344998d791c6638e409f80d3097e15bc09a8e0f09562fec8f7857282af05140168de702320b9c6968dab05d634cc0f782690372092c0ab41ef9aba22a441d8d791c7236442b7813501a249520abc145005a04646f382eb1a66055c2418325064615f413f82a7236e161c1758d331aba016c1738d2d1b5606dc17687bb1df643a40f742ed807e06bc17382ed107e35d42158d7908a2129c0268e0f022234a427491668afb357402d82e71a5a36ac2be91f11c6515f6592849f88a2383a175cd5d05ce34b46d5824d23be11444b088d91c6647b47074157828a00b46ae805b0232379c1738d2d1b5606dc01f84170906055c8a6809d009a35e41758d9101a24612175c145005a35e46f3811905ce34b46d581430d320c64354832702ca12fc09f81b9095604d41258be682af05140168d5d1bce04641738d2d1b560c8c18c832705d20bb415982eb1b2220ec0ab8161037235e409f8a5685d705e402d81b7007e105c92b87bb08a21e3c70780d1164a35e471988a92b6248f2105c5ed10b505163048143023206bc3538699005a082c0dc81451a66114470786fb05d6092412f89610b6236ac3d6858d0f722f2c33e8e330cea38e2175c02d041606e40a2811908a2383c37d860902861a9c351869906460c64175832705ce127c2d8822b03e649b4a958e390616005c6bc813f1c4a210409a8b730e7a38ca24fc2e7269e36ac2be849e8df70464061859911ba38ca0a2c02d041606e430481430d4e1a640a285b11b561634127811904ca1bec0b38c2c8df70c641938d79027e04d45f5420b805a18243a381451b5616340a186a70d3216c420b86fb1c66114470788dd041505160a281188df7) (q (ReplayFast.packedGroup 6 0x2a4c8c58b548daf28d45068a59150215d45914689859e06bc63a847508e611ac629917108223a84389832d07ce26ec3448573248657cc36b491f90ae3da4167840f1f1e31d49eb83b90166272c4e1875f138d215e7c7838518ea247c207885727ae0ee44e389c30ebe272c05988fe90af215c1c28f8f123e103c63a8ea514823f9c522875f278a292242bc385123e009c23588571f5d3f9e1dd89949f5f0e1448f8faf27ae031c47f4faf9d4a031c487491f883e231416282cf05720b2c48789151dde5734a0e839d123d3e3e1c2841f118a00cc00f85dd1f1e3da47d782c50c7a3d3a7d7cf8f1ed2009c1ac8c5308d644142ee85d10bae0e1420f88c50066007c20791711fde11a46e7913314493e3e1ac8c530ba20e1416791711fde1a227b4c463003e315404d82c5081d3a9620f8ea49eab271c4e1877513613d3eae6890e9e27151c1bb4f0b803e00c408584ed02253bf6758824d1fed3bbe9d58255202d3b36a0e841f1d623fdc71f824d13f13a9623488c49d433a847528b290ebe2c8a752c7690eea2d72750cb5516b21d8c58e4e8b883e108457bd5f51fe1197621284210cba2bda73dd5e7037138feae581d303aa2a1271ccadb18ea33cc56985cd1c671de45678ac7087a13945604385883e0e14210902108a6408a70cc56f16321dec5914df99bf22d743b88b229bf31df43b28b289be31df43c18b549b4b36945aa8783164536ae7b48daa9bd70d2c9d24dd596b21d945aa4dcfa0520a2477f4dcd94b208cc5514dbf87fe40526d5c47508c617742ed8636923f08cc48f4da39b4e368c50e4da7942e0d545694da58eee1df458e4c0592fa1ddc4b3488f911e30126d1c7731431366e37187011375294632c8a5099ef33dc50e4d698bb607ca69eca6514d21dcc5364d19858632b21cfc39f168533de503877714310e7e5a08777159d0e1663a847508c6107c8ce8687070a0e7c6a18c12873f11d423182670c72107c37086e31b4e34641cf889599ee2d4c5a5876b15a50e7e1338463083e007c1dd809f049a34aa1c2c68718ea11d420f846b070a0c8419686e10dc637f49918e0b0cf22d4c5a5876b081a2b4a1c2c41f1a861a1c23a8463233a31d41cf83851fe606e475682690c6e18e42b7824b112a28d42ed84f113f201ec4ab4385873e31d41c282691a79352e161893c9a7b107c21084531d55326e3808cf6870b107c6a1868708ea118c8ce84230c6e18e42c88707193634f451e8aad070a0e2456993f7151534f623a84630d0e18e421186370b221c048ce841f003e11ac33c8d3d0cda31bc2e6889519ee0adc04d824b1cfd34f620f842108a641e21cfc39f1937107c2108f12873f107c23a8463233a0e7c7f9847508c6467420f84210f17114c7f8439f883e31d42318d4308ea35a42b7825700861a1c8ce878b112a0ffc1cf489588ea118c21186371a321c042c8439f81121ecc3f287b510621c54042863107360e5c0d882ef06c605d41cf478b883e31d42318d4308ea35a42b7871504ae010c0428687233a1ba493086c313761c1c380808d0f6a1ecc41888950fca34f46a5878b193618c41cf8175036135a6343847508c646746b486389a7f11d423983591a7e1032679ccf3169e2d2c3bb8ad29ad3021463a80271ad2366c6a885731b3a509c0b78d609b3b030c656893c9b3731d400f80311b3613ac27889629b371c846bac56f164535466a88b1d16461dcc58c4d69810a05cc39089c69ac3271c4df8773138535466a88b4f0efe2d526a8c7790eea2d2a6a5cc75070628a4556876f0f022ae48968ab09a7b1c5463a8a2707362a2c3b78781152e44b45474d1f8e0233dc5a9876b169534665248a3d0ece290267bccf70ede1e045ac4d159a2a1dbc3bd8b5c9a2b2d4c3b28b4e9a1701ec4bc439f88e6107c018815f289e26844d28dcf057a0e7a67bcadf0ece2b5a67ac07b130533ce6778adb0ee62b5a677c7810ef62d5265cc781163932b64a087731289326e63a8473149226545178767289e4f941ac8a40992f06049124c938daa12fa648c3670295323e128808a991b0d5431441a5a9a648bc0d293069917141c6bf420d841a172263bd54920f531d663a8c7698ff44748624c7b88c6007c04d8099229a4f5a63cd289157931de63b841f210531de20f842118ea114c83d4c7588425522639cc73070a0e1c5224c73945e0e3456d4c6198c228bc1c48a7698c30e141c18a2698bf29141198a6c98b731645148395156931661c4838b14893156231801f01360edc04c4c3796724f32617c033003e168c8354c1388ea118c1338c2e97e709248a04bb1891e02042878bb097b7093ca4446f1863e1bc2578c67b0cf2410a41bc83707060e446304a1f8ad655fa4dcc50109564dcc862498fa60a43124b1c111187249824a3d06312350d6e283930321b908261ad82088eb31c041dd919a8e930d5416591708e8b1c1c39b465f84aa3e0a32cca6d0eee29a2316c3e707ca02ea314c3e5056210422bac6bb03a60bcc96293fe8a9f0e04207454d8766469a118c2b104610dee8fb853a82a305441f6837a8a7f1b7c18b8877099913de93380bc898f0cf49fe40b381660b3c99e874904e2024c34486610cb2131c27b853f11f5131e99e874904e202cc04982cf0d12196433083e9098e15d427bca1f0191131e16783e908220d6487a84fa873f) (ReplayFast.packedGroup 6 0x8cc52881770cc24cc44f945b598ea0e1420f802b19e62314231801f0b6a2914530809b10da0b3450e8e8b114f109420f81d303aa2a4c59b86d30b6121b61278fd68b6b31d40158cf3070a251404785b48c1f0b1c4a242f7821a183c45382f710da0ef4930486d85ee31d420f801f00621084549886d0bba17545a78b430f0a2c8c27884eb09ca260c4b18af5161203bc21e8f6c90db287467a8c7509e235d242dc425083e26b217bcc7505ee20562ed8a1d0bae2d3c3c28b2309e233d217bc1c70066007c59b8a29152607e435f8d19164613ac57a84f113060bdc40a886d09ca216c5844d1998ea1e142ee8b4e94530ef40f493af13a733d450e48a78c1e0e1420f8033003e291445389d3166e07dc2ee822b169e185481349d3838e31d421284230bb6173436285d7143a2d0c68a8b4f0682080c36e913b0f0a088455a8b230fea0b841e884f109ca458c4c1811b1611229e3078a45021a0e14212841f11de229c4d6c6c50b6123be20f92610d4e059c53048a78c1e2cdc522810d070a31d420f8a93071e07647fb899d1fc5183e086838518ea107c019801f08461ce4361872f0e0e0f041e188a7129a07ec477876f0c1e2cbc5428b11147217742788a61142225cc0b381d3097e3d440778ae68c1f1dbc1e083c30066007c361894d03f6107c4d68a811516289c27888c50bba2984307895f1402059471f8f911fe6068ca3c49ad8ede0f041e18033003e1b0c4a681fb07020ce435f898b133a28f451485dd13f238fc17985f1101a187c16e88a525ce2014986499d88c6107c00f842114c207640b2809b1fe23e442838a631fae21ec05f87b91ace3bc24c5c41f118a3fdc0ec8a3c91df04341c2873907820f0c019801f0d8625340fd872f0e02107c5248a9711de2cec30a8fae929b109420f85b10bb65072477c6c3070a1cbc380810d0e720f0454b83c3149200cc3748c75083e007c3c38b5311de23142ee898d0c7a2884ae681d302ca4c347c848a78ade31d2086c02b070a31d44d2898b138604343be8771138e272c37dc6c32271043601589a5070a31d420f810d1a32271a086c8a7133a262c4e189b109e200c400f84eb021a1bec36486a708c64f1c01589a5070a31d420f803322720efc4e589950ede11a44df822b0c79229e4d8898b138600ac4d2838518ea11d4231841f003e108c235803105de26b44a6810b1a96271c39c86c3097e1cbc89c89a913a61c1c4e580ef078a1dbc7b98f430492141c29288830be2229a6a5c02b134a0e1463a841f1a331dec4df8af78e3a23124d6c98b09e2270a4c5c02b134a0e1463a83450eee1e0c3b589c71362272c89c90e70d9a262c4d485730a56150413c89ac94cb2d2c5a9875f169d296639c87128d131b1c19846458ef226c2234c469204d0ac6275810c80571a241c2864500560ac46a58a3d083e2964164822b18aa298252cca3d083e108450b8a591e9e2a2c0e98af694b30ecc4df42b180561914344838508c6107c00f82b1147a29645328eef01360b2450b8d19069a10341f182331559346651e841f1e9e2a2c0e98ff704a63f8a52cc6890056191415b893c856300ac32286891a9500ae52c86450d120e1463a8475083e11ac6a18aa326463fbc656802b06b21b0c20689bb07720eec3808f4f123e19b450182b1056e3b32015ca590d1231d41c2841f15463fbc65686450066007c01380311a320e041dc83bb1e9e280c4ce8995138600ac77ec1d912d534661c2873914b132b61da910294b31a241c28c75083e29641a68aa31fde10341d98d6114b20d343448c75070a107c5518fef081a0ecc47f8463069a1a247f7840d0766007c1d8809f08d611d4991864518ea00cc013803118520b24335889b0b9a539406181f7017a1a9c090810d09d615bc51a8b11141a07547454a61ab9a3bf252cca5914c219143448c75083e346433d8cad076e3a941278ff31e9f08aca0e4cad98ea346433d8a590c8a06e438f8a9316aa1d9c5ae8cad0586248462d4d1998ea29643228d190d1231d41c28a590c8a3a947f38f4e9fdf11d42358fed87ca559a7f3c41f0066007c117840703e615ec1258ff69e9f0e1420f864518ea2a8c3448a591d4a11ac23a8a611e9e34f4336823307d210341d08ab10ee62ad27a7c2b719593b367a78ecc94b329841ac86e1070a31d423a8473083e350c2b78a590ae61bcc4dd8d3f07421c4c3a68aa3954619ec33a9080954741fc33c908a94b3191463a8033003e009c0188b230ec22ca41f4840d17160e8451a8aa30466296415b88ae9f5f07647fb4f8f82c2058c20693e507c6513a530cf8f18ea29844e3877909e226c27c7c38518ea107c00f8031021629844e3899d129a1de44d884eb135203bc38e8f7294c31a246b08c74923f118c00f80990586027a322c68918ea103c32293d70772247c20883591ac1247e23a841f004e11ac1f283e907ce19b405e8dcf14ca29c43b08a6c8c8b1a2423a8425083e009c2358421123e104419483e507d20f9c33680bd1b9e17245328a7114c21914814491f881e0e14019801f27a2247c231801f0776027c6898fe69d4b215c522491f98ea0fe4344835906aa368c1a6840f07020e14752841f226d215e520877314791a261c28c7508c6107c00f88c51f1e215c7b482cf081e0e0448f809f07760e841d9868906aa1c7450e8ea5948a))) (q (ReplayFast.packedGroup 6 0x18fc330865b14a20e7c10288c083d70fbc63a83f9035206845ae8cf30b960e7c6d28b55068a07ac67b830d07e619846dc875b26621c34295854113e62ad458483d505c210f408e853e87df31d41fc81a903422d746798b5503d633dc0158a5107de2914210845508a22514163902c87df0d1421083ef27fe115422881c7114e1a1c81643ef868a1fec46a86ef084a108c356823322762ad2186ccf3040608041cf865d14a107ae63a85d919e506a60d08c75102a068459b802b03522c8c21484eb15e906a60d08b37005610a457a84ef0352260a0eac6c703d5068663a877d034207541f741eb86a6042418681eb061d07560ea81a1005613ac23484990cba196427283f30cc236e4998875b0e1a14ac27885dd074e0f542c9c61914122bac4b48ae10b262a7230cc42914222cac4b98afd154e164e1a082030997046c21e82e10a7d12662348c750ef610fc015446998ea1dec21284230bb61b142e684f10bae34545778a1712f22cf4272913b06821b741018b01155a126408d82e107a20c5c43b843d099507560d08c750ef600ac0ea859309d611a430c8d150bae196230cc02b08ea11ac99884f10c3217342eb866a8c331d5c214861914211d5e50486b780f625a232ccb3b08522be22c9cc750efa0fba0eac1a118ea1df40ea83ef9c321774506859309de01ec4b741d5834219642ee81a109d619641f785d7005617440ea8a1109e2186603d897283ab1adc30c842914a628245758341040207543fb4659834231d43bd89ed09e2068c4bc43ef8342009c23580bd09d600ac1f7860f924e10a42eb893487df00ac06482c70bae13ac51c842914610e9e4f4842913b9068663a877707f2009c23589c319e6369416e860f13de1fcc32c8ab10e1a0ddc1f78db90a821d5c52880bd160a196c08e839f040a06845208941058e023c06341a187f20b741f7870d19e61ddc490837f074e05945478339113225040e981a119ed196663a83f90eee0e1c32c8c0518ea204c3fa8c7505ba0fe41f98cf30056250415d82a3148e0a8485d8845063a44d23fac3f90fea33ca409c2dd07f233cc33087f594a225043fa823314811fd6163808f01951fce63a8cf3084a108436e86df073e2c1432d85c90a820ca43ad465998ea1ddc30781a313dd183e63a82dd0dfa36922dac3f521a9164e0158c751c322b8c2eb857788522c42234c02b0bb6177421fcb2f08522bba20acdf915be2b6c3b18ac6877b043456f876d15a50ac600f803109e20ac21c2cf0b097d07a60f48a7285ef11cc018815d1e26056216ecdd50eee1dac5ae42b58dc61c040d789ba821b04343c2876f165108d6019801f1ad207ea110c22119722c62110c7850f062d2a0f4c1e916521dac58e41e98f061dc45ac410d96a61dc458c40eb96221e0c599402b821a00ac1c28c750066007c0f480eb15b61ce41e083c3044207cc0fd86cb0bb2176c3978c9b15a5088601580eb15b60e1439c83c3145e0f0453b841f14062b2c0ec8e8a81d7107c63a838501d615dc17b8a790056088442d8acb056a281c0eb81d504690ad62ee85d51c662b4a11aca2f077a29da075cc75070a107c38a802b056a31d41c2841f01d629e40f5c033003e175c2ee8dc481d731d41c282f7083e29e438a802b082a108c5698779158e139456081eb077a0c0c1d3830109e228bc25f8a9b12ce185c55e8f73087e01e428e80eb046907ae0158033003e38e421e81f90baa2b3a0f4c10d070a31d420f81e914f207ac1de846905ba097c89b446983d6107c63a83850eee1c540158cf3226e0b1c4a042dd883e31d41c2857705ee1df43bd885b05ba2c645978a8b09ca2c040eb8469142d15de38e8ff688d3175421e8b3c85ef107c210871d20ed07ae63a877b070a07ac11082f70bba216c51e8b2f11de18644c58a8a85ef0e1442d841f05ba285c51e8b2f0c3207547fb42dd870a31d420f8af6844331d438a802b070a107c15a41eb883e31d41c2877d0ef61c5401581eb04420ad657b8cf2844300cc00f863d142e2c642788d0a83d7107c63a8385045644da0f4c10d00560e1463a8033003e0bdc0f4873907820f0c0f5822103f61b2c2ec8d1f0e5d08861c28739078631d420f802708d608845308a410f061dac3c08a35149228f487392df017a06844874221870a1ce41e18c7508c6007c04d816702ca088452087830ed61e0451a8a49147a44e42b982cd0d9a15046d984f88443107c2108e8b049e41dc7db8f73036e011c81387f3017e3c820f5c1e9021a0e1439c83c300660f041c082f718ea107c00f81f3140607ac1108033003e07cc20f8a01142207644ce8ff6844338fc74541eb9482289c4fc83450ed61e0435a8e3f149228f417992df1026289445c93fe83d30bdc086802b070a31d420f8cef1be233cc5aa88c50b6a08840f4860f0492071c20f8033003e0ffc6df83bd075637145498ab50b0e4fe41e88623101a229416e88050a4a4c3494a41e9838e2d5467981e903d6174c5498b37073e1ad42bb888f0b25088663a8b550ed62d741c2841f005633cc4628a4504420ad432c822b08d2094c1199015156a059486842b587e6198415a4221948a071c63a8b550ed62d7437183450db200ac67981af1be22c8c2128033003e108c50e81f703e61b4c4dd913b0b961bdc55a839f05c20f44639820304421fd416e916306de) (q (ReplayFast.packedGroup 6 0x316c2ba423598a645c416282cf1282242449a890f122a1abc2c240fb820606a4015835901f613ac11a85d70cb245c41678202846b03ec275810306b21b840d4802b046a34fc206832307d226ec362865885e738fc5088a0103b227e211ac0fb09d606a401582350cb2176c27882e194420b7603d8986846b0e0407d84eb02060d64370802b07d245c408c8c1305ba0bcc48f8c55011e4b94614823510b60b82179c10301f60d648b886e10056046460982dd09d60bcc18682ab0406040c1f486c5129a4b9447f430d8dc2046460982d504be216c10142f382060d6407d802708d630a406186fd01790b86170842914ba284451c830d15090b865048a5314620c3453d42dd89d600ac2ed82c9040724d4214892681f7040c1ac81a918ea00cc00f8027006203ec16e917104060b241704203873e1a2463a80fb020606a416e835907d210348b886e100560464609839f09de1b1c1798203084a0e0400f80310842042c5c5894d0bc615bc863896f067a1b5a179c423084a1b1c89d842107620cc4179830110b6178c863856f1b990e7e63a80fb02060d640d482dd22e21b841f4840d005604646098033073e216c12f85db24da08d4362854d0c8a26fa1cfc02b18ea10fc3bc83178aee2b8a101ca810ef22a2a07dc10306b2080c18b85d7035e1b8408181a9005611d42398659152e1b1c20a80fa862f040c63a8033003e009c0189171059e15bc457420382060d6462985d7035200ac10184a70852196452e83e922e21d2420682c514220e041868a388407040c1ac8c530bae06a4015820309de196452983e922e21d2420682c514120e04518830d867615d2101c10306b2314c0d786e103520c342ee89bb040634fc4c3895b12a60e048b8833b0aea0b144ab430d8bae06bc370802b084a1a54363865909ea2c0a101c10306b206a42ee807b144245c40eac2cf1211040e0d08c7502060754563877915a60f744b385dd08d1075608181a109d62af401584291596176c50384f100f6259a081cc7503422b5c3ba8ac70ae6068463a8ad70eea2b1c0818a770d7606a456f852b0a82151c56089d903aa259c0d08ad705be0cfc1018a9b061a21dc46992e8861b068456b811d0db231d467981a915be133421e8acf1aa6196c1ea4203823a068456b86d918ea33cc0d48adf084a108c386913b177e36e431f865b14a20e7c1ef820510320c5c44e8877118222fc56586d1157907560d081a915be31d456b8775158e1504560854713b20474295810314ee0cfc276879b1579040e0d081d515ae1abc4d281a10406040c55e4203883e108c0848c928207068456b8c7519e600ac2148acb0da6176467b830d0406259c0818351061e071c9a5420398ea33cc2ec807b19ed07560d0802b18ea080c0ea8ad30ef22b1c27584f1157a259c2148acb0bb611a603d8a0683ab00ac2eb81d518f10f762eb8acb005613bc2148abc85e728d43bc8a3c85c324f43bc88ae85bb2d4c3bc8b2885431c847464203834226920d4c1a118ea1cec16e82e114ca06a43af8ad7093231d43af84690406103c1d089c2840731d43af8469081e080c1db89c2840731d43af8ab108d21bc4547838b07ba1aec16f86f90db6108c2108a410c3229a41f2865d18a62d0418e833706aa0d5c17982a1143225f4406863f040621ac3a591630a56046c26e8b048c3331d43af8a410b7308cc55842f3866e0d5417981d31431126616e81a118ea06a43af8ad70e760b8453281af0066007c20a8ab109320ecc972840f07de0b1416782cb0da629047b4912b03ee3e6a24ccc750ebe270a234c2cf128110561a683e3073a10320d4c41515ea068456d81a918ea0b7439d82e114ca06bc0158429166e1b4c1f792e5138d105616e81a115b631d439d82e114ca10541678944882b1cec63a82dd05c229940d781a115b606a436a93ed07df11d4239832d07c603ea0d4c2dd16aa068456d8c750e760b845328a93067e06a41aa85d31686176459b93a51192452c5fd862914d906a650e82dd1526068456d8c750e760b8453281a9143a2cdc0eb8b550d6a0cfc2f293a50cba23444658a6d117245ac79c82f3148a25141c0933c835306a457a82dd16aa2a4c35a833f05be31d439d82e114ca3a842e58b4304061b6c27684df0dde260c58488c9023610f48a591630e7e16e20d4c2dd16aa2a4c35a833f03422b6c01583ef16861bbc464914b03522874101845119ea25142dc83571852193453641a998ea0b7439d82e114ca00ac2ec81a887df0b7463a873b05c2299401585cb03510b863b3876116a90b7663a82dd05c213ac1f78415005613c44c18429166e176c03d8a1c882b31d43b082dd05c213ac01584f112f210fc2ed807b142d0fbe57a876115dd0b8617087610ec62c62170cb4f0eda2c8a16ec5d705ba2cdc015842915ea177427789d285bb175c63a876305ba2c4427885d712e6177403d8a1085bb31d43b182dd05c22b8c277896f0bba01ec50642e189e213ac35b85dd14110b76214802a834300ac63a83f903421cec3b2841505ba345427585d703d72bd40d4c429166d06860d08b5d18ea06a46d283f916aa0d140f58b3716aa00ac63a842915ea4e9446488d5229644a4170933113e62efc55a83ef09be2c221f7c6d9023a0f6c1eacc75084a10840ff85c9073e081421e8a51099a14ac9f742e199e6) (ReplayFast.packedGroup 6 0x291462d874901df462c50e40c181d6028c05a82cf07d243d4059847508c603bc31d8a4513062d5459b834b1bd610a435888cb15ea45ac18a8a930a9e030218ac0b50166028c52282cf07d2118c00f834d27b61b54205809f1a260c0419840ef816a03ac16783e921ea02cc0d78d9b0b0a1ab4367820307461adc18a84290d5e198451c92e9069603bc1c4858e862b29ec5738a3103b20e244b540eb835e03ac0d08d9b0b0a18a487386cf074e080c63c86bb062a29ec57389a907b63bf451843158d760d1436786ad016a10a433086ef12d6068c46581c70d5e45ac18a85b901ce0f6c17982cd1b651aee36786d7085229ec1c786bb14611b5e330838f14721aee1ed85b88d6f2a742148aa68b7326a421489b481d706bc0758629034103ae07581af159610a42dc8abc81d706bc63a8da51b36161436580eb08522b8c3c18af28c531b2c6cd45b98b0a06822bec1af0b7206822bbc76718e90ef636183bc88f71b2c1dec1191b350ad605a8463003e08de167840f01960eec1dc809e840708dc57940b58afa0ef415a8203124e15f40d780b50d9a366c314847b18e90ad62758576846f10a45994203894e00ac1de82b509e208dc10142b5877a1adc2728237005610a449a42378c5231d411b857d016a1b2c15a46b7894e15f42bb84f88d5f10a44b946618d961b3c542457d98ea0ef42be80b5124624f4330878121ce250448284f1034623e2344c7a11e15198663a857d124624f43b789488cbb0b9c36786aa8c9b1c04ac343bd877a31d21e8c3d707a22ae230cc425083e189c2d8461582120cc21dec57d077a248c30a8930844308845638ad70efe2b4a1dec0b50d861864498410d877a0434563464585ce366c4e546298afa248a30cc57d124602d43c28771127a0ad615a89488c2b1e0c4a0460f821612fa2bec57d11fd16e63618d9a8afb02d400f80310776183c63a8e9b0afa31ec2dc92e52682103408883590eb225244a087670d0e24f2307c743016916e61dd847307c60f9ca2745858d9a366a2bec0b507763a6c63d81728aef183c0154575a87e092c744451b8a36206a2a6c42508460b9c9c3452f85123c0a106c4250842083227ac41f08423f6c7ec844f1fad06860d080a315b506a605181a916b9100e3cf8402899b185c30a8b36898f14bc586449987a20e1c201423b808e08ea11acd3904690ef62ae83bc88931b144a643ef86824ffa17ac33d05e90f7620c857c840b1dbc10243db8786474a1eac5a914f90ede026946a85370a6c721439f8232350a1c6c4890891028e38a80a2850f0b9414342fb85ce0bea1bfc6851bd10d262b188508667093ca24430d84a6556a17bd5632a710b7633b947c8597438c9e5423b84ae08ea11ac0571a8d0866ab18a88840b19cc67541d580764442081c03d13ad03ee20c94c0816b2514051c10318ea03ec0518d51016a0b3c0ea40b5816a040c63a80fb01463544750874922e20d342078381066e0c741f48da1040a28645208a690aea2a3a102c7750dad0756019801f004e00c44a08775115d02d60818c7501f6028c6a882c527ae3d52051c0fb020606a463a84250842028c05a83e903aa0814208835504322d94534421981f6040c63a81a9016a0fa4208834d151e06841aa8da3066e103c1c085751d4a4f5c4e1420581f6028c0ea810318ea118c00f802708d6081450c8355059218a415e910501363672102c0fb014607545a58c75035202d4081847508c6086c1028d3d04320b0c42b86390c2e08d42dc83e90e1a0dfc1d082f6846b24842bd838d1561086607d8940840b10942108b6483ab040c63a81a901f6028c05a83e903421094210877303aa081420683810432285c1a4823516ca34f211acc75127a0b0c42b857504662a2c20a8aac8433040c63a81a901f602d41f481a10ee60754102840d004e11ac164862918aa44146ce420586ae342c6d341d598ea1dcc08181a901f602d41f481a1081e10441c0834d1b4e2a2c8c58ea5076e358205acb590ee62d4a051c0fb020606a401581af01460d5416587490ba618a42088b59168e29c41f383e307de1b64357820513ea2ae42ec86590daa2a5c19f8d530619028e07d8103046a028c2e582191432284c0ea86af0db2107c2119171081e0b7419b8357069a0e044fe89531402081416f86ef1192232c05a916b139e131c17a85b501ce2824170c695097d08662e583e90dc606bc0158033004e0b841ab84e718a645c410c82cf066a04844a086af09da0ccc8948900866711444958905112e249a170c2e100f625f2170c34905c20ccc8b8840f00f60e041a6895f0aea255c05988f886670b3c03d88f885c30b8415c807b12b50b868b8840f069a0e0416e8a4d231628941db899885bb45c418e83e91b41028e11a80fb020606a45ac8a2101462a5c16e8a710572103c1c0918b14920edc4e542dd835208d407d8a2101462a5c5ac83490d5e040c10082e106ae0b74208840d058a0e042ba8a4885bb0d2436c83e707c627d455c84e7161a2e0c08e83db11a9028e0d481af020611d423984150da61c4c4dd833301460b7211ac1a9005608d432c8a2109da0b72186c4ed130d08d607d8103046a0c3408180fb00560e7c05980cb225631f21cfc40f070208d41a68941121224d4ad08918861b040c1a68337058a0b3c15c84071242242448789151232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc40848a90816700cc08e802706b21b0c27584e1041900ce08e81e9004e1b0c23a8463016600cc380857d12f500ce0138c75016604342ee85d1006504361168026806702cc08e80270d8603ac37084250846178c0d786ab0e0e00cc63c819307a213942b9852b0b2500ce01386c3016600cc08e81e9003e07dc2108c75016a11cc23584eb0c2a13842a882f30432043486680ef0d0a54a4101410d8066007c0fb868709e902ce08e80eb18ea009c2ed85d70b9a02cc1de810d09d61bd463a810d09ca046a059c6e1078202cc08c8c18823711cc2358c75021a15cc2ad81510a561b0c370801f00621ccc39c86a3021204440b6818b03220cd40ff811b08d2259a08dc3d102361dbc50b8aad16022cf44bc83470995046e5a38a97130e2c3451082df0676046c21e853e83d3009c05a83c3267a07ac0f486310e7107ae1e18c7509d6466c38091d3021907a605a83c3267a009c3618c750232366c1ed822081d7028c63a811d004e0d7c27781e901d607ac27884e903f218c4315820d062e31e43c2843e83f302d40d481a1058623820f5c0270d861b140f540eb83d2009c23a846301d61b0c362863a81d707e40f4802706be047423a846309e213a4075820d823211cc23584210776366c9f28551041a086622a8451212107e601384ef18ea04740d086c309e204646cd81930bae04320f4c027023a07e410c8279046e07a213cc02709de028c37084250846046434c86ab08921b0c0f54237804e0ef40d042198dc202d42128423011e032c161811903421b0c35541f9804e13bc051811d016a1a8c34a81e91b3606840f588e10d320b0c22441e9804e13c42778c75023a02d40d492db0326175c22480b3267a04320c9c1a918ea02d432c83170eda1dc421f8c7907764d2208ec1f9004e064c08e821903d202ce42d844904be02ca116c10d09d608820f4c0270d8607a42dc422198f210fc3b786588433064c39c81f9804e064c361811d0dc21094019801f0846108408c86ab1832086411087070bba189c31581f9184a0bcc0dc844f1fc9088663a802703261b0c6cd8219137e26943b789ca84331b84361842508461aac3838c19016a0d64614933d132a266411989a08327009c37080b5032606a40d083e906b2238408c82cf182610320f4c41f003e108c01884ef0c1d064e08e8027016a109421180a3035206841f4835911c210341618449079607ac363913a823b009c05a842508460d4c36480a3023a06a40d0913b11c230a455a82c318bd047601380b50212433437082e7084a108c36486ab0e0231d439c83b5077e047415889a513621dc44e5411d803e1b2463a80330d4e1914115863d134a1dbc4df410985ce1b8405a847508c630649308dab185e467406540eb8c76175c31c40c182ca5332059d0bb019202d2013c0b3016a009c2358c7501d6225406082c9191a0d5420883e7017a0322060c0b301d604640608c75016a22540d4847508d61084ab18109081e0adc92192b3043104263658425083e00cc00f83b9076a306489040eb818202cc0d486cb18ea189c30c85d90e7203ac08483db07825072084c9cb13861dac4d240eb8e724e141da941c818302cc07581e9016603ac63a8895035e030420f811d0d9a108c25f842109be088425380b508e61094019801f08d615cc2ad81930bca1b94355870702120b1c342868703ee172439c80ef065e0ca48c1858d032e16641014109816a007c06580c9217618ac4798c2f02120bcc27a419388e611ac2ad8175112a06bc2108715016a0b3406580c908aa11440ca8193217637b47de8e1303fa3064315835b069e31840dc40eb823a02cc23a846b056a17a40758c8d0cd907a60f48c74844304740598b3318ea2cec3b5876715960ad4597420d841a2ca426389f4841b08344f2852d13c10836298853515f5080e804844f2005047605981a8818302cc0d480c10166196410180b508c6007c08e823718f104763b58c7481d717a410685de8183080c05986590aee10fa059c0c1016603ac2f480b5034204741f482c9082104760d083550bd103be2288455212503ae06080b30dc611d4231841f08461c0411680ef01d61b3499987330d1212fa075cc7501d60304059843f0f02080a077c0eb07f202cc1108c7481d71b8c380822d018202cc07780eb150a29dc2148a7b04f2047463a42798d9a1b8c380822d083e108c3ac8384845b1094211865c823b2a2c3bf8a8081df030410181190b0903ae38080c1016604642c2843f18f20fa463a877f062e4bc405a82ef09f24d0487a838107720b24179896a818311ec05980c101d6068405a83e901462d5419f8279156a047499e89a7148a3164077411d81460fa4177847508c60e0417a8639045a2c0c2da811d13e508b620f8839283a08b41158410823b0cfc23a84250a561504584811d12d61e6c0e38af50da2111a13cc0a3084a108c386913b06ee3c4c97886d10a5627cc584827915e90bd605180b505864f5c4e340eb8166354463a40c181462a4c0d0834d07d21b8c2a6870d156a02cc212842118ea03048638d3d081a0ec41198ea481830d3405a84110592179a059c0b5035e03ac16780a3018218a45aa80b315260d348b840b3816a0b3c1f490f5014606bc3148983084a108c35a92e9119645ac059913b0da22bd4490838105e902ce05a80b30146) (q (ReplayFast.packedGroup 6 0x4cb404680431fe5198677a8f3100864caca5b439f82860e7a284c4530372214419dc45303721064033866100ce114c20c958b067640142848f8086770cec478800323952146729958b1ca63cc476c850b10a119867418ec11cca142c33048778c1e16448d7486d88da23ec33647f98ff252da40ac453102a114481147178ade1c5c29248158b4250d440a485186ce32d206dc6810bfa124499180db066a1bd409e85a303fa0bf4313933a85ff12ec17f8110906748b483e481590a21a042fe84530832223c43b883312361eb43d987b9100a43a4811881508fe2d847d083bf0e2a21b481b488f90a21a042fe84531066246c3d988051e060204248887710d6408a43bc43b2909149e38a852690db1404293486b96c247d438a84ff0a4f2cc4293485b89561a0496b91af0e2a161c4c748578b86532a428c85108a611448e7902290a3114c749483388a63d6a36dc49102ea02c436d853a9033114c05a8f94902b438c2838b5b047a206a409c18505e920360338453245a359c7e347fb92423eb23fbcf6f141e41f23fac17905e91fce86d911285c31a8417047ef81ba058c08947eb8106037401a47e79c2a19aa32ec0610cb91ebe04192b106f91d5e13691ae8b3b020c06e814300ae097c180875729d6167497547a180721eba3cfc25f04561a143cdc0c305a91e160d38b808efb0bbc075477581663cf23b1c4b108651d66861866c8eaf36a486d94228e972dcc6324749924226ca3a3c299091a1a1414d822b2a76101c20282b103fd1d0e1a78b6a8e83168c51546398c0218e223dc50508f5166e2cd84308e7f0fe4aa0470588fe0e1200cc5a108fe10d400e8019159212dc2fe812508462d820f5c1eb0fbd1bf63d6808a8df348e47fd46f18abe140435b46efa0ca19aa36ec51116a1089e2478227045e07fa212c52b23463aa428084a70ec21dec29b81b30982109236dc73b1f59148638a898d0a411b660598b6a8daf0bc4af546c9abde3fea363c77b0365146e2f8851b22451b161b180cd2a891aee9b68ad48d6f11fc2d08b611b2a10c235ad1a515911ac6393899a8d5f0f6c5b546ad8ea619b2353c5010abe28549c446a386ea057234cc73917191a2605f8a0b09351986023865d81a206dc1b387910fae281219dc067067519660bc8c908c8b09940b3890a8c7b1ccc307c48d0c1d18e6287837c8c572bc45b54629891e56ba313c26d281518962c98bb48c332d444904615a5de2f2c1ba80e328c247aa307c50f0c0a0df22f2c26104f107be2eb81ef2bb117762838aae854f0f9418382a68bb317dc82a45d78e4e305c55745b9892a19ec75a45b58faa1ffc0a5459984b22a322c9cb6b07fe21122c7cde11f71161612582f1026a57aa2bec67b0e3a45549e645778e8243a22b5c24f069e39622a7d25b08ca577a28bc5f104a6145a2a6cbe7108914fe29f8465279d06be0d793cc8a8319ec792453f82c2037490f8b8c8a6b4a9495e4531801e346a296c2650935145e393805109024d8421a84a70b0e2a54aec44fb980e0594064912689eb301c116857a87df0d044db83ee893f096424f44f185320ac2266c4a72bb10e9e0b080dd0d820e9a265c4a72579131e92d8eda8947496c7c6447d9ebe377c813447b8bf6207a231c12f08c511d61d582d288e72f2c1a5817288d757bc75a4423891a0ec4211446984d209e2231c4a7076d113e41887e688930bc407541258b760492223c3a102b110fe8ba92a70982129c212c12f16d1108e246932321fa0df2210c8331d51107e2c0803487b719ec1ed440b880e07fc1bb43fb819a1e321edc56b25fd0f461d88516803f007c5d843cb803e18921e1c01f231d0f0600f9590840f007c10343bf803e48821dec01f09450ee600f89288763007c38243a7803e379207ec01f01f90e8e00f9248870b007c87c437d803e11f201ac01f00690d6e0b98b88869f54f445095ee86971444aca8bca868f09b49b843458496445219fc68505b10b3e2f8824b059d0cee98e91e086631fbc075431797e21eea18ad5ef0e4215ac50a42f5a3124372179c71106f90b96280855f0a490b8e117955885bf16a44b842cf8fd63492166c87f0f9603aa15ad04b18dd0ac6372952084f324cc00b8491017e1a1452b809b08ce4c8a11bc49d045b092c8f8422184963492106c2691751080e1f492d483ff4a1c27b419384c634b470e86870456064c14c83fa83f3098414c80bf092225520f4d217090609a48ce822b1c3a168c30081e883d709248f841e98e8e07d20f2c01f00a212a4240807f053212440f2847c815f188405781e083cb1204028928311621c2c921410d89fa043427d41af90be0d7452a41a9845628aa0d0c0c316f1064e24886810bfa34b414c866d0e02205c8bc4151803e037402a8034825307f4927412185c60b943c6411d830a489208dc0830a2a27da086c6d114950426283880e81f300fc21540f5803e0374026925102b21b040cf862f024204a490481e5021503ae07c800301e902d60339253000648a2059cab72bdd028e00f8a6b154a0c2a019d1d71acd00ae12c8844803f007c01540319d8a034c75b40278d861cba00fc027016a11d42318421023a028c00f81a9034207e447083e906b22914167840d0c722d3c1d980ef0892133200fc0eb023a009c239803100660d641dd93e50746057c0598739003e) (ReplayFast.packedGroup 6 0x4d44280855f0d0634bc01685fd232e2d8413387151d3e0b9443d90e310b252dc29d8e7302ea08fa00cc02d00310a3e22a80470cfe0a3c330802d0db6011c01685fd0d061b2c5a685070f662014293870500323c6a382c04316e1149e83a852716c11b6e810902f0d020062365cfb100323efa330c455008e010c3308f011f3e016c08e46618a02157c2fe86830cc22d343d687b311e2201435b8f1a8cc33ec48cb8b6124be092438a8dc71e890a3e22a80470bfa1b2c14790210e0a40ba147c04700861a0c3308f1b049a41d402d80890a221eb43d887b90f4e2c2c053827f02ea0a3c1338b511eda030c4d782d4851f1a0c14746cb808e010c2fe86db2042157c28086810d951b6e02380430db63c6c02d8c968db714042af8683008617f4365c6cb01121ecc40286b68d9709245d4467f9d224d44728805b0d0600b42fe86611ce6465c1338e9f06ce204c00c8eb88cc300b432ec5fd232e099c09245c78b8e02da318c7e30fc21f543dc93128bf719cc9c443bf808e3a421dec0471d3e3afc1ff85fd055a0b0c2fd848d077e19b40b783bd18c917ee75f83ff0e4215cc75c8cdf194a108431881d719b1036625580d9242517e62fc8e8104a23f922fcc24d2b651656862888129a1154e2af850114364e22284d02f171e3d62239c3c30669108e136941a881743fc17243df88c211b490f86328677141c98741718c6a4b0c8a7404782e220541cf804708d2114c106865c82e3019c0238483102a09a461d807f0d0646dc365839f0bfa1654211820d08a605c445484510fed05c60338047090620541348c3b00fe1a0c8db86cb073e17f42ca8423041a11a42298451106641f40c087f70f762fac3ea8fb31cf64372023c17108a6011c40a91b51b5905c640a804702e2205ca298193018505c60b88047102a46d422981930cb905c60b8848d08a606e440a804704c646d434185fd0b464dc4115833b191e02d43d68fb30f720f7a19dd2f90f5a17a43dc864d0eb105c602384530372205413186830b4608acab792c323d6323c3d687b9101a290c874817504fe1fec0af40d9a81a14a2023c0d908a620540238267175236b206cc0d9102a17f4341804704ce2ea41cf845302e20cec24693230cba0a645e094f31f5a170c1b8840b044e0b4a19dc453102a099c5d4833b0f6620143d688590cba142440a82671752114c239907c8a13205421d821908e71a0c24882991f5a1cec133839f0562295c5e0850123463aa42b184a70e2a14dc36d8635288e130457f8b510b9e2da403494c305a505c622988150bfa1a0c02382671752036419d87ad0f720e7c0508171091a144452190e902ea09fc0618b5105ae0b54171866b08e6101407090d286774e7c97c8ff282e3019c40a82671752114c89f804302e2325c83e417180ce10ec19d40d9902a17f4341804704ce2ea41cf845301b205c424693230cba0a645e08fad0b861d4c113936903fd05c640a868304ce2ea4229865d053212447d6873b286611447d98ff320fa158c9cf817b2701036640a85fd0d06011c1338ba908a6028403388190086021c3d687b30f72213c4028a4321d209fc4068175091a19ac2d984410982030c16a85cf0c6a4b0c38a85530aba4c340b84047902a0e7c02380d90986049634181248987114c6d643df948643a40ba850881b3011c40a839f0d060364092c5fd16c2168423f925b159205cc21a801b003a487c0928515264a469206cc45307be011c40a80d90cba04863418299031e0a3a06cc4530372094422983df008e205432e8bc10b66018422988510f6620143d6843b01b2086483e40d9909e110436f84c5098644fc0dc958311ae050420c80430242420c20c94651d5247442fc85fb0e4a036232ec4511e390f7e0238453102a1a0c2fe83df2b162d842d0847f0106496c4b08173086a1ecc00d8805243e11b4435450984fe0a3a1efc453008e019c40a86830876562c42887ad0f72290c874817504fe0a3c41980450677325c10c428f891a14443a48fac847f168423f8ac9086a006c00e81250d9a4694383950a829715a4a2b404788a620541cf8683008e39d47ca939f0f6620140a58fc7003205c62288fb28297468c253845115923eca023c45303722054341816f047e12340238e8306ce092c0a58e5305323eb47638a7507fe2dfc61182c318a1052e03387f4808f205434185fd047e12349918453037205bc023839f0c1218fcac5828f02960a645e08fad0b761d3453a81710b4201543f9414bab1606e434186090c7e3bd4045804315321ed43d6827f0f2a052a147c4532b1600ca11fc16f008e205422981b90d0617f41478e831d8206dc28583670496158ca5b817b0fb61f643ea87950f7e222411f8a430a7609fc729873b092219b2147c4530372205434185fd0c1218fcac580b50cc2020414c84911f5a29d40b8847f0b422d8402a91f522260ec4554417188a60a3c428404788a606e420c81711d06399402385070cb905c640a833b091a05c422981b90d06182431f958b12c21ed43d687950f72438c6b383df0532052e7d68a7502950f7e5d78ed8867705c440a868308a618fc19d8509053212447d6873b14ea0f7c7608e650ac6061a1efc45303721824ac58961051f1ed43d687950297438c1b394f5029631745bf8c2307be19fc15f88b5182a2024100828e90a3))) (q (ReplayFast.packedGroup 6 0x19fe022936e8ccf248498b91188cbb318c32e8d090f02337a32ec77b0ef21dcc66e464d8ec21de4670463d906e312462783871895149e6608cb1071632da286c50f2959043e25d810e894306348094469988236d4684876519b90e46373943c86272edc5dc876717790a7e333829f0cd9071618981c5070e0e445d343f187ea0fc4336439585b60b4c14c80c2872750840ac438f9e2a30cc6108c228553353488b8d030ed6336a109c683052e45dc7d6420d99061d9c643420589aa156a092cce70d66343c102877319d9045e08b8125199e0e3c66f4125872a0e4c6654117996233041c88cba8033045c02381251c1e0064241820d115209c47bc91af188e2ea425090970b0e1c5483990910ac226e2106c047024a045c8168469022e04940238019090609a410682a9042608c483990911ef2140442d4469822e04940238e0f003211a481642e585e21082109c125022e011c7de8f2703723ff412583670032120c1348c3b0552446c848819903023272092c0190912170434085fd13a24c8c286807f0906485409282e500da084a092c07f0906485428881248a1b0e7c0a243bd8e220de208bc02d0032045c13883bd0943120c2fe807f091a0df42868681264621da1dec3bd0032045c138804717521284454802d08d211542938f6d1e36167e09a805b22e90ef60928018822f006401683bd0552120c2fe807f091a0df4286860f022e011c34093230b22325431e86cd26a60cf2154c4830bfa01fc246837d0c1e1a0c13482a8877b045c1de8019239e011c25043bd8032120c1348c3b0e2a011c08b83bd041a149c754887b0f723bec22a8f1a8a4f115483a43bd877a473c00c44a188aa40821dec1170032011c0168469067b5214810421380fe120c90a84890bfa2c943408212824b01fc2419215091217f434085c11c05045e340833d024a045c00c807f0906485424485fd164a084e2e082e504261f9a19ec01900fe120c90a812500da0b9624485c118de113438584a0855318dc8e19446851f032488541258d020492118c04d02c223ca092c019091217f403f8483242a14447034117803201fc24485fd0d06120c1349215288e0ec48e240e987ea4b5200cc0e900323a0c01c80870f5a1ee40238ffd022e3bd4a8b8b24822f00640748047298903a600c8047046240b4023801904623adc3408e111c1a0a3c793812504ce2ea483984170702016c01e81b7049a25843da87ad0f6223643f8878d0f4e09fc142828101d2086c3cd40e9849a06dc01e88e303b63884074833d022e1a3a092c0471d6e3c9c0dc93370f5a438c3da879504ae0aa483981b9008e383c32c81251f790aa60238f2704ae4cdc3d987e50f5a438c3da88310f2a016c20b91d1019a011c82c865921223ef42888121212d0a3e1188019008e3adc0238b4d0f6620143f28bc105321a041478267175241cc15485870b9e238c169807b07f2425c2b781b28553099c31a90970e2a15bc754930d01b242447de93931ef10a3e0238b4d0f6620140dc828f094e0aa456490728553011c7098e0f169a1ecc40281b9051e129c12681b70f5a1ed441887f1178216ec340849105323eb401e84170552086c17281e100ee01ec3c680cd077a167c29390910e9a563a293cb4d0f66201475485630722411a1dec1b90d02124414c8fad008e17a484b864d2a9e1c8467142e5808e4cfc84b42a9969a1ecc402828f0852238a147c04718da425a118c8dd0d0212242fe85c113a22c941548231003234cc34084890bfa17044e89323028908c646e8231051e1a0424485fd0b82274459282a9871a0a7a147c39f0d0212242fe85c113a24c8c4209321246642f41bf9410846300640dc8b2504fe237411893370f5a1ee45858f02846300640dc82570d0212242fe85c113a231bc9918b25073e248411888410bce1bd49194231845e0acc15482312b562e645cd838317390486390945907fe05d4afd8396820f29fc9cf4019820e011c00c8e8108aa38f473f4019820e011c14780191fb1047640286f08033041c023828f007200b434181211de6016c22a8ff100323ffc08e865d1f250486147803908aa0b94090428f820e115446e828f0a02157c2448b251c7a170413f8ef118de0ef4585428f9c7a3c647fa41078a4e041c244867f0abe14042e08c6f0e7609344b087ad10b20a3a33fc5270cfe010c0838b251c7a09fc22a80870f5a1ee45858f191e3d1ade26085368a4f149c33fc8dd020d149e29381068cc33c6474a45279c7a11543408526828b210403781448a4f393c293854b9e323aba293c05b091217f42af8501167e170413f8c6f01520ef639d87bf11160a3e29b823f8982459a0a2d233217a1bd4694410788aa0a3c11f83bd020e010c2488081008e05121dfd1f509fe1ada0a2c6810bfa051481043bd80860ef422a81218bfa124434182990cda0ac45e08081005a011c2e1856d010e1ecc402814520ea1d4c83d822703fe0efc82481210e424c347d843bf84ce4da20a2d1f516c213fc0a243bd80860b96280855f0bfa124434182990cda1cec30480470c7e021c3d687b325fe21643f288050a7614dc8d18897084a500c43a423f851e0efc023802d047e3ae42b693510bfa124434182990cda011c697808108fe47d461a91b70a96092413380bb057e0ef211fc5fd09221a0c14c866d0e76) (q (ReplayFast.packedGroup 6 0x2ca172c455210d068e3968199194500c62b481a3003215cc01881b907fe0b94207872119be2754670873d20750b961a381a3006215cc1c882690032120c33e841703720ffc2b485012b0621ec172873d072a338440d864319920adc5e442e58e42120c1ff801902963cd405f82ed229a4024026824b05ca3e121c8c347034600c40dc8391082e1c84aeb43918ad2006476285010e4219fa1a3c1a3006206e41ff85730ad2006484090230e7a0e54226848304d211140a58f1d05da092c7f9414b83023bec91a814a806315a40d1803120460d1c24188a904e20e447ad4347834600c481183bd272a3a4a018c5730ad2068c00c8267006211cc39e9081094a3b1424188a9068d1296280873d0ad201146408b4d206a4dbc3d98f850eca1f940b181b102f63f2a239c3951a0e0fe44ea93ef0cba55cc169403184ce15a40d184730062120c45483470e7a129405f937702ca50cc20b8bf517e23d1c4449124894b15a439e85f7082e140481e845f10f6222ca32853b03023b621a3c39f003238dc7c2850128ca165443d84510b0e1ee484a95851df613449a28f34806311cc2b481a3003212942698347272a00c428084170bee117c445853706f713049a243478ad2105c2fb83471ca614040c0837a868f105c02283470c963bd481e8bf6868f0d1c38a95d689a7006413385691d8a14040228b4d206a4dbc3d98f850e2a1dec3f29447036205d40bd8b511f9512962b4873d0ec23b14280867e88e7099c2b9856903460064840873d089a120c454867d1ede061c64381651f65113600c85731d5a1404840873d0ad217dc01c8b4d26de1eb43bd881b164e52fc56243539c3a08ac696844306a6302a222c67d1985108e148820c879f510470f430fa08a1d54385837c8347108c00c8573089a0c3c22a81a286df103c2c98cda834715940d18e8f2052120c39e8d07072a19f41388592834715940d18eb3017e2f0a187c455061d068e39e8d07072a1d6c3ae94bf0eaa27541e783f519aa1bdc682865d19420e1c0bd81a306de114c5fe882509d213bc4398cf9112e33c2187c565005a111439e8d070dc61d6c3ae94bf0eaa27549f783f50e163314650868f1b9e3874187848304d219f2226c5730846006422a844d0cf215947599029090602fc1348501229a19f402686db1eea24bc5f883f9026a2a1a226c67908aa11162b28f231d66060458f87bf0fca5164876905111523dd21b9c48b00da1cf42b2885d08164e2c42c827f0b6629bc29e844c861f1a7c34a831b02b6542ca2780dd04ce0c3c1b944238aca108c01c92fe884715945a687ad0f6621643f288050849104629293b910f5102e245806d0cf2159439e886510ba4e2c45988590b662b34226845d0d6d0fce2299020877b006481d43959a0e52fc66d43918a022fd219ece5f056b016c11642a9a422112214fc72126dd09b699b90ff2b05089699c93d92611084e6a682a904261e0c3b88d1084270aa46a68ce90ed23392106c3910d9507c62688444832708343bf876d1931036e1de911901060df2023c4611bfd006600c8225008e1d64109819304da164c20785fd0d0207c414e829b26fa036c0658173170109b62fe8681042607c414e8225008e1d6424893230032064c14d937d04da07f214ec491053a1ab2136c0cb2b6d07f62d1833503fa108a0f8c21304da00640c9840f0032168c136821303261a042fe84911fda07c2136c33d042600640c9937d07e60064340821304da064c9be80cb0ecd09b61098019044a011c08a819326fa09b43a4829e84db0cf41098491056a175411280470eb21a042fe93230032064c14d8b1526fa168c3ab826d08e6189c211846523d628ac1ca833507e2404a1cac4d3094a129c284433d8032084c340834703264df406585330ae6189214fcc77053e0e547b5429fa0921c842054213853e0cf400c8213081e1a042fe848d1fda168c0f8c1f108211ddea2094ec8ccf52ec333477388da380a38bc5050e2d1dae23b886c8d7f1afc9634575870215d2096c06f025919363bd864c8eaf168c3ab43b5864a0ed2286c6050a190546041815085f7123417d41a5809206920abc05302ad1cae19c88988387059c0e143b5865e44f20f6c50f03d90a7e19e821300321a042d183b5081e17f4136872b23762c0c14f43b584260cf400c8681068e103a109c33d0032168c1318e1d1a5a55bc1da821319590cf619e81150031102e8398eab20ea102c045476786262daa1cac4550432513475b433d808e08941ca833c856b1a042fe82b4872b00649be82630d0208ac1ca43f3a5aa0fd41f9897e8ebf0ddc1f586688eb300b47074509a05a14247484749908a09447484225844a3c6434084890bfa170415a42258d0217f400c85a31c3a12242e088dd0fce089490c429f9fda0a7a299c56f0a651cb60c095808d1f1a3c78f81791f691a3e0c0817b1dc50dce3958373078d1a0e681868f1a0911ce2fe93230c6a1cb44c043558d060d543bd878117a50d565dc8773177507c61aa842283cf0be40f381f108e51c96244838d0e0b310c36545338ada14ca0a7ca672a96053c3c18bd48dcf341c682876519b51b6e5da8bc30ede2f22365d2331bb60cd226dcc25037104b626d812c8d67006ca45468f8ebe341a189c3130d1e1e043b78bd48d1f2f343b58bd08d072f3c5e68777176d) (ReplayFast.packedGroup 6 0x16c8ba854a825b114c46e8eaa82470e7c2508123007202cc7bb4123808246ac05986770246030c2fd8f2482470e7c48d87b30fca15b422990ed02ea048c1d4908c82470ee42ff907b195e4d145378215024e0a540fe8d2d1c3a16f4091812d060626022ffd0771f6e47bc37f9084894312842ff8f75003200e47b983db1eed17fe06185fb0bfe3c8a2fdc56d026a411c1fc891b14fe217c3d887a70f5a1ee4020805b161601f49e6827f230d128622983b90c8619347b68f7500da2b7414c8b4d15fe128454f8a7f031e0624114840710be3dc42fd953a8c9b190c32680190532246c53f885f0f661f942b6845321da05d4537867da0ee194691c907a8c9b246c3d987e50ada114c83c90ed02ea29bc13f864d21160ea632883a88c9b1ed43ca87ad04aa4abc00991ef210e19262808b448c8715b4229825f02d6190c7ba8f430dfe1d1c7b8464392361eb43d887b321c61f2c40286430032124414c864b02ea1922325c91b16ae1eca324c04114de02f483b8fb100b209540688b5b1326307c11c87908c8701047dc813501a24c3482380f10e2a4f0a320ce4f00b618de14480a90f722174235462788a63aac312c22b0c471a1417b461f8c3e3dcc0008ed48c3f246c3d68a7f0f72217caf7861196263c922ffc91b0f5a1ee411584530bfb1a143cf827f16160bdc78d43a984be387434385a304560ea22f7c71106f9176e0258dd8864f0c9c5a845758e4e15c62c68c3f0ae2212c22e946c8ae34c1461f456787c60f9ca0c45658a22361a29ec6230c3e161c22e8997086d14265a287ad1575136e07f803489a729e439c8d04894b2f3c239c7391b521cba226c5072a59043e182810e87fb1f0c99343e188a636f4028848100fe4a0c9b08515094e154c33b9033092212a41be40658ac614049ba806510f617b46f14065830214049ba887b110a1ee442c8de30fd248b403180ab0a7617bc0d8806525da0f841fe40078ace417497f86a70c22001a1c1c5010abe0e0a1dcd4411be90c9e36093f328d10c96193832500e60ee2222c2ef03a908fe11f8a368873119436043b7a50a0eda206c17b28f10f967dc85dd20a10f7e9209468878b1eec05543bd88a64282003c00728b90eee9a294d514dd0e0e9c88aae86df14042b19364868f0f1426d42e580724dba15ed1ff088109b633583f122b5068e2539278833b1cdc20985af087100de2b0819d0e2a00dc018802d0a02068c12485a1239e50d47498dc71eb5068e018802d006e370c0a185a108fe022431b419d80622d8401b802d0286370c044c5ff0c021ad201bc561006200b401b873d00320b942d0808919fe2c9c0ce826704c609a40dc81a3057a4fdc6558cd103ae3a0c01c8e6c8347084c67086c324c21ccc66887070706335a0cec02d0062168400c82e5011200dc39e847f232e11143008115033a4d4c24d919b09f6068a0cec5a119fe064c8bc958b19a20764741419382861684afc811d8dca1b842ef40378286006471b80370fbd022631a8267037200dc39e87211a1900de13480191d8a00641338263037209b4804402d8ae600b42b2803101122f0c8e780ca805b022401880190cf200b438a91cf15063a6401b8730805b1684016847f16c218042ff8dcb238d02262b280310032064c2d082e50ae60474683873d01120dbc31a411d806215cc00c81930aca00b408e8679011316842b2847f239e04545649435033a0d1c0b9919b086a180438383b1003602241ef8c571d4e0d9c73c411d803200c417285a116c218d408e83b38b422b2427591a90dca177a1b7cbc305861b9a1a3c575287e3a9a172d04513aa2d8208ec11d05862f243b08bc6823b19347b38cde8113168423f8435006e022408e87b28327064c01882670aca15cc58b91970bd651720c9c0310032114c33c8267005a465c3ef846f1886387a018c031032640dc2b882e5032600c400c8573207e19e41b783b3207e19e42b8848306de09c44548fa3204a3d742838bf485cb064c018903703260064018903f204a502474a419380620064299857305ca120c134867d068e41f41dd82311f0212ac09a819302ca112c1ff872110f9064e640819318d613bc5ee43bba8663f1c1c88f8111520134225914d0e4202fc2928f3125ea21ea1c8d4d1251a47621a3c269068e08c422a8390876705946404391a10e3dc433c8135092a320443381650fd23664225434784d2120c22a90871f6a19e42838b1717e2217caf742e58ae614cc018834705ca41f4760804525f21ed43d988310fca20141c8844b0e4231b49b784ab09fe3e0406e839584a204821c8c267072a0e447c04395a5f243fc06c439184ce058c40b95a918550b961a385730a6600c400c82e50cf20e442258c8102e619e464083ff19b657bc18a885f09fe26347c78a1f06b20d5c25384fc8723006401885330ae60d1c172867908aa3abc8d58f7102c632021a3c5730a6600c400c8347089605bc1ff8c8118ca52fc0c98c8706b210341f28c3d0c920b948534347803200c42b9853304ce0d1c83e90a71d82105ca198045072a52fc1d98391190e0ef466143b3803252fc1338cbf19020eec1d986350d0633342ed8ca70ca2074c80243958032429c133839508e611343bd936e889b099c6328cbb077b1944ad443958722336c3b2936e87231d843208984868f0b9422a8eaf0072)))) (q (q (ReplayFast.packedGroup 6 0x494c92b8673062f004418b438b809e03045f585fc8583114c00c8f1920ed079e1cf81070246114c18181e707160ea478c878b0ada17c41ef904904a60b021efc26108a637d424681651ad6119c1158685162a18540ba83f1163e1efc3f290ed1eda0f7c0df947a8753114c78c8f1a8717114c78c8f1b17223ec20f3c4531ff204b483c82610456079c82885f104a615f484741e7809e382c03f816522fa1444011802500e228ac5e5815d03e60fb40f3430382460c0c2298f1b20f241d402d80191d4641dc33d907a8607048c181838b00323c8411fc23f21090e2e8438f23146e016c21f430382460c0c1c583a907ca08fc78685f104a611ae2be8f2487cb0ea422585f104a615f484443a987ca08fc0b282651de235541d443e582ca09947fa8e01075335ac108839988ce0dfa1c5c609210e3c8c02d8ea31546423a181c12d054e0c0c1c1c23f1dc50c0e2f882a70abe0664347830300b63c442b989e286071504a3c42a79e3e2e447da412d9e462e447dc4123817e048c22983b9025a47bc83c82a716360a6405c824f031e4a1c7d8868505c65744824412d817e114c09682a705d7093c2f882c18afa41ea096c0bf0ada071c9d990870582422c134914d0906013404e8f75025a04d4828824b0dad0b06843850125c609fca48880311164f02153d07900324ed2091c0bf08a6048c2298261054e09e48f79078854f4adc05f910f04c2114c9da8279210e17c4280812d20a24dd41298d6d10f504b692681650b1e3dd2091cff927663fc2083c107024604b43204215a2fa1354288802302af156c5df815e825b114c75591ef1d5e11ac09682151d6104b62298eab0cee0dcc75a4123820e3acc00c8eb1025a393c2f881571d5e157c28081231bc621720abc4531d563c647594123803216e47584107820e048c0ab82c1054e0bac99b8a7f10be57bc1f242eba3be3c32153d3dd1de1076e12b8039036e57041c5838705d6076a0abc4530072041c0918157054e0c0c00c8f2320f2414402d9337244a1eb40ba87b9126e495c8438fb9090e13542b2851124890c0e153845307520c0c2bd9077266e1ecc4028f19210a560c846430388a656f49698a7f10be48e483d9239093a3c641c19088854f3fe400c8ff72b7a0e620abc45302460a9c0ab410782460b04083830287cb477c792410787ca477c221810710bd110eaf78f2487cb3bc458786c886070b04061830300322d3453f885f08a619f45a687ad0f720f947908efb1e3242121f2cb4d14fe217c3d687b924723c9477d8f19110d0c0e2a583028733258453f885f0df23fda160c03908a6048c16080b320f600e42b682c101663fec1c9cb4d0f661f943da87950fe200e42fb824d036e45ccae0827f14de05d40d890ed035a01ec47186ed03b50c1e47393e88583055c22982a7803241e48f78687003207f6018908e82af2d343d688590f6a1e54229815703fa237483b41fd969a29fc42f845311ba19420b8cb4d0f5a00e428086ff0e620dbc5a286b90e324fc420e841b0d21055e22990791ff2422c0ab817523de421c9a284c12381055ea4d8a6e8247048c1cf81fd02ae05c4727805b0bfe0e7c313417188a6055c7558e9d00a604b475984571d62098c1158d2d0b46387417e83070e2a05c442f885d131a4ee47548e711d5e1ddc8f395ec82e311ac759415780a600e40ab856d169a030c53f885f045605c431f80b326fe4f34339908d04c6168c95a82a705a905c61158b4d0f5a1ee40b8801904c61a1c791951705a905c601c845307523bbc3129077274641ea0abc03900a6114c04083b90ada2d343d98805058218fc22b80b325fe19cc115908d04c634b42d18e1d08860bf451591eb060e178c38a94eb0b9214a49a284a709d2055c3bb8a9f052a05c2160cb4d0f6620143da88310072014c1c980191a5a387482882ef0e2a09441cc82c11d520d8c7dc95ed210d0e4e5a68a7f10be1ecc4028453090a19f42b688dd00da4144845937507ca421c3f595ed0b0636120fec1230726398474e81fd026a05cc0618b5f092e3ad41ff8b8083fb39840fe8eb308ae17f4758439382460e7c1c984a10bfa187a250c453169a29fc42f84a120f2006433e44a1894217f63438352894308ac31183a9969a29fc42f83a88727048c1c984570ada114c01c92ff0ce612841a99076894315b401c92ff0ce62d343d987e50f5a0d4c0b984571dde3dcc87691ef02ea421446d8a6f23ca0ab44c9439382e6114c5a68a7f10be0e4c00c88dd0cf90e4e5a687b30fca15b422990511eea41e409a90ed02ea236c53782ad04a230ac5eb84e72689048e091839f094217f4727805b072617fe31b8eb2872717f472784531d5634ac061830100a6097c00c8eb1172239c404180dd28d2058c466934f0d0a2c543cf85a71c5622dc1c945fd8bfa2d3401c87ad01661ee430845fd88a62d343d687b90a9608ac2fe454b969a1eb43dc8f23126e4b4492b908702ea1b747dc44a1824612840968eb308ae205c75844a18246128422b80390166205c84644a18ada097c5a687b314fe1f9442f822b102e49b401283a905321a1457f93a92a750ea68459239211d0c0e7ba85fb1e45048e229856d0246398475581fd1d660c0c72780c300b60a24a2980a91d621ee45b7430388ae3ac48f782158d0e00c475a41fd826a114c755812d1c9e) (q (ReplayFast.packedGroup 6 0x824127857d24b63d32104cbe70c8a3d020d7c453026a06bc7e18d8f1dca016c8ba8db11f7d06be09a81af00b645d445893610da2120403f84b104123f446cb89f713d617043428772841317c478c8f99049e15f47ea41af80a235247758ee104ca12a41bf910a827314441d341238272048a096cf19025904e62b685168247301c2f8897717ce093c2be849c820f05349a240638a0e17dc9c7824b0f2a4e6440e40298246041c1cf80290272018a0a6c48b00da136426a85c68273034c05f8139013a06bc283814d20ee15ec46d85f706ce05d4411891d236643720d7cfab02ae3eda04ec2690906453404e804d02d9055e33b81ae827315b406980bf249a04e40a68157229a005c14585f704110a2e1dc8f6d1bc241d424795b724961a1c2a295c8841315b446d817528f22f7c33c87e121da3dda0abd0771ee6236c2fb813502ea147c0d6414d8ada17b433b937f28f2217c0ba898d11b64d5c83d41398ada3ec47a188db026a05d40d687e510c60a9a08fc5070bee2c4c3dd87d5103e00440a64063873e041c091802902ae018c08f805b0272495c92987bb0022176209cc22d1f55047e7718f0d0a0e0c54792406380c615b4145805b0412495c2838179186e494c3dd863103620bd40d686790022263409c9055257a149424c85f50d720e1c08f42a7abde3eea145cf211dc63bc47868507277221ec29287151c39055e01480630ada09940ab88a902ce3c847db805b24ae141c0bc87bb0c6206c417a898d07f255c20abc02904ca018c2b6815700b60a2c7b98f430906495c28392530d0e0c5a145c05b253a08267dd86790581055e132856d1e423b8c76a84830a0e378409a8f1f0d0e3c94af7867910be055c22d8bf082af114c78d93bf0b66141c2b693cd10be2194433898d11661fa4292864f03661d9479240638ada4dfc42f806306ba21743dc867714aa2c4c78640638ada018c9bf885d0f72093c589839880c709942b6937f10ba1ee442f898d0bda018c0b38b131dc63bc42838cfd06024de429240638cee17b42b6937f10ca22cca7d88670fd221843d3885d0f72217c3e4815707062e449c1806305160fbc7a141578ada4dfc42f898d1dc64d5c792402982ae00a406983b9017e08241538269221e453411880172abe0d4c2fb837b209216147b6437b836e15b497188db04fe05d41bd90ed088a3dc41258501121a45021bdd2e304fe15b43f187e10ffe2164abc8bef08950d4e05f914d002e557c8878be71fea140418a8ffa854f41dc03692e311b617dcaaf827f02ea421428082a71ee601340b087eb012e23f40da8bf2854f04d411bc37b0691082605f826502ca493404b809d26ee006c00b846108ca23147b98159220a50a409a840716be082416d4029875219e415383530052016c11b43a985820d4e01481571e423c345f58ed5088604d42b688670fd206cc1ff8f24854f00a40ab82a70ce619e41d481611ff60d4c84643a982ae00a4153867907523fea153c2a702c24f3442e87b916263c842fe8ef0854f4f3442e87b916260a9a014c157089e11ac33986791e4a114c2fb81b716260a243dd87ff048e0d8c83d816504ca4234014815d08da145428992c318861642160c2c1162511ae0b28265279a219c3f4885d0f72217c2b68b131e42120c5f580291daa43b40ba81590d0e13fc4de8bf0889f05940ab82a716261ee442e95ef1ff605941d4d21721190a9e79092171de1055e33b82a7017e034c0ab83a9089e217c9e6444f86ba1ffc24f94ab20910ea60ab80d3017e19dc2b693cd10be219c1ae87e907524adc0b08a55088b41247b188db087f05d487643a994aa3f8a0abc0bf0cee09946b98165013a4adc04b8461002e441413f83a9279a055c42f43a99fea157c28088fd1ba50a9e153867707160ea21f7c05b007604d48ae807d07de06ca1c1c05b07050ea60d78f0c854f0a9c1d483e580b60f7e12791f08753093c1ccc34f1e490a9e153838b80b60a241c1c67701520b063dc8d80854f059413286771de235ac2b693cd08ca217c433835d0f921fa411582a71daa54642c391f31e490a9e876817502b2033422286b283fb119492841e78a02378a0abc7ff292104b62448c4305d5048e0f3839f020e048c229812d02ae422c83c856d0d0e07f4343848304d23c8c02d82a71f72141c92b831724a50a9e8be801701822fac8288f75049604d4178908f047f1c841ff81b3089e0e6a0abc45300320b04790823f20ed04b61cf81070246114c30482a71c1238147058f23025a41e42b6805b02ae421c77d8a3703023a8c3df84c115461f94907806521da41447ba826502ca013406e809f25fa118423286c10d95055e2299079090e14448be84d50046423c91c885d0f722c7c0ba815685d71a142e084891082051401182970ebe2744334847726bd0a9e1cf81070246079c1c5845317220bac1cc82a707063ec21ccc56d00b6114c342839920ea37bc6f985011df6060475187bb0f7e19ec3ff87e511160194876853b20923db439d826502ca013404f846108ce555ca4843998d0a15b430483a90ae619ec269826502ca0e621d4d167098228dc84443998912210400b8c43013e0e6404b42eb83ce3c6422982ea871717c4127846a86070d9c64f41e7873e041c091830303ce0b047fc8f23211609842b6805b09060e2c7dc8507186e) (ReplayFast.packedGroup 6 0x2041cf91ef268a13041bd81e521610dee5a68a7f10be1eb442c856d0072140439891c1271214dc0c1876111d24b820eec1330052048c2b6845303ba3af424d80bf239a099484f851720b5077609980290246114c2b6839f03ba427c229837a83bb114c1e7808103ba426c2478b4d0f6620140f2c68701120efa0eecb4d0f66201459891a28267048c46e8029024604cc0ee839908a60e7c1c182990d0a0ac40f28e731d7e4d5c402886324710e0e229829909221a1415881e51d72063ca7980bd002e0e0c25484b7096219b485f866a87330e7c22982990d0a0ac40f28ebf05831c7433d86a6826700a4091856d03ba0a641cf81330ada00e41ed8453073e0b045a687b3100a1f943d690e3053212441cf8685056242747e285dd257a1274253838315fe520c0ba82270e6a43b40d681b1019a3dfc09783f900aa30e416943838562008c00b922b06a712a421b866d0e9a2b52160c2c1031e4272160c2990d0a0ac45a687b10f4e00e40428491017a0e9c011805901ce04d4823807d07f2086c169909d29e636245e54133969a00e43d987e5100a1eb442c83db08a6124428086ff2346001c39884a70ce61c8c38c860b0562206c20e841b026605d405e8023002e10cc21b846508ce19b439d853709821b7c44b82c110e2362c45542c182be1c3435d41338a02114c87681ad036205c429d84af02660f5c346886883bb23740ee428b8abe08fe3d688590775077600c839f0ada114c11f81dd05163aea0eec453003208fc84c803905823f0428381dd0af60a7c85041dd8032114c11f9099073e1d1c2298019047e42641608fc1200255ec0db8b4d0f6620149868b4d0f6a1fc401c845300324bfc850877b208e04d403d8f7b129e0772160cb4d0f661f943d887a70f6a20c42298299092200640c78511017a008c85082c1072a15ea160c18f09220a6405e802317960164a79803908a600641a5939307563dec09a807d043655d211fc01908a6386c1cf81e508a6006475d8039169a1eb43d992ff10b21f9440284252141078e2af8bee82e3157c8de4123824600a2016c6871506005c8be8ecb005a3b4a091c123073e030c0b881e3047e016c2298353007217ec49b922502ea05e4160909f24be3df2160c38322fa085400b82c0870742c492f8f8a86a7016c2298d411d7a3b3c23f925f1cd604d494e91751cf23b2c153c0891b0908fe00c856d00b6114c11f80390bf624dc5a687ad244a4bfc3dc817502f219cc585827f056204147bd8fc10732426211fc01908a6041475d41e3873e078c72b8f3b169a1ec43e58d6524be3b7408a81351df22b24afc84a708923c5a0f1c45303c608fa0b8c123018605c41a98453054e3af41bdc03907b6428a153cb910ada016c15380390bf624dc91283db02ea3f5410a8f8b24b612e4a1a846524f2161c5a8900f0896096c6044215890e0852153c2a71cd62e4473c805b286a1694769867b06f63a8c2e593bf1d950a9e02d803b026a45d4765917d002e3b4c2b6871d0cf648e442f82a7131a0d74124853c86a705c402d812308a6030c1cf835303c615b45c88383007224dc5a687ad244a0f6c97f87b902ea19cc585827f05623f141d3cf7f213a0e6602a9435091a1444a0c84a90c32490a1c1cb9108a6398c7398685286a169475f837b8c121c7433d84a486a7114c01d81050ada17ec09a868506a648e475f435380b6217443088670f721e9c3f480a900fa06cc13f8b2c862f086c1fc833e854f016c42e886110ce1ee43d387e9015201f40d9827f0e7d05c6091839f02e2141c1538e5700720c5a153c39f024605c4283845303c639442b68039054d0c0e1818aae862f15b49b7871d1e7d0a9e9b7871d1e5d078e1cf81058912310c34285c1020a27440a24171854e05c472b8eeb1dba15b45a680550f6620140f18ef904b60c5c1a98f16862f395c0db923f0a9d078e6b2859d24f2133478b417188a60c5c728856d1dca3b5c5a680550f6620140f18ef304b605c41a9c7272bb252bc6b1417184b62d343da879508a6355c6ac8f0f036e524487583d906c605c42388f2883c7114c5a687b3100a078a18bc12d1c8e2d3453f885f24723bb2153c2a71cae246c53f885f24723cfa153c0e708a6030c1538ee502d615b409a8b8516be139c8b342a788a604b4728891b14fe217c91c8f2e83c749e425392ab1e5d048e09181e3062e15b415392570f764d844c684ca854f0a9c79d925f1db9078e0918b9103c615b418b8edd0c8a145c78b43178ada00ec09a8315a6c2129c166d2bd251a48ba0f1c2cd0902114c0f1925b1dad0b361cf81e31bc2114c7948d5b1b61078e1cf81e284134d84458848100fe4efc3078d8c83c7122402886850b82310c0a284a913a1048e240839f0246078c10482cd062a496c7a543158902006492d8f48859b016c2298051026a45d4160828b1f850b061608a831fa50b0600c8f191f9d082677580191dd1078e1048c0708a60b0411f805b03c6427c5f58f7c83c7120400c8e1b1ef6078c25384bd096a4a9c1d1909885830144240812d1506128a153c4810032131a104c2090ada114c09a823f00b619bc14591cf213d0a2e00c8e1b1b62426211fcf2d00323caa104cc0700a212042b68135025a2a0c1ea857b2022092c178823f216d06be16695d882470e7c091856d0a2e17c42408977035e))) (q (ReplayFast.packedGroup 6 0xe7c040944109164d142688079007213642608caf23de01b47338a6f0be60a546388b4d01661eb43d98859100a16f437a86eb122e3fa456a85a506ea542c00d8151072640320a8c5010e6214dc8d187150e76129c1398712822f4d1426884c123de122ca2080810ada01e47348ec9026a0d240ba8a6f04fe224c2058ed080f311fc1338151022e10c433984a7235212548fa863b10be13fc290407588ae12e402a843724be4d1426c84c1195e47bca208dd1029a15b403a8039169a02cc3d6885900f20eec85940798b9e0a4414a82b718e2173492094ce80eb15b402a84370b0e3b2473b817b0a720d24444812f0faa01e403d807524de49e4007801103be3a1a08bc47f02a25612053c457091601b4a2091ef195e4d1426084d9014e045c0ba81830af6076c2e28155029a02c40ab8b4d0f5a0a2c8718f89260e3f3a0abce771cd23784764415582e602040c68a9f0dea07942d285a90622160413d815702aa036c217803483cb347437541db90be217453f8859169a05c47644183995e122ca20808108fe16f456480890d0e46941d88b6082a311fc2d58182822f05cc9a284d9195e122c036944111b6399c53785f3052a0adc1568c710fbe15ec37a89170dd61694188815706c2479c273856d022d029e9a284d109b247bca20805524b612e492f846502a237440cd83ed07ea029a0a8ccaf00aa12e421b85cf24be15ec036944111b629bc1488295055a490493c858102a205bc0ed8feb03bb2f5c03d8c1083b73a1c0318e76832f15b432540db86f21c3c06d41578e720e3a053c433086e119c52c8ad4808f011c053815709f6065c33b856d279a217c4c6835d11624d842c384a723e64af477641978ada4d842538481239e131c774803b026a0b320abc047014e055c33b88b10b0e15b49e6904d10be26341ae85d712ee093c2a6415789020f54091d361094e22c42c38481239e131c2bd81db1ded029e0238051090201fc016839f00b6048c33b83d526c2129c05384fb0aa6055c24384d51886377494184770e061c2438781ed0ab615740ba91e326fd055e02d8b9107be3e5a053d361094e22c42cb85870902048c02d805100fe377c0ab848709aa029c621816d2506377404f850f0e1209245cb855082af19dc2b693cd1d46217c225898d2bb1029e304863f090e135410a85111b0a05d43038709014e15443dc855d16dd048e02d8051090201fc091826509f619148e783d511624d8425392a702ae121c8be84d518863774037928308ee1c0c384870f0ab621bc0cb915907ce0f1a0abcfcf253a3e22091c05b00a2120403f863f239e0f5445893610af616942538ddf062215b49538123090e45f49df84d50b9a055c6218ddd0b9e05b494184770e1208542a88175032213b405392330f7e0d843f293a682af0144240807f224e027c16182bf058e558c94183b11bba1c3c31e4123845a4032023c02d073e011c0ab803921e60e7c016804702ae07745a68a7f10be57bc3d9880501863cf492f8ac90d0e09040b984a709262e1429483b3024507761cf802d008e4f740abc0c303ba39340f281571ca90796726925f022a05cc7228e49026a578a0eec38b00b6030c31f82212b6a016c92f8ac9022a0774541817303ca12dc00b831122fa124c5be8b8505e213ac0f58e8484430884120d25f0d0e0d6a0f5c05b146e19bc95384c128e5079619e8e5a83bb045469381eb1cf9011e01681dd008e0e2c33b93cd10be26340f2856b1c91079693c84a725563962023c43b008d077601681dd03ca04cc72a41e580b618fc09981e5044330dc9e68ea31cee217476487b9247608520f2c1332b69077601c813327ba1dd2023c6770bda00e412a8abb124a0d3c3da87ad14fe1c8c38c891111661e5442f94fb280a12549c4851b0026107420d824127f620d4429828311ce22749f485b70c9d00b61cf802d008e115c24d82490ada064e8b2904c808f034c02341238e2a2d82023c0470ada048c0c98bb3017e47346ef88b126c240042bd8f7b0b0e129c0edc13505e20cc411041939d763a7c92f8ac9022a398c0b984b71d0204d4178831117b213b46264123826614b475d4047808e021422b40478ada048c5a687b3100a00e497f867308a602140c98ac90b42045425385f906de46e429484ff0e2a2d8402391a90766256470b4193807202cc1de412380724bfc33980b308a6064c850402d805a048c33b93cd10be0d744c684530ada0e2c72881ef1e1e13ec77292bb2579048e016800104aa114c1a78f2e805b00b422981db0d0e473c09141db88a63cac75d805b12ee377c8008f7b0e5213d47e04123822a064c7288e81056a3a7a016c085018600e42b692ff0ce62d343d988050f5a1ee43da87950fe2114c016925f159204540c98123094e17ec2948ef303b63c3a016cb4d0f5a1ee40164183a40a1eba099c687032500b6229802c8247114c5898ed6805b2c4c79540078052048c09981dd005a001c1bd838305823b4a003c02d169a00e41ed91ef216a4d1426087b3100a1eb442c83db0ada122ca20839f0a02001c145873102e24dd40f185370c2e0a4414a82b7055a182c0c192e10d96206c4758337080628b2016c1e500590e0e8f7837b1d9500b61bd802d1d9d0dee657806d010212040288bb3017e4d8404c858109b6236a0f2cb4d0f6620142b6848b2882) (q (ReplayFast.packedGroup 6 0x388a273c0071af113860038e3089b7001c73a44d3800e3b1a266c0071c75132e0038e36898f001c71444af800e357a252c007200d128e00390928943001c852449f800e42b224ec0071f0512660039038892b001c8114493800e40ea23ec0071b8111ae0038dc288b7001c7604455800e42a2229c0071bed113e0038dfa8897001c83f4445800e41ca221c00720f910c60039082885f001c78e4425800e3dba20ec0071bf9106e0038d7a881b001c7c0440b800e3e12201c0071cc90fce0038f8687df001c6be43e7800e35da1f0c0071eb50f6e003908087af001c85343cf800e42ba1e4c007206d0f060038fb2877f001c7a343bd800e3b9a1ddc0071f910ee60038fca8767001c7ca43b1800e36421d4c0071f8d0e9e0038fcc8733001c7de4393800e3e821c7c00721290e2e00390908707001c7bc4373800e3ff21b6c0071d6d0d6e003902c869f001c7094349800e425a19ec0071fe50cde00390048663001c7ed430f800e402a183c0071ea50c0e0038e8285bb001c80442c1800e3ab215fc0071d250ad60038d36855b001c76c42a9800e3cd2153c0071e610a8e0038ef48517001c6ae4283800e3c9a139c0071ca509c60038f3284df001c79b4245800e3c0a120c18121ad08ee178804501d603c4214800f047505c644f8170846709642558574845b05e40d6422180f62d7a0f7c16b16bd07b61158685091a0994618926d02ce4c7c2328467037e538c09e9241027613b4aae826d118d07ae011805924762f2a0f2d17d00e2005c0118487188611c40b1837125fa1b2a0f1c18f11b5077e3428b4883b74f84425414786ce05e42da87bb2462002c00481470489066e1298c328127024c6194197a07a45220c9c27f07f20b5a0c1c8dd01dd05c612c953e82af120c03f848f0c72063c6b98ba1251602ea07ac04d00fe05849e7809708ca03d20aac26f03e9054637286930d3a1b842d885e0824f151446d819b063e0832053c5f1014d047e131822b0e8245f2003c455000d01d6028848109121d8c4588c4300e9045e8a280ea818b05e491b92568113258409a82a8800f001c0448117018a0fcc08f845300320e7c6de81271b623e7c818902f1f5217c42064127803240c46de839f07c236c4817411f88a6006408f8e9082472b5421840c58112001c1f980070112045c06284531b7636dc81981231f3e473c81885ed0cee10342b682dd279a22c420e841b10be219442e858706ba22cc67e861b209a47cc1b68723046620d418386528247114c6de805109020e7c2b691cf20620f8433b937f205e217c288818f131a0d740f7884502ca056c1ba9282818b114c74880c52065045e0448007022e0fcc091801908a636f41cf8db108a640c48178fa92712217c4bb835d11623f642c3861c8247045c044800708a63c04819805b239e40c44bb83df1fb1045e003808908a63a4408b84530032047e81880390d5d045e2298f0120664f7474840a78a0e094c1814089811223740534089814e022400391ef205240945b595ef0cf20dca053c089000e3bfc02d811700323c6481380a72049045e04480071dfe40a408b80c90ada048c0938175163e1efc3dc87e510ba45f4876937f002e11f47ab90ef17d6211408f8f9c824f40a410a8f9d16723f82091ceff00b640942a18ea2822f02240038e8f018b00e436c4089800e022446e848b288202041cf8caf268a47bc2b68123018a120402888b126c24a0c2e685cb09be0ec45b5830f022d048e9a284d1195e16f424594410102473c56480b3019612dc8fa94210299045e5788682818b032ca6f40b388fe18048d4859a8113001c059848901120144240807f073e03248b393611886137c27084a9250615b457483b10e1615545b540b3800e0224064910b049202cc784856d018a064c78340c581120324885860904e2443c09140b3800e0224064910b049202cc0629361094e045c3a18b911f4d045e7d292f708f9031605980890902032488584fb07aa09d2059d1cf0113022400c80b3007203143578f06818b016c01c8489073e2d34a7387ad0ce6310c3dc80a904fe1522059c0191c963a5c02d8661014f3ea47514089811202cc0538039010e1ecc4028117018a3b7c2b68b312579029e7258e6f00b62e4494e8e9724be3972044c0a7011200e408bc62b29cd02260538039073e11fc08b8d4f169a539c3d98673100a02246c286f11e09045e0538937018b2a0c00b917d08fe0f5481f91df1fb9029e7258e990ada03140538e97161e4dfa053cd23073e11fc05382a71d2902ce2af80b30072045c31592fe822f02cc280855f169a1ecc4028b310a4502ce7258e6f030a4ce43dd87b90faa217498393891cba497c31540a78546392c74c8b13051217dc3dd8913217101e653f87d52942021a03ad0c90b5e046a023d589078100b60bc810880531c9c34c40078052001c016804706f600a40038047005a0e7c053807508ae47bc03c816b0266055c2b68b4d0f5a216401c8133268a049c0a684c123de4bfc33980b302ea05c40cb8f8881674d1426884d9195e122c036944101020e7c53785f3052a0adc1568c710dea1bac48b8ad50b0200d421783b1079202c638785ee80f315b41cf8117268a13448f7848b2882020403c80b302ea05440588b4d0f660a2c3f290ed1f1105465a681970f5a3e2442c81e28167) (ReplayFast.packedGroup 6 0xcf4246844b02c24b04288818b24a207b40dc813904b21c9c23384310e7215bc1ff8c671866321416282ab1e2619b20f6c0dd02c2350c20e847a812708e400a82c1018a350c20e844b03da024c1fdc56f0861031600a804d0896110c1fd833d00b63bec3dd898d0ffe18e41e0856326ea031492992bd037204bc06684a727a918e6221804d02c24dd40db824f03724bec132836303fa027a1fdc443002a02842f885011df6079c3dd887b0faa454c9ba8011037255f461883c108ca067211cc01904720fec31c46519e320d6a327c3050225188e2c98622805700ac19846179ace4a949ab437f890a0dfc1d143fb84720fec32786171e32114431883988c03044c9ef8601282a3222321c36704a6308a318cf1902f2016c1a49357231a21ea30bc617002918969208aec8c2f3c6407786851e32144492892c1031603740b08119091a11441a7847b03721c9c1a487390ade0ffc6428c671e262f1447a45c18ade0d222a5cbe9076511ee342804d04ca4bf404f955d0c2d0fee318823886ff12eca1187391c8108e600c823906fe11ec0dc83fb0942152c1d48533014d152e08c812d043114fe232921e87f706e477d87bb131a1f541fd853f296e0eea29fc1b91df61eec4c683fb0ffe1f540c095510a950fee08c812d26ea03ba1bfc01507f60dfc23dc0150142032423d80f50ae90dfe0b3804d249a099408c84c7013e119c1bf821887f70054050818107f611ee06480f5033207aa1fdc167009a493413286850232027c230846726460dfc2e080ee8527105c883423980b6116c28f922d0f76105ca5a845a83e306e40b38573127507ae2b985331725005600c81f1089607c4212865103e2005424a803b026a016c48d87b10f4e01f410d87ad0f72028404280c30d0a3c64222843121d215bc13f9259208d005600a81f10929005632981f10ca2016c78c8445253a0f0428881351a86107401d848d0be2005432181eb0f461f8403e821b086215bc29f81b302ea0a4a0f5c4190d0a123402d87b9109e18948368b1f0c0a180c26084cf02ea1aac22088c70de616cca8140158be2016c78c8445253a0f0420c8135089e350c20e84530076157429f843102ea05fc0be871d07f601f410d8293036621f43f187e10fca20ac3dc80a904fe07ac0dc82532a4a553411c80ed002907ae288868504ca059423a82d303d600bc0708405080e2722149c6851a8610741fc83ff037209940b282d3179609fc1498297003600bc0708577066a4f4419e43fb8f4a1e8c3d4898d103e11ec3dc87e50a52140c05481b3095a0a041ff84010f2606e44558165037a0fec5e5465383e20b02328c65103e21092328c1f10c9b167c22141f183e21934327cf1901dd19360f88637893a167c25041f18c6e07c478c864b88a20e0a321c18b107918de31b81f11e32114409a891b0f6a1ecc48887e5100a0d243208429255519062f8825515a218843bc86c68c6f18dc31c81f08c771c741a446399e32521231bc1f10c6212ac02d8f1908a204d431b83730c72093c2b846399e321c74aa446379e3212ac342826104560d2438e856f255621f443d83f90f72457c16946319e32177e228836c83e307c420685c1882e09062808ab31df507c6120851b04320f240a2c4890b824c840f88c430d0a051418d89d10ae604fc302860313d61bcc08685de848304d4120462b846606e2313c25520b1189603387b9109e290c874817504fe1bba15ec0670f72213c83690e909820af2311c1b90e72103c4b2461fa18a212440284ab18fe4aac1d3461b881606e411982dc85e752ec179837c8c331a5ca93461788ce09b230ac69722d90f461e8837c8c23136c305c5f1064d180608993df27e900ce1e08033088917fe1b381b88bf705941358c268bf314f41eb82dd037216641dc45f5881a1ca41d445f384c228aa152c89d054917be40293568bc3029c1e045d782ea05e45a884da8a7f48dc521409383721c9c05382530782144409c816101ba14fc90f80928273123409c45c9819a11d60ac815f069611d2116c17900f21f8c11645b9915204e22bac1790ae9045e422802b0e4e0bc408b86208623477c1984223a4020c4436a935280e7088c03945b782ea16d691b8b1e8b5f05d41b185648b5757641299593110516762c691f28b372204215458f82ca06e22c2d0e10155160e1448c44864f41543dd9230842f085c07541d98bda19d438e92ab110621fc48887cb2a7a186c0ec80ea84db0ac413642eb9e320baa0cec163064d015e02b819c876b010c6eb43918a0e0e4208dc6a10235085678c8214806f14ac01b431d863a0ed2289c51326d90bee15882fa821b31a408641458d0a051208dc69b023507fe24781fe834b12ac0d24581927247ca224c449037114c612b93370f6a1ec43f887cb08922cd429880432b89023612e808c8afb17dc14481b70af7360c0554147828e0f021c3cbed17ca0e1c5f1457583020ea22b6c49d0e520eea2b5c3070e520eca2afd0fb06890d1e88a8330800f001c1a34555800e50ca297c0070a5d154e003865e8a9f001c73d420f800e083a2a6c0072b15152e00395688a93001c5194543800e38d22a0c0071c5914f600390aa8a77001c6c94539800e38ba0dcc007037114b60038d308a47001c7624521800e34d228fc0071d85146e0038e248a2f001c71344f5800e))))) (q (q (q (ReplayFast.packedGroup 6 0x21412e808b0f6a1ecc41887e50226133409c8015028607aa09cc029010a019406281b9003204e45a692d10f6a05d4418856506c6127c1ff872104a20e5a09cc029010a028400a8065018603140dc801904ba1c9c045868b0f6a05d4418856506c61ce41cb8b8d034e05cc4a78c0e822754942d79458818b00a40328511010a005400c848d0142030c062853900b600e45a681130f5a1ec43d9849d093e1ee43d387e5026a15bc0d6807d208e05d410d83f90272128c8be84d5277e008c2ad865b2b4904e6874827f067d031600a814302720314190832d0e4a0d3a062c139002a050c08981a1123603143d984a7100a4aac0f5c2eb069106861758382818b005409c891b0f6a1e540d08f19018a49e413f949106e5068648d87b30fca05d478c85c121d904e6288848d027225740ba92d08273005400c81130272154c4b0868b2a6a1ecc0ba827f100a0fcc95584a7018904e603385110082246c91287ad0f6205d43dc87a70f9643a413f8139094e04d403e80f304361a142e4413992361eb43dc90e904fe019c020922502ea031400a4123886e006c12a815f02b20eac1d78b9f17462e943069508818b4e340a1848d0d0a031400d8352818b14440af815906960eac16b4029802a019424680190052048c03f84810c1e03140dc925b0902014403f816d0132242c51f82c304460bcc31e841326c1031600a80190286019405081510ada04e41f783bf0412031209cc0150e5214ec6d840c580b603141c14123805200540a18123020a0db2091c067083201be00c86110a3d00a600a8065014200a427d8015090204e4288848d02460fbc4ae895902ea15740374123802a046e0a18db08053006400a806501420ad4061802900aa12e4089851f03721c9c06e84d30e720ffc5c68bbb0ace4d0445e411381ba12e402a85110106050c238816316a20fb49ef89430226062caae9241073a0e9410382d08053028406180190a3e00a415a8083002a050c032811b070a183c30191a5271a048a08dc40300ca005423384d30142006428f856f00de05d42f881350076016c061848d1e321a141b684190236129c21692ab10f621fc15e87a709d6209c03e411b80ca3c641b68685002a050c15a846709a6006428f8511091a4e3493c83030aee09fc33582e30cda170c2dd87530e9a0cd435580e128ee1bcc5e5834b21960d52037c1350b69019603280850142030c037811b0a36006425084c700ca00540f584b900aa028406e8b4d0f6a20c41558175034206e4393825d286a165c2d285872a16303c1b181a7072d068606e808502c6508c46f8113066e0e9412d81a085574b44032424188322d120f5c11b03d61032014c173005206e20f5c0a100ca04d402d8041010e1ec43d3807d04361eb43dc808501862c2c13f83c90d0a0b641fc8533208d046e49b8065802a01946ef811a835f4dd443d87b91df505462408645019235c208dc0650032028422d851f0302140408d819901863bec4818ab28237132415a80190a3e005425c805501ba3bec51b87bb098226342899375037236a40b18113060a1aac2cb843680cb046400a9361094e01942fa8efb0f7626342b1859f257a0efa032c01502a24d8425b84810032028427d81b900ca1034250851b0e4e01d408d8223066e104c12c82f119662eb48608c4e82a3006400a81510ada17d42cf824108320e0a0a8c019002a028427d81b900ca103400c84a10e4e04d41c5801500a212040a884a703d60cdc12c82f1035e03ac3e787c710621ee41cd81a7148507ae4bb801482a310cc00a40658b3e052c24e841b07ce019208cc4030b3e116a049d069052500ce12a8b450df900560198f190126005422182971df61e843dd4015812600cc00a801900b6419c78c84a0802b00cc78c80150142024c04280c300df06642ba81ea802b00640498085002a00cc242848918860e340a8851109aa36149df917d0cc6005c037855b0322046406f80dd07460cd492082fe82a3024c019815103720aac022808d0f5a1ee477d83c885571224621811905d505460508015006605440968093006621041e480590c4d0a5e00c844a806700cc14b868509290a5e0198685290900ce00c8032847304ec09e92412aba433a0a8c16319a5043e2078593173900ce0199485092900ce11c8093002a043c225833d088a096c969806700661ed43d687b301ba20c43dc87e5245a290c22181750a222d4421881210371043e04980a1010a08e4077810f03720974061827b0d61043e0498015010a08e414b839f021e08bc24282ab0a22058c5a883850d82062c30190bd21a61a4caa3410f812600540428239052e037c1cf8151090a0aac288816307461b0408786f328fe4902155c04508a22dc41cc410f81be058c08783a2852f024c11c80ef0432016c228837304b6416211cc39f0126021400a829701be08e4225841d04aa0dfc0194239852e08ac04980150142558c11c81b901de097499687b50f5a1ecc3ca883121c61f94228830d0732037428881212a910a5e0498015052e112c221844503020954345429784560284ab18239037203bc10c825d00b6416211cc22b073e0214180825f2a3249b42c381bf01860b5414b9241269a07b62538dae8127006404982390929031620c860a812708e41608093002a03140f683c1089618c430b843083db) (q (ReplayFast.packedGroup 6 0xb0401485230f76105c00082770bb2136a13bc0010a22508c23885d706060d8c2be41938002100c269856f03721c8413b87bb0f7e26343f2852509fe141c26d800109a606e4038851f24be0b04014945902ea50645df81930bbd09de00080291626148a010c00109a601c428f925f0582129c01081b918da21ec3dc90e30509008625d84a700420004269856f00e2147c06f80290a4609dc26d853524ad09de00082b5099214446d484710bae1aac1b1857d0606070460e40218002134c038851f24be0b042c3803f0042129c07c8277108606e43dc9257163e136c28885d680430004269828706da13542b780710a3e037c15a84c90042164428793bf0bae1734a3885b480430004038851f09a60a1c1b680a1018606e439084d303720ffc26a84870b0e037c15a84c90b4616448be850f0046005c01093bf0c020f2c2e6816f177613e49a38214850f0004038851f24be130a13bc59b18d9054e283817904ed01c6000815300e20db416084b90052148c93c88cf060501c600082c10972020c06f82b50992028426a917d24b6030c03893bf086e173456a85cb09f2134c92085bf0ea20c4a0a9c001050e141c26d82b5099211441b684d5042a45f40ba819100e248cc58f92410dea1eec27c84d3131a054a143c41700520004291820b0fba1f0c142c8e509b62c7c0ba82150bbd0a0612c9500845b0924121402b837200ac39382f10c42228c3e587ed1ec108168e7853c8327121c10240c5a8261bd43754001a7ba0a0400a802900020116228838e800308b4014805b0502005497c81930a7a45f401187b30fca1ed44188001037209740228284800300a40c9853d045a0004205855703ca03141dc419380520a0400a92f90f661f943d687b9010a028406185570002102c116828f0d0e0a1c13381e5079e0ee42b781790362064c9944287805208b4140801525f21ed43ca87ad21c60a1c16e917d00461ecc3f288310372095c32c8285850a0ee2147c02909250a1e014811f09250a06000802905020ee4205925f0a7a031606283ce850300a4116800108164b440ba851116a206e406e8b4d0f661f943da883104a20a02142c511050304841e74045808a489a13bc28907fa0f720f6c1ed022109d612a84988477058c5a886c10c5e067c1978704845b00e411691dd010d08b6014803900b6325c1eb42238a06141442940e78ade11a2016c67515990006000802d12361eb43dc849500b6521477d92310792088c1c9404182ea0852016c041000200b400a4041845a028404280c30052039c09a891b0f5a1ec43dc87cb008206e411d82748083246c3d687b9045a028404280c30052039c0208275962614f4a2982dc80830e0409a805b0082246c3d887a700fa1eb43e58417043a2b0c13b824d04e909de21486bf01d509d600787b1108e1ed43f89180845b114402d80291236251c3d687b9246235141c783d70772088e9318214800300a4111849304460c4408a800084474a4c00080291626082609a847f022a0b742988207826606e2000c029000214f4016d1dd123500060008029005a0ee42cf83d70a22246c3d887a7026a010402d807d0f6620143f287cb0f6a1e542a182550be2081c25384ad0412161c2ac82dd22e608740db81d70b120f3c14290eb03aa1c5c1b18286841300a448d81350f661f943da89110c820f3a103c02912361ecc40292ab079d07be2378467250610cc38495f283d712c49c641c593560f3a00ac01507b5068642393ea8287161c55081f2827306e499b92110891048e29e80d30945044e29e83bb094a141c1b389e7271d043e28f84570a45023604690ff0bb9035e29180d306d903561eb80d30715031e128824b060502d606581ee814b123c6b7408380aa013416040758f921ffc95680f280df1d34033c1430d0a2b5403388570dd5019e0a18685217a2b542f14065836e2d143c686c525f5015e2f892c880530194033802900ae02d41c9406780ce019603280290ca1019e01480190932015c20c80650a22021401480a1018e006400a8b4d25a21eb43d98175100a2dac2b792ab094e2dac38e808504aa358c2c39279024609dc087405780ca005402b80a51e320d3c3ac8db080af015c00a806700a20352033c067083201bc02bc0a10052032400c8065002a020c08980a5090213ec147860f037209d402b807505ce0ba418c83230812071203ac481070a180c041860f00ea0d3c06b411381060284014801900ca005421d80a500a2120427d828f064a0e1430782490c0609d406b86230a71035e8d2938d265d035600a8ddf00ce035c06a84e7253a0ec206bc53b253a0fba06ac01500fe413c03240a580520afa045c5112ad500a60458029002a019400c81130a820eec0bc80b500f2042425187bb0fc612748be93bf00aa12e402c85b3086e02945a685870f6a1eb43d9849f050215e487188050ade55f49d0930d045a06c406b80d50e360d0c1b541138052022c042801502860284061811325a205e408283988227005403380b5169a1ed43d687b312221ee440290e904fe0e9c2b7871d14c6117408983bf04aa517a089cb4d0f621e9c01c813500fa0c5c82340c58a0e15bc38e8a6326de21ec00190e32af9022e01480650032144406281b90272022c2518b4d22fa1ed43d9802310621f941ca849e8117019406281b90052) (ReplayFast.packedGroup 6 0xa400a83b90002148c0c0856300b6167c2da92a708c6102a071c0290002148c00a83b9018214f41eb921702c201062cf840a802b00a40bc8507002a102c35e87d70f9605040008523008247641ed40aba6ae0f3a00ac0290a0e00541eb80c100b6495c3dd92530022454a00ac029002a0004291805b170e204c00880ab186217fa055c0290002148c2418f110be214f200ac0290156005402583d70282000429180a10332158c0f88029070217e2055c029002a012c1eb80010a4622a40dc814b079d005601482dd081600541eb818501560f6ca6d8561079d02ae01480010a460814014840b01a20b7400a83d70f32438c43d81c4802b00a420585070282000429180c102f21af43eb884723aa010400a404b8042012c6ef8014809700a416e804b01821634010804d0be2093c05583b902f206940dc816701e220040d080e281e3059c01483b902f20b74127858d0996155c050949104fe124c1328c2d180221bc228838f277e54542e585cf2ac9038e40088030fda1f6469087348157030401482dd049e06dc025858d00421444039925114760d8c177940f25f501ce060802905ba093c0db85110042129c03984b924a20f6c1b181db187d01ce25380c100520b7412785f10c120084205801b02ca00bc1ed85710b1a451c24987150ce609948b78612805f00a46038492803700a420582dd0372186c39382cf22ca0052002c00500271eec5894005851203042f6802106ba1ffca4880ed000a524428880a1009a4b04928816103160ba41b18247048606d412482530fd6025c0dc81e5002649b403980c8802703ec19e40058042030414487ff292217b42888005060e013c009824904a606e41f081650456006c2c381f723d606d4a4b815c80370d748f983f280270304002835d2a7a0fca002c02101820d7414487ff292203b43e485ed0a22006c0dc872714aa094c3108675255e090ca028587000a003c00981b5037606f41b4836522a6140c187804f005e0bbc0fd826102a612ac24a402f81ee03c425584ad026204dc2278aaa80370084060835d05121ffca4880ed0f9217b4288801b049200bc19e84ab02a500be0b2804f01c6091c1b1815d02b600bc066817501561ef43d3805b015b00ec05640e3809e0014005800f036a02a43de87a7015b04d494b81d4803700840b280c106ba0a243ff949101da17b428892af2a7a090c0058013036a0d8c8a9815d02b6006c0718175015a1efc3f2830f04d6306c2fd851921d903b62f684811162161c07686210e4e06e46038d6b066103b612482530b1e242a060c0210052026c29e82890bee030425180ed077614442288f6508961eec6ef9361093a129c0a9c03b026a05f2076c02902a614f2060c09b005214f4144805b01521efc3f287c11166135424385f71bce4efc2d986570e76030428882150aa205d424f855d28b243b40dc81e50939030602d83bb24a60044094409b81da030414784950512016c05487bb0ffe02840648021221e120c04d948481f711441b9409ba2fa005c04d8249068d0306076802901f60f6c228838f00520084134917d002e047c06082dc834b06dc1258367272e4e82060c05b082e00a401081a503920ee411882150182102c0ba81b9026a12ac58f82f1042d07260bc8327047a0bd20d2c05b01521eec3e487d50ffe06941dc91d92742102c1b388a9037106962418d85018217acabc81b883271a1c31a87150a5205fe2b79548825305e482a83c481f70a24010826901da016c05487bb0faa03ec11888a902520f042a793a0825317dc144805b01521eec010826904621ffc45481b9068a105c19383b308a2047c1cc40fb8512016c05487bb0ffe17dc076802101f6109420b8327077e11441c1917d023e005c18380c1068a06e207dc28900b602a43dd87ff004217dc2418135007604a4288817d095603ec0608d6b02ca006c19e815d036e525a0bec7ff0f9203ac0798075019a003c12383630712163c0ae41298512016c05487bd0f4e00ec09a807d253a1eec3e485f7078212ac22880eb00ea0e640e9811f076503ee0dc83450bfa0cf2076d1cf004101c61c9929d07c1010620587290771008600080410582008401485230a5a1484295805b007604d494e84db02520db420c8071094e2b2493c851f060603b40d2807d043a087c07d817502fe05f40c9882101e221e43e787c726c624443dc884f0f1a110405481c9039a488a07dca430b6a1eec28c80fa834b1e943d187c90f72075458f8175032503b620c803b00b603b40d2807d0f4a03ec3c7851d0a3207440e7892c834b17b40eb81d303961e343cb889f21ee082a038c001004204d403880010052148c010812906da016c94e84db026a00ec0c980f324ee1f1a0c9c511019a003c0af8363051217dc6c18f6482530004010805b253a136c09a821500e305d42da856f09a501060108001095601c43dd8451008101c600080710606008402484ab131a1f243ea883f034a10ac26d8587056a1324228813506da03ac10a917d05de06440c5812880e3000401084ab009201c43dd883f0856161c61f851f131a1ffc0148523222a000412482bf0d0e18d438a929f09a501c601084ab000201c4020c36d25ee2c7c02084da80e300040148f650a45008600084030052148c010819300e209dc92b84da80e30004038851f24be))) (q (ReplayFast.packedGroup 6 0x53cc1a084430ac606ca000c3db052e25843d987e50f621f2c3da8795028a0a64227845300160164004805f00ba2bfc0ba81350356075419c8001255d056e2188153089600e404387b3100a02b44d58442815b054c2258495010a051422b83db04aa00e404387b10f961e9c3da88310f2a0a64218815b078218a4a798017004a01641b192fb2a4a003c0dc825f284602b20adc153089610c401c80870bde1eca056c0ad0849054e24a8019028a0f6c0698445028a01b4343843122fa00c2000c0012735052e000880a828f00042574145800210ba09bc001077904c600082ac82530004154411980020a9a07ec001054503ee000828a81ef000414140f5800209ca079c00104e103c6000826e81db235c22240e380621152061d1ef07ad03062b184a0815f000412240a98e7a15a40c340a18be206dc057409d83fa4f3a04dc0010b0e1634458842e8087102c81e840c8007021c0018043076649c419b40978032034c22883db0412148a049c3b901a60e62048c49d07060064069840a80ff115c1c7407588ae0f5a039c0bf256e05842e34071915202fc04e402d807600b202dd1a310f6438c80c8392805f0e7c05f868900b600bc20691a310f6114481e8383028a102a017c02f020e0862017c7d3005e11441dc88dd0731016e22184250fa60f02025c001055a12ac21740478b1a443461f4041882e575a016c13501e500a62c092aa80431fb442385da80370034456401591da1e1a006cb2713aa2c82002c50725464d5a000c01500020014010851f001a006a010c001000a008200dc001000a006c28f80218042116c00a81191df6497c3e180710581006e00a85ed00020014010845b0302136c28080a10186046477d809300ea03743dd82c10372207c0b189031286496c21c93f2802717b4016400580520054002800d0181001600d8029000a030402d8013002a25dc1ef856a803700a400280c1008204d400d8015078212ac023822b076607641d3404787820e9c09a84ab08a2187c0ec83990b0e0ecc2f9917c808300a42958005002600541df800d00e500a60028013002a00a420683bf0ac608941f9402f8752065c1e04029800a15d401493070b3e0ea2014c01505121612002c013005e06e40028047002a0a2402080290096016c05487bb06ba1ffc1a28337022a03b431b404ba39e06bc31b4047802600bc0dc8005081a052c1f9402f8026001401780150bee0104049840c808300542fb8289082e12ac02d80a90f7627040a9402f8036301c014c64d0849004e00d807f0142013402580290372059c132809f08ca004c01780dd02ba4afc36083630082067c0268167000a00ba020c175002a0f0c0da82890bee15ea017c015005e00341f283b2805f0eec060805b0942494c8ba92a7019a2732009c0290372006c322804b002a00bc00983bb0896016c20b85f7064d004e00d8645002a00341e080150036059c132830129c64d3c2538587002620fc07c402f803600a40dc804d02ce099404f846501420674002c005002900a6017804d0036005402085ed0e4e016c014828904a60f7c054854b0f7609848c9835d0ffe307c31092af05662b92014c02f0082013406e805b002a17b403a8727003600a41c0825307be0cdc1308a3f0a7e30ca014c381073e01fc00a802901422f2c28881910316436490f83790d36011c2c1404180960304250856303023bec2da87bb025e26341db8040805f012c0b0802f00830eec0bc836700b60bd2017c0150bee0a240b082530e4e016c05487bb06ba1ffc31092af0b0e06d40178ddf028d00be00a872702c2006c03f899f0a9609841158a2b01f90036017800d008200ba025c01b115209a40dc823100b60054144855f00b6182400a82890bee02a43dd87d52a260ecc06089fb0752024c1e0401b802a17dc050852f0036013402580dd02c202441e4851102ba03240098363012e1ffc116409180360284025852b019203d2025c0150bee0284297804b072500be28385ed064e082c00487dd2af9006e1f0802f003501ce060840c803702840648073038e006c1f081b9093208cc80f849480eb4dd40f3887a80e7006c0dc8499002a17b41f08331014200ec09a852f04a6004c03a84ab12ee1252038c5f70525012e094800d00830044929401b802a0f8400d804b02ca0102025c33104d6084405080c88037006c1f040418726141c068957d0fba010424c820b001a01c2020c39307c20054050809b079214bc4b6401b803600be04d859f0791006e24c805b07be00560148493005200bc29e801b07ae00541dc80010a4609a41188040805f00a400d83d7002a0ee400085230be20a3c0178c0701260f6a017c5f10052006c1eb850103724dd46f1887a803700a404882dd002a0ee400085230182012c039840b049e006c0b2802f07b612ac613826509250246014849301c600a400a83b901e20f5c000852301ee102c07d81650372094c1308609009e04d409b83db08a212ac098838f012245f45b18b9f004a08ac33281f2826f00a400089770a4504c60148135002a0ee4228838f277e121c26a82151b0a15fc2db86070aba1c2441d40fb84c2013c48583db026a11441c7917d004a08ac0f981f705de161c4c440f78052000429182610a22013c03f84cb0aae4b0406e81610d82062c48583db08a20e3c466862481e3) (q (ReplayFast.packedGroup 6 0x10c0058197000200bc04180430016022406190bb12a2034c07181e325c6128419b827f29524752071c95107160dcc2518d730c55030e0008451018608640ab80bf06b5030e8f783c9011f1a1c07140898002010c1768451079247bc1ad400b811210348f7800b0705022628085630bee105c22f888b07c2034c05f93c10705010e000804307c212ac044808f20e20f22047c0010106010c1f08089032e116a044c043000247bca4240438002020c04486090c7e023c2018091169a1eb48f78042811f020c0698001011212ac09a808f06da2d3490984790f66161c1778805032634b4133813906e5023ea20934523de13440cb813509560e7c22d921308f21a1c2c382ef2b0a34b409c8336811342ec0698457093a128c0cb91ef0941020e0008083011204c2041c02f0002020c022808f017b114407b408f803242ec09a84510946023c1b68b1b02ea063c86b838a811f114409a84ab169a1e7490984790f660dcc2c382ef100a08ac9a791a3249e509c1c54083800200bc02d812900da122c2558049026a030c28085632346165443f88850b0e1e9c3e587b7005a03ac5a6800905de148c86b807d02ea086c0eb80b705ba05544a8405b91ba03ec09680ae805f00040178035010604c4025812900b61f4c78c81188107020c044c40b11ba192a041c03509560344948805b23b2122c03687c721c64c1c0ba80bd0186006414c90ba80b705fc1c84035877200d42288398806b237409b402f800200d409b83bf095611441cc91ef0aaa0ea401785632622136a017c3a9077e04dc017805a806b000401f8083006a04d43e982cd0ade552407891ef08a900d60008451082e00d409840838002114420b84ab009600d61c185f723de10349a285630982529a005c0d307c1000624a8083067a002c1608089006a0f6c00084a7028a027493580d3005e47bc22240358112020c19e800b0582013c1ed8001094e051404081b9092a4adc17680bf01a6120c0a48445089603fc03692e3006a45f413f81b50886158c2d5400b892a02240a283db010a002a044c08f01060cf46a18145011209ac13c8494811302241e082970002129c1608255007203b2044c08f052e020c19e8001094e051424a809d058202244a5409d82ca4ada047c083067a350c0a2808f0bca06e414b8253052e0064311408f852e06e41298001094e023c160408381061252044c7b3100a4aac21840838106051401e8141078202743ca87b501121094935939d058102260a083c1013a1e543da80830112056a0a0c03d0002129c0a08425026a48bc3e387cd21c61ecc0a9815ba73e0b020a9c145017e53c40a44141828a00f40418001094e49ac160824d01db0fec19d409d828a020c00084a7013a109493593930582110c126836e813b020c0008089028a0b0412684a706de110c247818f0a2247bc1998445012e112a044c145017e054c0be84428107000425381450372125404182f1026a022407582c10f8e1f2c05f90e310fe05240ba93070782054c8d18442810706e424a8145084a03b41608083017e45340a4844b049606dc0ba809d25f6200c3ec880521ba4dd41e08153088502761b1809d0a9d03b60dc8001094e095c047c9610f66201463684308113095c0444001892a06040dc8001058203b40b18001058206040dc815b084a023c221814104d20984225833d05e21c9c21083ff0861050600082c101da05240ba814502b610940c081b9026a023c221841d1a8605041e0818d0312158c0c286a9030e0cf48878229089617c49ba893f110a19cc3f4828d05b5061e0dc81c705e2061c5f08fdf06120d341c34187875a15cc6584185837210940a292b717ae0cf49d6952e8283000416080ed029205d40ad8181037205041b3816d180506060ad8425011e110c00082c1092a03b40bec14504ca05e41e08165256e4ddc5bc833d049e112a0bcc563203205ec4ff415b892a0004041808f08860b0420e8d43028a03b49358149229a06e422585f12902158c22285e1091601b40b080dd03124f7c56c408f811e056c1ed408f811e10746a18145092a03b452b415b828a47bc0ad849482c7094c125844b221e0cf20a4c1451636236c0a4415b81a611120a9c145031e078c58d8149888a034c1ed408f82a6052421280010582051424a826501da09840dc95b7067a4eb409f82f116fa0c6c04791190a9e2e9a0a9c249028a123c00082c11bda0f0424a826904ca03b4130844b0372153c19e82cb036e141c39385e110524bec4c88803034e277a0a4c425026a051424780010582020424a826501da2d7c04a808f05e6153c5b3408f8a22063c247808102ca0254047897506f903b60a280bf00020b02067c5f114aa141c4034001892a02140a280010017115c005405f802211640a4405d810e23f48fc400b82a6112a000c14507b6124414b800b12c200043da87ad0f6610943ca880500ba017c0dc80ad26ea110a056c145015a063c28883330679017e14b85f1028a0a64a119393067a110c0db92fb06c61a14aef8477167e03b202ec3db001625843d9880507820a5c9ab84308017095414b4001826a0f6c00081450532002c0db815b0679002e1ed8297007225843d887a700fa1ecc3f287b50f2a051495792fb07b20d8c005879108322374222400b84020f6c2278453028a034406783c10296) (ReplayFast.packedGroup 6 0x1c9a285330ae614f4270854307ae0f3c38e8cc719be33ec1c7840107a610f4262814b1a0208042ea8ca881fb001c27784e90a260d7c05b839f092203d409f86f313d603dc336874f047103ee0038491004e1c04302866c80ff001c03f80ae80eb001c03a84a0808b001c0578457008903de00386ab13d616ec55f40f5800e0c7c195818909ed03ce00380af0942030411f8b4c81bb140406e40f1800e043c46d80d5015e03b6280845701bb2d341c782410f590326003818928ed02f60038a9f09ed02ee00380bf118609842309455020102de003802d01a613c426540ad805a034c2654083800e020c05f839f05b242f40c680ad017502be09180068107001c05f8083015b11849e78008814f047494040a584422dda046c6751785020e0038069031202da040c0a5000d0196003818f0a22057c247895d1176089c23a837880bb0204003405b8c121ce46e4827d081e164c65e404f82ca1ce2025c039010500fea4e8810800f001c07840218072140402e4007800e0064079871d009e0194025804d02a2059c0a28417007e016c07e858d0be2093c0db8bdb0c4201dc44f88a300421e3202dc065009e012c0a88145000e03eca5180c908a21a1411582f701ed012e032804f000e04c402580fd014e04dc27d814500b602f2025c04b000e006412780f28097012c04680fc809704c409a8065009e15bc13580a7026e13ec0b2804b17ae30ac2768c26814f04d401d856f07220b340d18144811b04c409a803b00ca013c2b78007003203cc38e808d09f60c5409b408d800e00640798145009615c2032c56f000e0064079871d01f603d45a6803926de02bc3da87ad0f66116428085070f2a1f944028119026e4aac24684a704aa03b40568d63020a161c07b806124f250d407e8131087e0192027c56f000e00640dc873907fe02bc04680a70262013c07a40a783720ffc00380190e7203cc38e808d026204d405380dd2a9a0bc407e826117da125c65e40dd800e006407980fb028e20c444192ab1356012c6d88118814f006412980f2811b06e42b78007003203cc38e80a701ea2d3401c936f04ba02343da87b309fe04dc41887e501ba0482053c1b907fe15bc003801901e61c7402680a7026e03740b08c8518ce15cc288856724a24d0420a810a814f001c00c80a701e500be391858b0c41001e094800701ea00bc5a680f50f6a2444afb80f0805f00bc0798007025a047c0a2412d8a0203d492f8ac90262129c81580f0823f03cc08f8687015d047e21380f3005e14ac01880f0805f03cc017800701ea00e404387b10f9611440a2811524be2b2407e8131094e02bc09a8133089100be08c80f7000e04a401780fd023e02ba017c0f522fa005c541805901f604b401781e5026e005c5418145138a03d2017c1450072021c3d887a70262012c9098135005e11e2096c0f50072021c3da87950372095cae080f50372095c01c80870f661f943da8831025a0d9c09b412d837245f40118511024203c2003c007025103b62f8825515761ed43d98911100a03b2080c22905b503fe06d818d07d602ea076c52908521882071c60913f616b411a8a5b04c60244a1c84a7026a1df2067c2fd0202107a04fc275057d026e1ad839307c21064a91407d8c76128a038c3e30742036a031c1952885013e09a90468087158c06a402f83ae01f2012c367019d002e0058025005e010403883930a0e00642498b6b0e4215bc208402f8082473c01740418082473c0128483091e16e400440418016010c8e780010032124c1e4901b0081010e8e7848304d208c4004400ba39e06e4454800a804b001c00c8128800f02bc00380f3004a07a407e4025800e03cc0128beb026e22a403181b8804b001c0798269090603ec0a387df0011001e04d80fd015e08ac012809b01fa02bc00381b90e4e010c0b08be9026d010e0dc8261147e11940cd81b90c12541c3a292510c8604da003c09b01fa02bc130802501f6051c18081670456546498f926d0b4e04f409d81bf0382547419a84b3080a1aac003870707990096057809b01fa25dc098809b01fa04d4130804f028a065c08c822b008600940a18a2a8137027c098809b028a475442589110b3a03c204fc09b028a02bc07d804d01da06e41328167013e1184232845101ee038c04d814501da06e4057826502ce013422880f7049e16340e38137185a03fc09693bf22fa16f4011864f038504b609b8119033205ec60040ff828a105c0e385ed0c12129c25d8c3f0b62210c2de943b277e0462076c5ed01360514393828111461fb412c8047094e227c2c6803d036e4ee40f09161026d026e9b084a7013600a40784011a6ea21ec43f80110f96571a075c5f10009004600894c681c7079411d40c382da4ada044c4ed09c6417a001c87b110a438c3db80028107467c8d14049a8421a8a016d441069d002e2418009800200bc041800b0262012c0248135001203d45a6907108a211e490987b1023203dc17785870f4e45f402c807d0436075c92780fc801304c40cb8119001203f4057802d037209940b2809f002e010e228917d01ed00b609a82f101d61f2c43f8c6d01e100260cb81190012161c057826108a203dc0d4917c801304d486289891092213417787cd0f5600b400480af009e04d4024826108a201f407b821b144645f2005c0830002)))) (q (q (ReplayFast.packedGroup 6 0x1c006848f23de004c057801b017e35cc5d0885501fe1ce40dc8dc9012a094c5d2401b800e47bc0578511031e123c0878457008a2d341e780010f6a1ecc38e856f0f2a201429484a724f20ccc16e4013800e00348f7800b01ae001c006800b169a1ed4418801301a6025c1e7840b2726006a009c007001a47bc5a687b3100a1ed4418800b0d0e0d242b7801b0266004c000401b800e063c0dc856507fe094439094b08027001c304826727260364048400d8ae6004c00d800d0d0e00cc01b83cf09a6012c5a684a70f5a2b2481e8000801b001c00d804d00260034299839f00ea043c280802703721014203802f0082013c02b85c5195d015e003810f01da01d2027c007017a0cd454f846d01c2111c064404d815a001a020c0070a66043c03a8501004e06e4203839f05220adc15c80f1016e2a7a017c007073e02bc079848b00da108a013c03913e20a7c24f401b800e004c00685330ae60e7c248801905321a1415880f50ed6006c334866d0b86119c017831b080e0d3401387390372036c99e8baa805f001c1cf8a9f066a10141f1944f11e9009e18d8407069a1ce40dc80db0a4e1534129851e8037001c02e839f05321a14158849101ea0064581837707d2080c00d90bd0146101c1a68485037200541618527018e16a40fa4015800e0a6434282b114ae0b7c13d4013800e0174006839f008202fc009849105321a14158893304f202e407a862d0ed6008c00b8265270a53940dc801506ee028c04a815c802b001c24885330ae619b4233809900e22eaa009c007017e01040068573073e52fc00980b7002a122c0368caf268a13641bd88db063a18b456c85bd018a0d5c1ac810d107213f403982e0802b001c02085330ae603540578501002a009c1e7838f08322d1443d89aa804f001c06986750691005600380d51a0e009c39e80d30691004e00380bf00820fe4299867305720b1407e92e30936009c00080d3082e0d2403e91e50e7a23b43c4400d800e14cc2b98013002a19cc3428687005e013406a8007004e034c1a4807d0e7a0034aeb404d800e017405f839f091601b4a208caf268a1364268837b15b2174c2e884fd06c21b5425f804d019d00be00380150d0a1a1c03a810f0ce6004c2b9802f009632bc2539056805f001c03a807f01a6009a00ac007002614cc2b9839f016e005427a851708aa013c22d8039169a1ed43d687b31222213c402803300320a6417584a107161c7453192ab00c2114422e84a7000249e419b825516d213f4310802f124a130407d8589044611041528cc68067001c22a839f01aa01d4657934509b200c42e285a10066029a027c00708aa010405f84a1009e02341eb404f800e02fc1cf849105322c6c07a8118802b001c05b80130ae60e7c00a88dd195e4d1426c85bd0b8a00cc3ad90bd066a029c37a810d09fa1a54253804f0426012c269404f800e0e7c020837b01765412019c007073e0c6c14a8776802b001c05b839f002a0d24280841901a60f3c2488299006603d408e4015816e004c2998573073e00dc00a82130cba275430c92d50e0203dc19586cd1b3d00560038573006e02dc1cf86f3002a0ddc0278755061603dc0c686a516e9013e00386fb06ee1bd405b85330ae61a8428a80c922a2137400d80af009e1c7405f8bc6809f001c05784570201006e0038709073e124455f874f0b8602f200ac0070ae614cc0098015006e01ecab686db0baa02fc1598669023e041200acbfd17f21dbc5ff4013800e15cc00a829927de004c00d804f079e084c01b84e90a7a26ac9a285f110f6235c1c7404f800e15cc00a829927de004c00d8295073e0a4405b924101a6013c1a48383020a084c0cb84ef26c20002027c0070ae6005414c93ef0026006c14a839f052202dc920934509b2138c27480a704260fcc0cb80010b424d8422b849e8037001c22a80d5042613a49a24013800e005414c93ef05220a5413f85330ae61a1c15780570026115406a8075195e17443a5804f01cd004e00380d30d0e14cc2b98083069202bc03e85010e7a17b400d80128107001c3438673073e122c0368caf268a399c323820d0b6613040ba8351287214048de865511121cf43ff849f29220c3a02bc007002a0aec343867305324fbc2b983cf07ae009c65785d1029d00560038533010619cc342868701fa00541e7853d0a021c7401392e3017e0b940874027800e14f41c780dd000e10641e7871d0a0217c402b9481049e06e404e82dc802b001c04186850d0e03f400a80d3005a042c074802681fb001c06a93bb00e903a639e8007098214cc2808537111229fc4c680e925c602fc5a6810e81d326ac0574027800e1a1c34285330ae64d1427980d5015e129c39e871d181a00343e24015800e020c34286870ce614cc2b986e10dd2174427486f3021632bc06a80af0e3a009c0808b210e7a531c00a402786be1ce401384730a2a0dd4064813e8107001c2b980b7021603a427784e901fa4d1404180d5020a00dc08fc0d3015e037606e810e81d3001c29985730cba084c07492d513aa1c0457f832b063600643978017027e1ce436686cf0fdd042e003839f08aa140408583cf09220bac07a8349083200cc08ec4d3017e2c6c08cc18d03bd00ce00c8033093d042e003812f01a60d245378175046d04161a4803700fd020e9b080828203) (q (ReplayFast.packedGroup 6 0x5400e801f00360eea00fc00700ba00349a2814d09a247bc245804d073e11fc05991f50b420f4431982c7283d006e0038005002a47bc04284570072006c250401d800e0014042845700720034009801d0942006c1dd401d8026023c00093950009006e2fb803e802b001c002863f0082021422b80af009a00e45a687b50f621e543e585f7007e0354247801301c60164099938f0371004e00391ef000211440008009008200144e2838e80131a1400380b7073e0a640098009053a2afc2e181fe8013001c1cf80b70026006c14c8019001207fc113829b0b86005430a85e2802b001c14c80b7073e004c00481ff0b86089c30186050d561bcc2f34009800e180c302847708ce0e7c05b80130036005414c848f001a0cac1948753290606540118017118e156c48384cf09be1394355801d0bd20b241fb94bb00120bec088401d800200142c386d303da002200dc0070036520c14e80170951006e0038299091e07fc11384f7065e01ac44d826d003a12a2009c0b7073e0c7c18d86f5045e004c00d85e70dd616ec00f4013816e0e7c009801b800e08bc14c801b05a609240028001265a1ecc40291ef00320034077954908a24d5c1cc4013800e1bd418d831f091e1bac2d28025002612a4afe89ea804b001c37a831b063e0a64006874d00ce037c915802301ca151c57f401f800e4694216801e8037101c0028085002a0b0c2a6800d06364d04117816f03b9005600380b7073e0a6400c848f000a021400695b700c60c7497981ff0046295c0ef822f05c609249a0834d04f6005492780010b0e2c1c25380a5134605a2009c007053219b2002c0070036004c3398027000a02fc0188025006e49ac01a81b8806f001c05f800d0d120004003858d082e00f400685f1036e093c30e8451113e228c3fe87ed22e6418413f807725c61e341cc80d10705009600380bf0ce600341d9802503724934344830700020e442b7830e806b00d49718685008900d600385f10ce609fc157949109361ff40b880008063001c25281b7001a0eec05f8507006249ac0dc803704960d9c2489299093e20a4150959c8063001c0068689008d009e003801b0026009c342810e804f001c0188027017e49348e48001001a011c021839901a600d2021c007017e230c230846700ca009c92691c90002015c03480430722013a034c007082e2c6c299817529b603ac1f94065800e1b94371804d053219c202bc007017e230c23080632b6e49348e48001063a09841cf8229066a519c17c8587149e24cc63f804f8816034c1c14047800e000400683bb093a0e4407791ef018100c60188685004e02ba018c673000e06e41cf80250bca009c020402584a60092009c01b000a001c05f8013001a00c4245831d073e01b40934027800e02fc00681068027001c0238031016e02fc1cf8027239207e400080af008214040218065072221ec55781b9249a004a013c007008e00c405b80bf073e003402780af077612942488b1b126602e40db802700d20cd4a2a83f1049209942f581b906ce4e5ca5b404f800e011c01880bf001a015c0378001221609940dc85f901a6013a037c007008202fc006841708a217c40279463037249341c14065882e51d202cc00705ba034c1b94057800e011c01880b7017e0e7c006849105322c6c49980b9004e01a419a8b7b28aa0fd416c82650cd2173c0dc88b100021144027c3990b320dca023c007006202dc05f839f001a011c06a8299163624cc05c802700d20cd45bd83f505b219a42e788b104320002023c007017e003400388db091601b42e3812b268900c600380b7017e0e7c24795b700c60c7419a80310372099420384d68063001c01880bf091e0c7405b839f00c656dc19a800d0702011c8e48261018608a417e800128a21acc52789a30b0e129c8be80f9015e010442487270899011e018800d006e152c0178045800e010412c85f1036e0d9c97d88010ffa1f2c44f8103008e034c022840a808f0e0c022cddf0e4e0a040004041800e00340494037800e02fc00680af11b605d40894031800e02fc247831d016e0e7c03195b7066a003414c8b1b12664ef40fc81750046005c02c8031037209e40ef82492682539401b80410776128c25284191a76024408884a70e4215bc165946e8083001c05f848f063a02dc1cf80632b6e0cd414c81f9006206e40068b1b02ea24cc13c8249006e1c7c00b81df29ca4d041fc8667004617c40208367076600f439c850d008a0e6c17883bf0222129c0238001097a12d407b40458be21c7c414882d106220bc3fe87ed1106229495580a10502129c2c39353000101061cb882921c61ff497d9551036e0eca01bc49f0a920c3c1d381b7112100c600380bf05c5001600684db0036147c2f8803106da106400284d28063001c00d88dd021d009e18f92728037002c26980190016006c00684db0a4600c422d80270ad21cf433994b9111a22cc9ac85b3006732bc0034031800e006400591ef003500be8f78006804f0064291845b006202a423f925b0805006e06b800680270fcc4d5840c801b0174003800d091e063c28891ef0026006414c868516362bfca79802302b2006c0008485016201c4aa480650ea6022c1b8855b0e721394092401b800e063c14c8aff002e0e7c288848f12ba03d434281eb03de19b414e806e8027) (ReplayFast.packedGroup 5 0x9c1cf801100420144240897711624d8494180130b0e16942cb84a709c600ac03380150832018452f801b000e012400e80cd0a02455a010c0350bda003c01e8b4d00421eb400e802f00060054645801a802300d401b85ed00120044240800f007a05ac5a680030f5a007442c85010ac6235c0208014802300d401b85ed0012007c09a803b07aa004c00684a709c6019c00a84190fa2006c003801d0022012c0dc8165001d003601a803726c2003c1da80048013008c00a80090002011400580090002011400c804c80130164004800d004600b402a803300ae17146ef9435007a173c2e58053172a490403d8b6c80b3016402d800080b3497c02c8037006a19d4002405b808a0064005804d807a017401940238046003c005804500d5008e5a6804d24be008a026c06d00261ecc40287ad010a106401b825b00de006c026864900390136026805a80df00dc9ab800480db4974011406b9bbe0002001c0030101016e001805a800f0224003402d805a001a034c0030135019e9a2800680cb000c04f402b800600aa031c0030169017e001811680bb000c985800680b3237400340579a2e001a029c545000d013eadb8006809b4e4c0034047aabe001a022c007000642ea021cba1000d01069e08006807f2154003403d8006032a01cc491000d00de0018498806b000c2494031800611f2013c00308d5009602e837c803f000c1f0401d80060f2200dc00307250056001835a8027000c198400f80060afa006c48b000d00260368006800b2dac001c0070006003400a83b900320eec002803915761eb42f880090752237446b83988007005400d801900060f5c009811505ba081c00c8005266e1ec43e5810324be102a001c003004e06e2001c17b0a56006c00c8005002a00e4042800d04ce007416e8b4d00f2000c2b18ea926d61ed43d6820f0fc61c5400787f121c606c4a1883f906c60f1c17781e10b0e45ea00ec50b02f6006c00c8015000a0074407840a803b205c00dc0070036007c00e81830001007600f801b0012128400e8025093a009c0dc830100a605ec00280390972021c06080790f5a1f8c871927c804f00143fc8b4c804b142c0bd880f0009007600d8009003e1284285817b000a0074407849c803b001c00f84a50036237400f84a3003a008e2288000803b007c00d80090942001412681b712c21ed43d687b30fe2438c3f28055097200240028039286a161c0f082ef0039007e0028039010e1eb4871801b003e05ec02f850b0a11007e00480050072021c3d9880526ae115200ec53324f9006e0028039002a14f404387b3100a02aa00ac007000a0214006863f08ae))) (q (ReplayFast.packedGroup 3 0x6dc3954007803a158c2808019006e002400f803b000e003c9b7871d0009001e004801f02f2006c013839f0902014401c92830952145401240038002002400f803b0006002c23f800f007a2d343d887cb159216842538435009649d400b801d008e006a001c001006e00d4004801f026a001c008800d0902003c01e816b169a23dc00187ad298e0072006c037006a002400f813500760f54009800d094e008400d85070fa648bc00e87c7005e35fc00a4021806a17b4010800f007a012c001801c8043002400f8135116205942c3805e8023000401a802111624d842c384a700520012003c035006e17b4004801f0076) (q (ReplayFast.packedGroup 2 0x11440258015005e0072000c0010006006401b8009000e00bc008803d009e003401f8043000a05cc1d583af0e3a01945d2400d801e2d343d988050fca1ec43e587ad007a00540308009003e04d401d803100c6006c0b58069027e0d5c08489db0f0a0032008c007004e046a006c507035a06cc0bb85250376) (ReplayFast.packedGroup 0 0x4801f000212ac022800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41740 : (runProg 6 (evenMask 217) (s41740,get4 s41740 0) p41740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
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
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h21 h24 h36 h38 h39 h46 h52 h68 h80 h85 h104 h108 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7536,(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z4264,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1625 16),(R Z5058 u14 14),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u101 Z2734 101),Z6552,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3746,(R Z7746 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1160 21),Z4444,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1938 101),(R Z5174 u14 14),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2886 116),Z6950,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z495,(R Z3982 u8 8),Z495,Z495⟩,⟨Z1350,Z4636,Z1350,Z1350⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5845,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z3132 121),(R Z7109 u24 24),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4115,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1500,(R (R Z4757 u8 8) u14 14),Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z6222,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3282,(R Z7267 u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7643 u24 24),(R u65 Z24 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4312,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5089 u14 14),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2778 u38 38),(R Z6598 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3811,(R Z7795 u128 128),Z300⟩,⟨(R Z1196 u85 85),Z4486,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2102 121),Z5294,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R Z6984 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4006 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),Z4667,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6054 u24 24),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u46 Z3174 46),Z7134,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z776,(R Z4144 u14 14),Z776,Z776⟩,⟨Z1529,(R Z4806 u8 8),Z1529,Z1529⟩,⟨(R u116 Z2579 116),(R Z6354 u24 24),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3341,(R (R Z7335 u24 24) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7681 u24 24) u128 128),(R u1 Z40 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4360,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1791 u39 39),(R Z5110 u14 14),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2808,Z6702,Z2808,Z2808⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3839,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1240,Z4524,Z1240,Z1240⟩,⟨Z2170,Z5492,Z2170,Z2170⟩,⟨(R u57 Z2956 57),(R Z7011 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,(R Z4040 u8 8),Z618,Z618⟩,⟨(R u27 Z1399 27),Z4700,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,Z6096,Z2414,Z2414⟩,⟨Z3225,Z7174,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z866 65),(R Z4178 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,(R Z4883 u8 8),Z1545,Z1545⟩,⟨(R u116 Z2626 116),(R (R Z6463 u24 24) u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R Z7709 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1133,Z4404,Z1133,Z1133⟩,⟨(R u101 Z1889 101),(R Z5136 u14 14),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2841,Z6907,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4592,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),Z5737,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7057,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z702,Z4074,Z702,Z702⟩,⟨Z1446,(R Z4734 u8 8),Z1446,Z1446⟩,⟨(R u46 Z2438 46),Z6158,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3266,(R (R Z7237 u24 24) u128 128),Z3266,Z3266⟩⟩,⟨⟨Z908,Z4224,Z908,Z908⟩,⟨(R u27 Z1571 27),Z4953,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2695 116),Z6514,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3469,(R (R Z7511 u24 24) u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7544 u104 104),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4280,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1653 u80 80),(R Z5066 u14 14),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2753,Z6563,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3752,(R Z7762 u128 128),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z4454,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1996 101),(R Z5181 u14 14),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6957,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z504,(R Z3988 u8 8),Z504,Z504⟩,⟨Z1354,Z4644,Z1354,Z1354⟩,⟨(R u37 Z2290 37),Z5850,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3142 121),(R Z7116 u24 24),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z761,(R Z4122 u14 14),Z761,Z761⟩,⟨Z1505,(R (R Z4764 u8 8) u14 14),Z1505,Z1505⟩,⟨Z2548,Z6254,Z2548,Z2548⟩,⟨Z3288,Z7284,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3598,(R Z7650 u24 24),(R u65 Z28 65)⟩,⟨Z1026,Z4324,Z1026,Z1026⟩,⟨(R u36 Z1726 36),(R Z5094 u14 14),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2792,(R Z6612 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3817,(R (R Z7811 u104 104) u128 128),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1228,Z4494,Z1228,Z1228⟩,⟨(R u46 Z2134 46),Z5401,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2944 121),(R Z6991 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4018 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),Z4672,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z6062,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨Z3180,Z7140,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z796 16),(R Z4156 u14 14),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1533,(R Z4827 u8 8),Z1533,Z1533⟩,⟨(R u116 Z2583 116),Z6366,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3355,(R (R Z7342 u24 24) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7688,(R u1 Z44 1)⟩,⟨Z1095,Z4368,Z1095,Z1095⟩,⟨(R Z1814 u100 100),(R Z5115 u14 14),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2815,Z6887,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),Z3858,(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨Z1244,Z4530,Z1244,Z1244⟩,⟨(R Z2193 u44 44),Z5571,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),Z7028,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z4048 u8 8),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u27 Z1403 27),Z4710,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,Z6108,Z2420,Z2420⟩,⟨Z3236,Z7185,Z3236,Z3236⟩⟩,⟨⟨Z884,(R Z4186 u14 14),Z884,Z884⟩,⟨Z1550,(R Z4888 u8 8),Z1550,Z1550⟩,⟨Z2646,(R Z6486 u24 24),Z2646,Z2646⟩,⟨Z3413,(R Z7374 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7725,(R u65 Z125 65)⟩,⟨Z1137,Z4412,Z1137,Z1137⟩,⟨(R u101 Z1893 101),(R Z5157 u14 14),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2854,Z6914,Z2854,Z2854⟩⟩,⟨⟨Z462,Z3884,Z462,Z462⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4602,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),Z5749,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3052,Z7065,Z3052,Z3052⟩⟩,⟨⟨(R Z718 u80 80),Z4088,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u21 Z1456 21),(R Z4740 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u16 Z2445 16),(R Z6167 u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3270,Z7245,Z3270,Z3270⟩⟩,⟨⟨Z920,Z4232,Z920,Z920⟩,⟨(R u91 Z1586 91),Z4959,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6526,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3475,Z7517,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z7564,(R u1 Z16 1)⟩,⟨(R u91 Z977 91),Z4292,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5073 u14 14),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2762,(R Z6571 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z288,Z3757,(R Z7771 u104 104),Z288⟩,⟨Z1180,Z4462,Z1180,Z1180⟩,⟨(R u101 Z2000 101),(R Z5187 u14 14),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),(R Z6973 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,(R Z3994 u8 8),Z509,Z509⟩,⟨Z1358,Z4652,Z1358,Z1358⟩,⟨(R u101 Z2317 101),Z5870,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R Z7120 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z766,(R Z4130 u14 14),Z766,Z766⟩,⟨Z1513,(R Z4772 u8 8),Z1513,Z1513⟩,⟨(R Z2563 u52 52),(R Z6262 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3321,Z7310,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R Z7657 u24 24),(R u65 Z32 65)⟩,⟨(R Z1036 u68 68),Z4336,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1759 u100 100),(R Z5099 u14 14),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2797,(R Z6621 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z334,Z3823,Z7846,Z334⟩,⟨Z1232,Z4504,Z1232,Z1232⟩,⟨(R u108 Z2145 108),Z5436,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2948 57),Z6998,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4024 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1391 91),Z4682,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2392,(R Z6069 u104 104),Z2392,Z2392⟩,⟨(R Z3206 u128 128),(R Z7147 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4164 u14 14),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1537,(R Z4842 u8 8),Z1537,Z1537⟩,⟨Z2592,(R Z6450 u24 24),Z2592,Z2592⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z7695,(R u65 Z68 65)⟩,⟨(R u21 Z1103 21),Z4380,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R Z5127 u14 14),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R Z2829 u39 39),Z6892,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1248,Z4538,Z1248,Z1248⟩,⟨(R u108 Z2198 108),Z5637,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2980 121),(R Z7035 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,Z4058,Z647,Z647⟩,⟨(R u91 Z1423 91),Z4718,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z6126,Z2429,Z2429⟩,⟨Z3253,Z7205,Z3253,Z3253⟩⟩,⟨⟨Z892,Z4198,Z892,Z892⟩,⟨(R u27 Z1554 27),(R Z4900 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2678 116),(R (R Z6491 u24 24) u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3420,Z7390,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R Z7732 u128 128),(R u65 Z130 65)⟩,⟨Z1141,Z4420,Z1141,Z1141⟩,⟨(R u101 Z1897 101),(R Z5161 u14 14),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z6922,Z2858,Z2858⟩⟩,⟨⟨(R Z480 u14 14),Z3891,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1324,Z4610,Z1324,Z1324⟩,⟨(R u108 Z2268 108),Z5798,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7085,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z722 u110 110),Z4098,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1476,(R Z4749 u8 8),Z1476,Z1476⟩,⟨(R u16 Z2455 16),Z6190,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3274,Z7252,Z3274,Z3274⟩⟩,⟨⟨Z929,Z4246,Z929,Z929⟩,⟨(R u91 Z1596 91),Z4975,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6534,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3495,Z7522,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R (R Z7635 u24 24) u104 104),(R u65 Z20 65)⟩,⟨Z985,Z4304,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5081 u14 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2771,Z6590,Z2771,Z2771⟩⟩,⟨⟨Z295,Z3776,Z7788,Z295⟩,⟨Z1184,Z4470,Z1184,Z1184⟩,⟨(R u57 Z2067 57),(R Z5191 u14 14),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),(R Z6980 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4000 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z4660,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2330 46),Z6034,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u46 Z3166 46),(R Z7127 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4136 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1525 u14 14),(R Z4800 u8 8),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u116 Z2571 116),Z6282,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3331,Z7318,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3615,(R (R Z7664 u24 24) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u21 Z1053 21),Z4348,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1763,(R Z5106 u14 14),Z1763,Z1763⟩,⟨Z2803,(R (R Z6626 u104 104) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z349,Z3830,Z349,Z349⟩,⟨Z1236,Z4512,Z1236,Z1236⟩,⟨(R u108 Z2158 108),Z5452,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2952 57),Z7004,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4034 u8 8),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u27 Z1395 27),Z4690,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2404 u39 39),Z6082,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7166 u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4172 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1541,(R Z4856 u8 8),Z1541,Z1541⟩,⟨(R Z2619 u52 52),(R Z6458 u24 24),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3382,Z7360,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7702,Z88⟩,⟨Z1113,Z4396,Z1113,Z1113⟩,⟨(R u37 Z1882 37),(R Z5132 u14 14),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2834,(R Z6900 u128 128),Z2834,Z2834⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨Z1252,Z4546,Z1252,Z1252⟩,⟨(R u108 Z2205 108),Z5732,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7045 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4066,Z666,Z666⟩,⟨(R u91 Z1427 91),Z4728,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z6135,Z2433,Z2433⟩,⟨(R Z3260 u128 128),(R Z7229 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z901,Z4212,Z901,Z901⟩,⟨(R u27 Z1564 27),(R Z4908 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2686 116),(R Z6501 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3446,(R Z7503 u24 24),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z3724,Z7739,(R u36 (R u4 Z156 4) 36)⟩,⟨(R Z1145 u85 85),Z4434,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1902 101),(R Z5168 u14 14),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2867,Z6930,Z2867,Z2867⟩⟩,⟨⟨(R Z485 u14 14),(R Z3976 u8 8),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1344,Z4620,Z1344,Z1344⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5819,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u57 Z3106 57),Z7093,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4108,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1495 u85 85),(R (R Z4753 u8 8) u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2511,(R Z6202 u104 104),Z2511,Z2511⟩,⟨Z3278,(R Z7257 u104 104),Z3278,Z3278⟩⟩,⟨⟨Z933,Z4256,Z933,Z933⟩,⟨Z1606,Z5005,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6538 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3512,Z7529,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z7537,(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z4266,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1628 u24 24),(R Z5059 u14 14),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 Z2738 101),Z6558,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3747,(R (R Z7747 u104 104) u128 128),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1161 21),Z4446,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1941 101),(R Z5175 u14 14),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2889,(R Z6951 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z497,(R Z3983 u8 8),Z497,Z497⟩,⟨Z1351,Z4638,Z1351,Z1351⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5847,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 Z3136 121),(R (R Z7110 u24 24) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4116,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1501,(R (R Z4759 u8 8) u14 14),Z1501,Z1501⟩,⟨(R u121 Z2532 121),Z6226,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,(R Z7269 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7644 u24 24) u104 104),(R u65 Z25 65)⟩,⟨Z1016,Z4314,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5090 u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2779 u38 38),(R Z6609 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z317,Z3813,(R Z7796 u128 128),Z317⟩,⟨(R Z1197 u85 85),Z4488,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2106 121),Z5297,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),Z6987,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4008 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),Z4668,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),(R Z6056 u24 24),(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨(R u46 Z3175 46),Z7135,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4146 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1530,(R Z4807 u8 8),Z1530,Z1530⟩,⟨(R u116 Z2580 116),Z6358,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3351,(R Z7338 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7685 u24 24),(R u1 Z41 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4362,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1811,(R Z5112 u14 14),Z1811,Z1811⟩,⟨Z2810,(R Z6706 u128 128),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z3840,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1241,Z4526,Z1241,Z1241⟩,⟨Z2181,Z5493,Z2181,Z2181⟩,⟨(R u121 Z2973 121),(R Z7013 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z634,(R Z4042 u8 8),Z634,Z634⟩,⟨(R u27 Z1400 27),Z4704,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,(R Z6098 u128 128),Z2415,Z2415⟩,⟨Z3232,Z7178,Z3232,Z3232⟩⟩,⟨⟨(R u65 Z872 65),(R Z4180 u14 14),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,(R Z4885 u8 8),Z1546,Z1546⟩,⟨(R u116 Z2627 116),(R (R Z6464 u24 24) u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3390,Z7368,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,(R Z7710 u104 104),(R u1 Z99 1)⟩,⟨Z1134,Z4406,Z1134,Z1134⟩,⟨(R u101 Z1890 101),(R Z5137 u14 14),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,Z6908,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4596,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z5741,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7058,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z703,Z4076,Z703,Z703⟩,⟨Z1447,(R Z4736 u8 8),Z1447,Z1447⟩,⟨(R u46 (R u16 Z2439 16) 46),Z6162,(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3267,Z7238,Z3267,Z3267⟩⟩,⟨⟨Z909,Z4227,Z909,Z909⟩,⟨(R u91 Z1580 91),Z4954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6516,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3470,Z7512,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R (R Z7545 u104 104) u128 128),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4286,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1654 u128 128),(R Z5069 u14 14),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2755,Z6564,Z2755,Z2755⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3754,Z7766,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1167,Z4456,Z1167,Z1167⟩,⟨(R u101 Z1997 101),(R Z5183 u14 14),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2917 57),(R Z6958 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z506,(R Z3990 u8 8),Z506,Z506⟩,⟨Z1355,Z4646,Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z5851,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R (R Z7117 u24 24) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z763,(R Z4124 u14 14),Z763,Z763⟩,⟨Z1507,(R (R Z4765 u8 8) u14 14),Z1507,Z1507⟩,⟨Z2559,Z6257,Z2559,Z2559⟩,⟨Z3290,Z7285,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3599,(R (R Z7651 u24 24) u128 128),(R u65 Z29 65)⟩,⟨(R u116 Z1028 116),Z4326,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1737 u38 38),(R Z5095 u14 14),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2794,(R Z6618 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3818,(R Z7815 u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1229,Z4498,Z1229,Z1229⟩,⟨(R u46 Z2135 46),Z5402,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2945 121),Z6992,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4020 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z4676,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z6064,Z2382,Z2382⟩,⟨Z3193,Z7142,Z3193,Z3193⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4158 u14 14),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1534,(R Z4831 u8 8),Z1534,Z1534⟩,⟨Z2584,(R Z6370 u104 104),Z2584,Z2584⟩,⟨Z3359,Z7343,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7689 u104 104),(R u1 Z45 1)⟩,⟨(R u21 Z1100 21),Z4370,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1815 u100 100),(R Z5116 u14 14),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2821,(R Z6889 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z3859,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨Z1245,Z4532,Z1245,Z1245⟩,⟨(R Z2194 u44 44),Z5601,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2977 121),Z7029,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z4050 u14 14),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u27 Z1404 27),Z4712,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,Z6114,Z2424,Z2424⟩,⟨Z3237,Z7186,Z3237,Z3237⟩⟩,⟨⟨Z885,(R Z4188 u14 14),Z885,Z885⟩,⟨Z1551,(R Z4890 u8 8),Z1551,Z1551⟩,⟨(R u116 Z2674 116),(R Z6488 u24 24),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3415,(R Z7375 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R Z7726 u128 128),(R u65 Z126 65)⟩,⟨Z1138,Z4414,Z1138,Z1138⟩,⟨(R u101 Z1894 101),(R Z5158 u14 14),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,Z6915,Z2855,Z2855⟩⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4604,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),Z5750,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7066,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4090,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u21 Z1461 21),(R Z4744 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 Z2449 46),Z6170,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3271,(R Z7247 u128 128),Z3271,Z3271⟩⟩,⟨⟨Z922,Z4238,Z922,Z922⟩,⟨(R u91 Z1590 91),Z4960,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,(R Z6530 u128 128),Z2700,Z2700⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7565 u128 128),(R u1 Z17 1)⟩,⟨(R u91 Z979 91),Z4296,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5074 u14 14),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2764,(R Z6572 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z289,Z3763,(R Z7773 u104 104),Z289⟩,⟨Z1181,Z4464,Z1181,Z1181⟩,⟨(R u36 Z2028 36),(R Z5188 u14 14),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2930 121),(R (R Z6974 u24 24) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,(R Z3995 u8 8),Z510,Z510⟩,⟨(R u27 Z1365 27),Z4654,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2320 101),Z5871,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,Z7123,Z3155,Z3155⟩⟩,⟨⟨Z768,(R Z4131 u14 14),Z768,Z768⟩,⟨Z1515,(R Z4777 u8 8),Z1515,Z1515⟩,⟨(R Z2565 u52 52),(R Z6264 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3323,Z7311,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3604,(R Z7658 u24 24),(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),Z4342,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1760 u100 100),(R Z5100 u14 14),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2800,(R Z6622 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z335,Z3824,(R Z7847 u128 128),Z335⟩,⟨Z1233,Z4506,Z1233,Z1233⟩,⟨(R u108 Z2147 108),Z5441,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2949 57),Z6999,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4026 u8 8),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u91 Z1392 91),Z4684,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,(R Z6070 u104 104),Z2398,Z2398⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7149 u104 104),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4166 u14 14),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1538,(R Z4847 u8 8),Z1538,Z1538⟩,⟨Z2594,(R Z6452 u24 24),Z2594,Z2594⟩,⟨Z3376,(R Z7354 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R Z7696 u128 128),(R u65 Z69 65)⟩,⟨(R u21 Z1104 21),Z4388,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u36 (R u4 Z1825 4) 36),(R Z5129 u14 14),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R Z2830 u39 39),(R Z6893 u104 104),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1249,Z4540,Z1249,Z1249⟩,⟨(R u108 Z2200 108),Z5656,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2981 121),(R Z7036 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z648,Z4060,Z648,Z648⟩,⟨(R u91 Z1424 91),Z4720,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z6130,Z2430,Z2430⟩,⟨Z3257,(R Z7207 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z894,Z4202,Z894,Z894⟩,⟨(R u27 Z1558 27),(R Z4901 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2680 116),(R (R Z6492 u24 24) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3441,Z7395,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3719,(R Z7733 u104 104),(R Z139 u68 68)⟩,⟨(R Z1142 u85 85),Z4422,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1898 101),(R Z5162 u14 14),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩,⟨⟨(R Z481 u14 14),Z3951,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1329,Z4612,Z1329,Z1329⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5800,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7086,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4100,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1477,(R Z4750 u8 8),Z1477,Z1477⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z6194,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3275,Z7254,Z3275,Z3275⟩⟩,⟨⟨Z930,Z4248,Z930,Z930⟩,⟨(R u91 Z1597 91),Z4979,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2712 37),Z6535,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3496,(R Z7523 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7638 u24 24),(R u65 Z21 65)⟩,⟨Z989,Z4306,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5084 u14 14),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2774 u38 38),Z6592,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z296,Z3784,Z7789,Z296⟩,⟨Z1193,Z4472,Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R Z5192 u14 14),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R (R Z6981 u24 24) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4002 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z4662,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2332 46),Z6038,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u46 Z3170 46),Z7128,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4138 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1526 u14 14),(R Z4801 u8 8),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2573,Z6286,Z2573,Z2573⟩,⟨Z3335,(R Z7332 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3616,(R (R Z7665 u24 24) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u21 Z1055 21),Z4354,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1765,(R Z5107 u14 14),Z1765,Z1765⟩,⟨Z2804,(R (R Z6628 u104 104) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z350,Z3833,Z350,Z350⟩,⟨Z1237,Z4518,Z1237,Z1237⟩,⟨(R u108 Z2159 108),Z5457,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2953 57),Z7006,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4035 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1396 27),Z4692,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2406 u39 39),Z6090,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3211,Z7170,Z3211,Z3211⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4174 u14 14),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,(R Z4857 u8 8),Z1542,Z1542⟩,⟨(R u116 Z2621 116),(R Z6459 u24 24),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3384,(R Z7361 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3670,Z7703,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,Z4398,Z1114,Z1114⟩,⟨(R u37 Z1883 37),(R Z5133 u14 14),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2837,Z6903,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1253,Z4548,Z1253,Z1253⟩,⟨Z2211,Z5734,Z2211,Z2211⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7050,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,Z4068,Z668,Z668⟩,⟨(R u91 Z1428 91),Z4730,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6136,Z2434,Z2434⟩,⟨(R Z3262 u128 128),(R (R Z7230 u24 24) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z904,Z4218,Z904,Z904⟩,⟨(R u27 Z1565 27),(R Z4909 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2688 116),(R Z6502 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3447,(R (R Z7504 u24 24) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3742,(R Z7740 u128 128),(R u36 (R u4 Z161 4) 36)⟩,⟨(R Z1146 u85 85),Z4436,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1903 101),(R Z5170 u14 14),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2873,(R Z6947 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z488,(R (R Z3978 u8 8) u14 14),Z488,Z488⟩,⟨Z1345,Z4624,Z1345,Z1345⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5821,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u57 Z3112 57),(R Z7094 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4110,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1496,(R (R Z4754 u8 8) u14 14),Z1496,Z1496⟩,⟨(R u121 Z2516 121),(R Z6203 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3279,Z7262,Z3279,Z3279⟩⟩,⟨⟨Z934,Z4258,Z934,Z934⟩,⟨(R u16 Z1616 16),Z5022,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6539 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3515,(R Z7530 u128 128),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7541 u104 104),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4270,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1634,(R Z5061 u14 14),Z1634,Z1634⟩,⟨(R u101 Z2740 101),Z6561,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z247,Z3749,Z7760,Z247⟩,⟨(R u21 Z1162 21),Z4448,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z5176 u14 14),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u116 Z2892 116),Z6954,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z499,(R Z3984 u8 8),Z499,Z499⟩,⟨Z1352,Z4640,Z1352,Z1352⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5848,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 Z3137 121),(R Z7113 u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z739,Z4118,Z739,Z739⟩,⟨Z1502,(R (R Z4761 u8 8) u14 14),Z1502,Z1502⟩,⟨Z2537,Z6238,Z2537,Z2537⟩,⟨Z3284,(R Z7270 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7647 u24 24),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),Z4316,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5091 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2784,(R Z6610 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3814,(R Z7809 u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4490,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,Z5366,Z2112,Z2112⟩,⟨(R u121 Z2942 121),Z6989,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4014 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),Z4670,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),Z6058,(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨(R u46 Z3177 46),(R Z7136 u128 128),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4148 u14 14),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1531,(R Z4811 u8 8),Z1531,Z1531⟩,⟨(R u116 Z2581 116),Z6360,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3352,(R Z7340 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z7686 u24 24) u128 128),(R u1 Z42 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4364,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1812 u100 100),(R Z5113 u14 14),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2811,Z6884,Z2811,Z2811⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3841,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1242,Z4527,Z1242,Z1242⟩,⟨Z2188,Z5568,Z2188,Z2188⟩,⟨(R u121 Z2974 121),(R Z7014 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z637,(R Z4044 u8 8),Z637,Z637⟩,⟨(R u27 Z1401 27),Z4706,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2416,Z6102,Z2416,Z2416⟩,⟨Z3233,Z7179,Z3233,Z3233⟩⟩,⟨⟨(R Z878 u85 85),(R Z4182 u14 14),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1547,(R Z4886 u8 8),Z1547,Z1547⟩,⟨(R u116 Z2630 116),(R Z6474 u24 24),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3408,(R Z7369 u128 128),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R (R Z7711 u104 104) u128 128),(R u1 Z100 1)⟩,⟨Z1135,Z4408,Z1135,Z1135⟩,⟨(R u101 Z1891 101),(R Z5141 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R Z6909 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4598,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2255 108),Z5747,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7059,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,Z4078,Z705,Z705⟩,⟨(R u21 Z1449 21),(R Z4738 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2443,Z6164,Z2443,Z2443⟩,⟨Z3268,(R Z7240 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z914,Z4228,Z914,Z914⟩,⟨(R u91 Z1584 91),Z4955,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6522,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3472,Z7513,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z7558,(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z4288,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5071 u14 14),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2758,(R Z6569 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3755,(R Z7767 u128 128),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1168,Z4458,Z1168,Z1168⟩,⟨(R u101 Z1998 101),(R Z5185 u14 14),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2924 57),(R Z6971 u24 24),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z507,(R Z3991 u8 8),Z507,Z507⟩,⟨Z1356,Z4648,Z1356,Z1356⟩,⟨(R u101 Z2313 101),Z5852,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z7118,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z764,(R Z4126 u14 14),Z764,Z764⟩,⟨Z1509,(R (R Z4766 u8 8) u14 14),Z1509,Z1509⟩,⟨Z2560,Z6258,Z2560,Z2560⟩,⟨Z3317,Z7290,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R (R Z7652 u24 24) u104 104),(R u65 Z30 65)⟩,⟨(R u116 Z1030 116),Z4327,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1755,(R Z5096 u14 14),Z1755,Z1755⟩,⟨Z2795,(R Z6619 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3820,(R (R Z7816 u104 104) u128 128),(R (R Z326 u5 5) u39 39)⟩,⟨Z1230,Z4500,Z1230,Z1230⟩,⟨(R u46 Z2136 46),Z5431,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨Z2946,(R Z6993 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4022 u8 8),Z560,Z560⟩,⟨(R u91 Z1389 91),Z4678,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,Z6066,Z2388,Z2388⟩,⟨Z3202,Z7143,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4160 u14 14),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1535,(R Z4836 u8 8),Z1535,Z1535⟩,⟨Z2586,(R Z6372 u104 104),Z2586,Z2586⟩,⟨Z3372,(R Z7345 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7692,(R u65 Z66 65)⟩,⟨(R u21 Z1101 21),Z4372,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1817,(R Z5120 u14 14),Z1817,Z1817⟩,⟨Z2824,Z6890,Z2824,Z2824⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1246,Z4534,Z1246,Z1246⟩,⟨(R Z2195 u44 44),Z5634,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7030 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4052 u14 14),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1421 91),Z4714,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R Z6122 u24 24),Z2427,Z2427⟩,⟨Z3251,(R Z7187 u128 128),Z3251,Z3251⟩⟩,⟨⟨Z887,Z4190,Z887,Z887⟩,⟨Z1552,(R Z4898 u8 8),Z1552,Z1552⟩,⟨(R u116 Z2675 116),(R (R Z6489 u24 24) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3417,(R (R Z7376 u104 104) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7730,(R u65 Z127 65)⟩,⟨Z1139,Z4416,Z1139,Z1139⟩,⟨(R u101 Z1895 101),(R Z5159 u14 14),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,(R Z6916 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z469,Z3887,Z469,Z469⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4606,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),Z5751,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3074 u52 52),(R Z7067 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4095,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u21 Z1467 21),(R Z4747 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 (R u16 Z2450 16) 46),Z6178,(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨Z3272,Z7248,Z3272,Z3272⟩⟩,⟨⟨Z924,Z4240,Z924,Z924⟩,⟨(R u91 Z1591 91),Z4964,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),(R Z6532 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3491,Z7520,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R Z7633 u24 24),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z980 91),Z4298,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,(R Z5076 u14 14),Z1659,Z1659⟩,⟨Z2766,Z6582,Z2766,Z2766⟩⟩,⟨⟨Z293,Z3773,(R Z7774 u104 104),Z293⟩,⟨Z1182,Z4466,Z1182,Z1182⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z5189 u14 14),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2931 121),(R Z6977 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,(R Z3996 u8 8),Z511,Z511⟩,⟨(R u27 Z1369 27),Z4658,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2322 101),Z5872,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,Z7125,Z3158,Z3158⟩⟩,⟨⟨Z770,(R Z4132 u14 14),Z770,Z770⟩,⟨Z1518,(R Z4795 u8 8),Z1518,Z1518⟩,⟨(R u116 Z2568 116),Z6274,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3326,(R Z7312 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7659 u24 24) u128 128),(R u65 Z34 65)⟩,⟨(R u21 Z1047 21),Z4344,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R Z1761 u100 100),(R Z5101 u14 14),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2801,(R Z6623 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z347,Z3826,(R Z7848 u128 128),Z347⟩,⟨Z1234,Z4508,Z1234,Z1234⟩,⟨Z2152,Z5443,Z2152,Z2152⟩,⟨(R u57 Z2950 57),(R Z7000 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R Z4028 u8 8),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u91 Z1393 91),Z4686,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R Z6071 u104 104),Z2401,Z2401⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7150 u104 104),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z830,(R Z4168 u14 14),Z830,Z830⟩,⟨Z1539,(R Z4852 u8 8),Z1539,Z1539⟩,⟨(R Z2616 u52 52),(R Z6454 u24 24),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3378,Z7357,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7697 u104 104),(R u65 Z70 65)⟩,⟨(R u21 Z1105 21),Z4390,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u36 (R u4 Z1831 4) 36),(R Z5130 u14 14),(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R Z2831 u39 39),Z6898,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u1 Z417 1),Z3864,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1250,Z4542,Z1250,Z1250⟩,⟨(R u108 Z2201 108),Z5689,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2982 121),Z7043,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,⟨(R u91 Z1425 91),Z4724,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6132,Z2431,Z2431⟩,⟨(R Z3258 u128 128),(R Z7227 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z896,Z4206,Z896,Z896⟩,⟨(R u27 Z1559 27),(R Z4902 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2682 116),Z6494,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3443,(R Z7397 u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),Z3721,Z7736,(R u36 (R u4 Z150 4) 36)⟩,⟨(R Z1143 u85 85),Z4426,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1899 101),(R Z5163 u14 14),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2861,(R Z6924 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R Z482 u14 14),(R Z3974 u8 8),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1330,Z4616,Z1330,Z1330⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5805,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7087 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z724,Z4102,Z724,Z724⟩,⟨Z1483,(R (R Z4751 u8 8) u14 14),Z1483,Z1483⟩,⟨Z2488,Z6198,Z2488,Z2488⟩,⟨Z3276,Z7255,Z3276,Z3276⟩⟩,⟨⟨Z931,Z4252,Z931,Z931⟩,⟨(R u91 Z1598 91),Z4989,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2714 37),Z6536,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3508,Z7526,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R Z7641 u24 24),(R u65 Z22 65)⟩,⟨(R u4 Z992 4),Z4308,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5086 u14 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2776 u38 38),Z6594,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z297,Z3789,(R Z7790 u128 128),Z297⟩,⟨Z1194,Z4480,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z5210,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),Z6982,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4003 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z4664,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2335 46),Z6040,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u46 Z3172 46),(R Z7129 u104 104),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4140 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1527,(R Z4802 u8 8),Z1527,Z1527⟩,⟨Z2577,Z6288,Z2577,Z2577⟩,⟨Z3337,(R Z7333 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3617,(R (R (R Z7666 u24 24) u104 104) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u21 Z1057 21),Z4356,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u36 Z1773 36),(R Z5108 u14 14),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2805,Z6678,Z2805,Z2805⟩⟩,⟨⟨Z352,Z3835,Z352,Z352⟩,⟨Z1238,Z4520,Z1238,Z1238⟩,⟨Z2163,Z5462,Z2163,Z2163⟩,⟨(R u57 Z2954 57),Z7007,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4036 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1397 27),Z4696,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2407 u39 39),Z6092,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3219,(R Z7171 u128 128),Z3219,Z3219⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4175 u14 14),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1543,(R Z4858 u8 8),Z1543,Z1543⟩,⟨(R u116 Z2623 116),(R Z6460 u24 24),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3385,(R Z7362 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3689,(R Z7704 u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,Z4400,Z1115,Z1115⟩,⟨(R u37 Z1885 37),(R Z5134 u14 14),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R Z6905 u24 24),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,Z4550,Z1254,Z1254⟩,⟨Z2222,Z5735,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7051,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,Z4070,Z669,Z669⟩,⟨(R u91 Z1429 91),Z4732,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z6138 u104 104),Z2435,Z2435⟩,⟨Z3263,(R Z7233 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z906,Z4220,Z906,Z906⟩,⟨(R u27 Z1566 27),(R Z4914 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2691 116),(R Z6503 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3449,(R Z7507 u24 24),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3743,(R Z7743 u104 104),(R (R u4 Z162 4) u8 8)⟩,⟨Z1147,Z4438,Z1147,Z1147⟩,⟨(R u101 Z1904 101),(R Z5171 u14 14),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6948,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z491,(R (R Z3979 u8 8) u14 14),Z491,Z491⟩,⟨Z1347,Z4628,Z1347,Z1347⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5829,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u57 Z3118 57),(R Z7107 u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4112,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1498 u85 85),(R (R Z4755 u8 8) u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2519 121),(R Z6204 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3280,Z7263,Z3280,Z3280⟩⟩,⟨⟨Z935,Z4260,Z935,Z935⟩,⟨(R u16 Z1618 16),Z5038,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 Z2729 101),(R Z6540 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3517,(R Z7531 u104 104),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R Z7543 u104 104),(R u1 Z7 1)⟩,⟨(R u91 Z964 91),Z4272,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,(R Z5065 u14 14),Z1643,Z1643⟩,⟨(R Z2748 u85 85),Z6562,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3750,Z7761,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1163 21),Z4450,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1995 101),(R Z5177 u14 14),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 Z2898 116),Z6956,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z501,(R Z3986 u8 8),Z501,Z501⟩,⟨Z1353,Z4642,Z1353,Z1353⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5849,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3138 121),(R Z7115 u24 24),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z750,Z4120,Z750,Z750⟩,⟨Z1504,(R (R Z4762 u8 8) u14 14),Z1504,Z1504⟩,⟨Z2541,Z6250,Z2541,Z2541⟩,⟨Z3285,(R (R Z7271 u104 104) u128 128),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7649 u24 24),(R u65 Z27 65)⟩,⟨(R u116 Z1022 116),Z4320,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1712,(R Z5093 u14 14),Z1712,Z1712⟩,⟨Z2790,(R Z6611 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3816,(R Z7810 u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1200 u85 85),Z4492,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2117,Z5399,Z2117,Z2117⟩,⟨(R u121 Z2943 121),Z6990,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4016 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),Z4671,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),Z6060,(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨(R u46 Z3178 46),(R Z7137 u104 104),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4154 u14 14),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1532,(R Z4826 u8 8),Z1532,Z1532⟩,⟨(R u116 Z2582 116),Z6364,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3353,(R Z7341 u24 24),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7687 u24 24) u128 128),(R u1 Z43 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4366,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1813 u100 100),(R Z5114 u14 14),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2813,Z6885,Z2813,Z2813⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3854,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1243,Z4528,Z1243,Z1243⟩,⟨(R Z2191 u44 44),Z5570,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7015 u104 104) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z4046 u8 8),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u27 Z1402 27),Z4708,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,Z6106,Z2418,Z2418⟩,⟨Z3234,(R Z7180 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z883,(R Z4184 u14 14),Z883,Z883⟩,⟨Z1548,(R Z4887 u8 8),Z1548,Z1548⟩,⟨Z2639,(R Z6482 u24 24),Z2639,Z2639⟩,⟨Z3412,(R Z7372 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,Z7724,(R u1 Z101 1)⟩,⟨Z1136,Z4410,Z1136,Z1136⟩,⟨(R u101 Z1892 101),(R Z5146 u14 14),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z6912,Z2853,Z2853⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4600,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),Z5748,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7060 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z714,Z4080,Z714,Z714⟩,⟨(R u21 Z1455 21),(R Z4739 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2444 16),(R Z6166 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3269,Z7243,Z3269,Z3269⟩⟩,⟨⟨Z918,Z4230,Z918,Z918⟩,⟨(R u91 Z1585 91),Z4957,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6524,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3473,(R Z7514 u104 104),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7559,(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z4290,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5072 u14 14),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2760,(R Z6570 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z287,Z3756,(R Z7768 u128 128),Z287⟩,⟨(R Z1173 u24 24),Z4460,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1999 101),(R Z5186 u14 14),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2926 57),(R Z6972 u24 24),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z508,(R Z3992 u8 8),Z508,Z508⟩,⟨Z1357,Z4650,Z1357,Z1357⟩,⟨(R u101 Z2316 101),Z5869,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),Z7119,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z765,(R Z4128 u14 14),Z765,Z765⟩,⟨Z1511,(R Z4769 u8 8),Z1511,Z1511⟩,⟨(R Z2562 u52 52),Z6260,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3319,Z7309,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R Z7655 u24 24),(R u65 Z31 65)⟩,⟨(R u116 Z1033 116),Z4328,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1757,(R Z5098 u14 14),Z1757,Z1757⟩,⟨Z2796,(R Z6620 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z332,Z3822,(R (R Z7817 u104 104) u128 128),Z332⟩,⟨Z1231,Z4502,Z1231,Z1231⟩,⟨(R Z2141 u44 44),Z5432,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2947 57),Z6996,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,(R Z4023 u8 8),Z565,Z565⟩,⟨(R u91 Z1390 91),Z4680,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,Z6068,Z2389,Z2389⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7144 u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R Z4162 u14 14),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1536,(R Z4838 u8 8),Z1536,Z1536⟩,⟨Z2587,Z6382,Z2587,Z2587⟩,⟨Z3373,(R Z7352 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7694,(R u65 Z67 65)⟩,⟨(R u21 Z1102 21),Z4378,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u36 Z1819 36),(R Z5125 u14 14),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2827 u39 39),Z6891,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1247,Z4536,Z1247,Z1247⟩,⟨(R u108 Z2197 108),Z5636,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2979 121),Z7034,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z645,Z4054,Z645,Z645⟩,⟨(R u91 Z1422 91),Z4716,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2428,(R Z6124 u24 24),Z2428,Z2428⟩,⟨Z3252,Z7204,Z3252,Z3252⟩⟩,⟨⟨Z888,Z4192,Z888,Z888⟩,⟨Z1553,(R Z4899 u8 8),Z1553,Z1553⟩,⟨(R u116 Z2677 116),(R (R Z6490 u24 24) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3418,Z7389,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7731 u128 128),(R u65 Z129 65)⟩,⟨Z1140,Z4418,Z1140,Z1140⟩,⟨(R u101 Z1896 101),(R Z5160 u14 14),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,(R Z6920 u24 24),Z2857,Z2857⟩⟩,⟨⟨Z475,Z3888,Z475,Z475⟩,⟨Z1307,Z4608,Z1307,Z1307⟩,⟨(R u108 Z2265 108),Z5752,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7084,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4096,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1470,(R Z4748 u8 8),Z1470,Z1470⟩,⟨(R u46 (R u16 Z2451 16) 46),(R Z6186 u24 24),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨Z3273,(R Z7249 u104 104),Z3273,Z3273⟩⟩,⟨⟨Z927,Z4244,Z927,Z927⟩,⟨(R u91 Z1592 91),Z4972,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2708 37),Z6533,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3493,(R Z7521 u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7634 u24 24),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z4300,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5079 u14 14),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨Z294,Z3775,(R (R Z7775 u104 104) u128 128),Z294⟩,⟨Z1183,Z4468,Z1183,Z1183⟩,⟨Z2064,(R Z5190 u14 14),Z2064,Z2064⟩,⟨(R u121 Z2933 121),(R Z6979 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z3998 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1377 27),Z4659,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2325 u110 110),Z6030,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u46 Z3161 46),Z7126,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4134 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1524 u14 14),(R Z4799 u8 8),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u116 Z2570 116),Z6276,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3327,Z7315,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R Z7662 u24 24) u104 104),Z35⟩,⟨(R u21 Z1051 21),Z4346,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1762 u100 100),(R Z5103 u14 14),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2802,(R Z6624 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z348,Z3829,(R Z7852 u128 128),Z348⟩,⟨Z1235,Z4510,Z1235,Z1235⟩,⟨(R u108 Z2157 108),Z5447,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),(R Z7001 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4030 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1394,Z4688,Z1394,Z1394⟩,⟨(R Z2403 u39 39),(R Z6072 u104 104),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R Z3209 u110 110),(R (R Z7151 u104 104) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4170 u14 14),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1540,(R Z4855 u8 8),Z1540,Z1540⟩,⟨(R Z2618 u52 52),(R Z6457 u24 24),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3380,Z7359,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,Z7700,(R u65 Z71 65)⟩,⟨Z1112,Z4394,Z1112,Z1112⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5131 u14 14),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R Z2832 u39 39),Z6899,(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1251,Z4544,Z1251,Z1251⟩,⟨(R u108 Z2203 108),Z5692,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2998,Z7044,Z2998,Z2998⟩⟩,⟨⟨Z665,Z4064,Z665,Z665⟩,⟨(R u91 Z1426 91),Z4726,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6133,Z2432,Z2432⟩,⟨(R Z3259 u128 128),(R Z7228 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z898,Z4210,Z898,Z898⟩,⟨(R u27 Z1560 27),(R Z4906 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2684 116),Z6498,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3445,(R Z7502 u24 24),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z3722,Z7738,(R u36 (R u4 Z151 4) 36)⟩,⟨(R Z1144 u85 85),Z4428,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1901 101),(R Z5165 u14 14),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2862,Z6929,Z2862,Z2862⟩⟩,⟨⟨(R Z484 u14 14),(R Z3975 u8 8),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1331,Z4618,Z1331,Z1331⟩,⟨(R u108 Z2272 108),Z5812,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,Z7092,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z725 16),Z4106,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1494 u85 85),(R (R Z4752 u8 8) u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2490 57),(R Z6201 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,(R Z7256 u128 128),Z3277,Z3277⟩⟩,⟨⟨Z932,Z4254,Z932,Z932⟩,⟨Z1603,Z4995,Z1603,Z1603⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6537 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3509,Z7528,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R (R Z7642 u24 24) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z1003 4),Z4310,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5088 u14 14),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2777 u38 38),Z6596,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z298,Z3810,Z7794,Z298⟩,⟨(R Z1195 u85 85),Z4482,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2100 121),Z5215,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z6983,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4004 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),Z4666,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2341 46),Z6048,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3173,Z7132,Z3173,Z3173⟩⟩,⟨⟨(R Z775 u80 80),(R Z4142 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1528,(R Z4804 u8 8),Z1528,Z1528⟩,⟨(R u116 Z2578 116),(R Z6290 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3339,(R Z7334 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R Z7680 u24 24),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4358,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u36 Z1774 36),(R Z5109 u14 14),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2806,Z6682,Z2806,Z2806⟩⟩,⟨⟨Z382,Z3837,Z382,Z382⟩,⟨Z1239,Z4522,Z1239,Z1239⟩,⟨(R Z2168 u110 110),Z5490,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z2955 57),(R Z7008 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4038 u8 8),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u27 Z1398 27),Z4698,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,Z6094,Z2411,Z2411⟩,⟨Z3220,(R Z7172 u128 128),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z859 65),(R Z4176 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,(R Z4870 u8 8),Z1544,Z1544⟩,⟨(R u116 Z2624 116),(R (R Z6462 u24 24) u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3386,Z7365,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,(R Z7707 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,Z4402,Z1132,Z1132⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z5135 u14 14),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2840,Z6906,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4552,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),Z5736,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7056 u24 24),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,Z4072,Z670,Z670⟩,⟨(R u91 Z1430 91),(R (R Z4733 u8 8) u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2437 46),(R Z6140 u104 104),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3265,(R Z7235 u24 24),Z3265,Z3265⟩⟩,⟨⟨Z907,Z4222,Z907,Z907⟩,⟨(R u27 Z1570 27),Z4922,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6504 u104 104),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3463,(R Z7509 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3745,(R Z7745 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,Z4442,Z1148,Z1148⟩,⟨(R u101 Z1937 101),(R Z5172 u14 14),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6949,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z492,(R (R Z3980 u8 8) u14 14),Z492,Z492⟩,⟨Z1349,Z4634,Z1349,Z1349⟩,⟨Z2276,Z5842,Z2276,Z2276⟩,⟨(R u57 Z3123 57),(R Z7108 u24 24),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4114,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1499 u85 85),(R (R Z4756 u8 8) u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2525 121),Z6214,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3281,(R Z7264 u128 128),Z3281,Z3281⟩⟩,⟨⟨Z936,Z4262,Z936,Z936⟩,⟨(R u16 Z1622 16),Z5041,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2732 101),Z6550,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3519,Z7534,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41740 ok41740)
