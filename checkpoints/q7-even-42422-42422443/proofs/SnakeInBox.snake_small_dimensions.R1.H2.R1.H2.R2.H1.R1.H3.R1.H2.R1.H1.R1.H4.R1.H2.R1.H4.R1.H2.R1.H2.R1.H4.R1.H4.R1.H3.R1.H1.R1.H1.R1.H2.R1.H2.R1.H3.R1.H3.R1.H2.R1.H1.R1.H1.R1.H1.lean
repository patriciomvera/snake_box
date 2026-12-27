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
private def s39350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 1071978768916922462) (lf 57349)) (node (lf 4094009381) (lf 1080956278874701864) (lf 4094009381) (lf 4094009381)) (node (lf 7896134315035445444742) (lf 8855446045267516456984) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764565946594) (lf 108859637760070) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030800529) (lf 1035926879670681652) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916741) (lf 1080980469271363668) (lf 14295916741) (lf 14295916741)) (node (lf 16175194289) (lf 11006509092) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546503) (lf 98965711314996) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 963886881576763476) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489043028) (lf 9298239993616737894484) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 8389615675) (lf 1071953477733564428) (lf 8389615675) (lf 8389615675))) (node (node (lf 303139) (lf 102265051504698) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 1144052856904466556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 125909316706469) (lf 999876089398845452) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926620958785) (lf 999880487445594132) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1138823) (lf 3440955) (lf 8707863109667572662340) (lf 1138823)) (node (lf 103915460010125) (lf 1008900883859898412) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679555) (lf 1134999475544096808) (lf 1679555) (lf 1679555)) (node (lf 132507057823917) (lf 84671790792716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600842263877932630150) (lf 3162479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 1008913531397734458) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 1144040759659315302) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 122058407919676) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 131951060148336) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341787) (lf 1080981571400237142) (lf 4228341787) (lf 4228341787)) (node (lf 12913288357932668993566) (lf 16577052686) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 8658067565) (lf 8781650055176219508748) (lf 8658067565) (lf 8658067565))) (node (node (lf 125906229436579) (lf 131951865454704) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 837761899331797032) (lf 12953575583) (lf 12953575583)) (node (lf 16040911075) (lf 882803943187972116) (lf 16040911075) (lf 16040911075)) (node (lf 3383707) (lf 882790197950447642) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 130850474541136) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 878307492130979886) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480269) (lf 954858788983832622) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574823) (lf 107761669537806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 963875882702389312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 7379562415175108132908) (lf 15101239497) (lf 15101239497)) (node (lf 7852564565) (lf 15838576720) (lf 7852564565) (lf 7852564565))) (node (node (lf 846763051944411276) (lf 878297595049787416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064504365) (lf 1135030260728823904) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 13153894451) (lf 1843297) (lf 1843297)) (node (lf 70927023726655) (lf 96766553751566) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11342766243) (lf 864777999202385950) (lf 11342766243) (lf 11342766243)) (node (lf 869299194305118384) (lf 864793392700719162) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16711999657) (lf 98416626499610) (lf 16711999657) (lf 16711999657)) (node (lf 3522835) (lf 846766898489557028) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 97318524526737) (lf 1144009972192886830) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1080966175620202554) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 130851816718356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 3211649) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 954873081494143048) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 9371846811632964010042) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 8191048000041778364428) (lf 974951) (lf 974951))) (node (node (lf 122606218043535) (lf 1116999920173121560) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665309) (lf 1117019164512288870) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772475619) (lf 16577822828) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 792723704303091732) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11879653543) (lf 774711504212951080) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910645915652) (lf 1080987065535823968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664419893416) (lf 11812208759) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3326241) (lf 1071946879858491428) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 8707746011679214305340) (lf 155655)) (node (lf 7315365933) (lf 1135014319756378152) (lf 7315365933) (lf 7315365933)) (node (lf 1646665) (lf 1008893188419354654) (lf 1646665) (lf 1646665)) (node (lf 59930565189677) (lf 108863664685126) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7527046286980976582794) (lf 3506533) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8855234388183685070992) (lf 1116991672963498036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295802005) (lf 1080981568782991446) (lf 14295802005) (lf 14295802005)) (node (lf 958547) (lf 11006902308) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 105562781081664) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 1035944471856726100) (lf 16711622837) (lf 16711622837)) (node (lf 191323345518676) (lf 9150666047623862812768) (lf 191323345518676) (lf 191323345518676)) (node (lf 16980599003) (lf 7305793435686459179020) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235063971) (lf 109961632899144) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 95667981778990) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1112518859728715788) (lf 16443547845) (lf 16443547845)) (node (lf 116061638510497148122693696) (lf 8781713109969049321492) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1204363) (lf 3375425) (lf 1062957272789778500) (lf 1204363)) (node (lf 846773498580074636) (lf 1026927928967725100) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695939) (lf 864785696924631084) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 107761535320076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96766755192972) (lf 3342703) (lf 96766755192972) (lf 96766755192972)) (node (lf 93091568025198314593337380) (lf 1080966174479351866) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 1135043456009207928) (lf 14430036119) (lf 14430036119)) (node (lf 1859795) (lf 108864805060676) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 138548129915004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528627387) (lf 1135024766928781398) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862863) (lf 12013748250) (lf 140202833862863) (lf 140202833862863)) (node (lf 8389500989) (lf 1071933685718958092) (lf 8389500989) (lf 8389500989))) (node (node (lf 125906229502117) (lf 138548935221372) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 864785696119324716) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 1062947928283119636) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 8707863086577828479002) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 131404458762415) (lf 1008901983371526190) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165199) (lf 1135002774078980142) (lf 13893165199) (lf 13893165199)) (node (lf 69826438324271) (lf 129751902421006) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 516147) (lf 1026926277485690944) (lf 516147) (lf 516147)) (node (lf 14295834777) (lf 8855401020266358947884) (lf 14295834777) (lf 14295834777)) (node (lf 16712114405) (lf 130856782774366) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595983) (lf 878304192119652376) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311925) (lf 1035953271707844708) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 13288128563) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634616894) (lf 891790796914212878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419427) (lf 954870333990141982) (lf 11745419427) (lf 11745419427)) (node (lf 106115490054320) (lf 1135009370343440442) (lf 106115490054320) (lf 106115490054320)) (node (lf 16175112361) (lf 90165322604580) (lf 16175112361) (lf 16175112361)) (node (lf 3375385) (lf 882795695508586532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 132503030849705) (lf 864790093830291508) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 1008911880117026880) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 103364428267546) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957885309074) (lf 10470162571) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 1008916277022687304) (lf 2023591) (lf 2023591)) (node (lf 745499) (lf 9298167925027583557696) (lf 745499) (lf 745499)) (node (lf 2023655) (lf 6936714439023520940044) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552459926) (lf 1144021517937393688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021021) (lf 1144040762276560998) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520133) (lf 16577839214) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 8707601874500905631764) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12416589993) (lf 810740301231980584) (lf 12416589993) (lf 12416589993)) (node (lf 8412670170696942895236) (lf 1135032460087623780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 1071960072789655603) (lf 7315742819) (lf 7315742819)) (node (lf 3326245) (lf 891820490170613828) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 8191246189211708604484) (lf 548883)) (node (lf 59926403915789) (lf 878297596391964716) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 1144001177240715294) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 135805524607056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 148437156880390) (lf 3506535) (lf 148437156880390) (lf 148437156880390)) (node (lf 1466419) (lf 1144013270727770164) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1026943870812586080) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 1441872) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 116557897359444) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 1117009265149542484) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 9372081019704308629600) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 882782501369053196) (lf 17114816699) (lf 17114816699))) (node (node (lf 29140078370853) (lf 117658214293590) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 109961632940104) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 846754799298174990) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 96767358664730) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3547567) (lf 108860241739846) (lf 1597587)) (node (lf 1062952877763625100) (lf 1116999921515298860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794243) (lf 1008900885000749100) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 129751768203276) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11812348046) (lf 3539313) (lf 11812348046) (lf 11812348046)) (node (lf 103916265447573) (lf 1135009370007896122) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 7822203200455068467230) (lf 16711868629) (lf 16711868629)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 85772108652568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004373065261234) (lf 1026943873429831776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 12013830180) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105000128748) (lf 7231817309306648477710) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8412490009117514285188) (lf 756691608145297438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1080958478233501740) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 882803943590625306) (lf 16175128805) (lf 16175128805)) (node (lf 3326221) (lf 891809494249029668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 855780697969049742) (lf 1035923581135798318) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62128917192777) (lf 1008905283047260212) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573166) (lf 90169885884436) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515699) (lf 1080969473014235200) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 9298239971626505338924) (lf 16711950489) (lf 16711950489)) (node (lf 16980549845) (lf 15972958318) (lf 16980549845) (lf 16980549845))) (node (node (lf 6375596047) (lf 954870333587488792) (lf 6375596047) (lf 6375596047)) (node (lf 11658900736126696767532) (lf 1117018065000661092) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 794705) (lf 655411) (lf 794705) (lf 794705)) (node (lf 140203773386943) (lf 999877191192526862) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15503515783) (lf 1026907585788018718) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 1116998270368809024) (lf 1630403) (lf 1630403)) (node (lf 16712081609) (lf 108863462883379) (lf 16712081609) (lf 16712081609)) (node (lf 3195163) (lf 891802894763343908) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 954862086377865268) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 1008916278163537992) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 122056126218266) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080579607) (lf 107212988088350) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 1080973871060746312) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 9298167929425630068808) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 8707601870102859120652) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4362330137) (lf 107213659275304) (lf 4362330137) (lf 4362330137)) (node (lf 106115557073053) (lf 1135039060579942512) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382426180) (lf 2023552) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926889590897) (lf 999895884232376340) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 7181131821) (lf 878307491728326696) (lf 7181131821) (lf 7181131821)) (node (lf 47833655336967) (lf 1135043455203901560) (lf 47833655336967) (lf 47833655336967)) (node (lf 909419) (lf 107760126132292) (lf 909419) (lf 909419)) (node (lf 3457321) (lf 1071964475265761348) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 999906875724660804) (lf 1138821)) (node (lf 130304007577765) (lf 864785690951942188) (lf 130304007577765) (lf 130304007577765)) (node (lf 876611) (lf 900812294920405032) (lf 876611) (lf 876611)) (node (lf 13429788193594314407980) (lf 1071986465699643500) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 417811) (lf 900827140340645946) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 1144037461124431968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007267) (lf 1441920) (lf 2007267) (lf 2007267))) (node (node (lf 1270064574955216914) (lf 123158389719136) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1531963) (lf 1144030866671910996) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 9396215820) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 999876089399083020) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 125354795688036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 131951865495664) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012121219142) (lf 806229005626982420) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3416479) (lf 882790194729222170) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1062971565098647632) (lf 1409392645)) (node (lf 7449468967) (lf 1144021519279570988) (lf 7449468967) (lf 7449468967)) (node (lf 1925259) (lf 1135001674567352364) (lf 1925259) (lf 1925259)) (node (lf 9298240007367613317292) (lf 84671925010446) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 900825487919087680) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 9371846801737359360040) (lf 15101255833) (lf 15101255833)) (node (lf 8121131061) (lf 129755660517446) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386137229) (lf 878294296514854936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 1080987063388209219) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 2023600) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548161054703804) (lf 738668409583337486) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368103) (lf 810734803673841694) (lf 1368103) (lf 1368103)) (node (lf 8657575993) (lf 864790094165835828) (lf 8657575993) (lf 8657575993)) (node (lf 16712081639) (lf 84667764465690) (lf 16712081639) (lf 16712081639)) (node (lf 3260687) (lf 7231970443788607258660) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3293521) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 1116988374428614702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184725470445649) (lf 963872585308356666) (lf 184725470445649) (lf 184725470445649)) (node (lf 140203907735783) (lf 108861583835156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023609) (lf 1135012668542779456) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 8855274923874838855732) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443416757) (lf 8781289767206029213708) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 1026927927625547800) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187757) (lf 1144039662764933220) (lf 106115557187757) (lf 106115557187757)) (node (lf 1859683) (lf 14898937907) (lf 1859683) (lf 1859683)) (node (lf 1148553160883421374) (lf 7231817312605183361044) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1333096278779019300) (lf 1116999920575774750) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 55531042054213) (lf 1080973871396290632) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664420122824) (lf 122057602613299) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3326235) (lf 90168544067620) (lf 3326235) (lf 3326235)))) (node (node (node (lf 147337511018500) (lf 3162463) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607917) (lf 1008905281906409524) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433477) (lf 1144024266984898632) (lf 7852433477) (lf 7852433477)) (node (lf 1657395039200723052) (lf 11812503588) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10268893331) (lf 107213927612460) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 1135017066589290568) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 9372026963314640552008) (lf 16846119067) (lf 16846119067)) (node (lf 2039993) (lf 891809492638416908) (lf 2039993) (lf 2039993))) (node (node (lf 1297089473536049176) (lf 95667981738030) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139100905971885) (lf 1135043458626453624) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789637) (lf 1112479277309526028) (lf 15369789637) (lf 15369789637)) (node (lf 70926889525313) (lf 8191237155624174780436) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1342130966965370924) (lf 1008913530189774888) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12027736550504384708614) (lf 8855211858086892765208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726115) (lf 1071964471440556100) (lf 15906726115) (lf 15906726115)) (node (lf 3195179) (lf 122057602613328) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 122057602891870) (lf 155653)) (node (lf 3020201997) (lf 1080971124227833896) (lf 3020201997) (lf 3020201997)) (node (lf 8486430125394151096454) (lf 774706007795662878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1062958375723958342) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 1035935128759353396) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916693) (lf 1117009266290393172) (lf 14295916693) (lf 14295916693)) (node (lf 16175177905) (lf 122056797306916) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429708439) (lf 107214464483380) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1008922877850550356) (lf 12953526453) (lf 12953526453)) (node (lf 191321466421332) (lf 8855446079352376918102) (lf 191321466421332) (lf 191321466421332)) (node (lf 8523833403) (lf 7231970430594467725324) (lf 8523833403) (lf 8523833403))) (node (node (lf 319523) (lf 107214867234874) (lf 319523) (lf 319523)) (node (lf 9298023808194401632412) (lf 86871888756766) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 999897532962947084) (lf 16443613413) (lf 16443613413)) (node (lf 70926084087873) (lf 1062930883168305172) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1204359) (lf 3195197) (lf 8781650085962545086532) (lf 1204359)) (node (lf 130304812884133) (lf 1008900880973979692) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794253) (lf 783720903631814700) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 90169349013516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600842271574581174410) (lf 3211631) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482805) (lf 1026922978950807610) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 1117024659453182064) (lf 14430134423) (lf 14430134423)) (node (lf 2056419) (lf 129754989428796) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 131954482741360) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 1117010364661170262) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862875) (lf 12013699092) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 999876091680899084) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99517413531813) (lf 131954482839664) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 1008898685172187176) (lf 17114341567) (lf 17114341567)) (node (lf 15504007367) (lf 891811142442729492) (lf 15504007367) (lf 15504007367)) (node (lf 3424519) (lf 891797393983979546) (lf 3424519) (lf 3424519)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 8781713150650979549278) (lf 4630814725)) (node (lf 97318524477583) (lf 900815592314437678) (lf 97318524477583) (lf 97318524477583)) (node (lf 129756131000460) (lf 1008901984512376878) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129856897071) (lf 108861181181966) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 963877535526600768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 8265006130714777223212) (lf 16711950549) (lf 16711950549)) (node (lf 7852564533) (lf 15972810832) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364630315148) (lf 810731505138958360) (lf 103364630315148) (lf 103364630315148)) (node (lf 68723570860085) (lf 1135030264486920288) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 13154803780) (lf 6510338129) (lf 6510338129)) (node (lf 70927023595583) (lf 8191237152325639897102) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 11745435815) (lf 878307491057238046) (lf 11745435815) (lf 11745435815)) (node (lf 106115624304824) (lf 1008908580776837178) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503794345) (lf 846766893926080548) (lf 15503794345) (lf 15503794345)) (node (lf 3195157) (lf 7305793448880598712356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849709) (lf 1144021519413788718) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 1116994972639232058) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762366017742) (lf 9933160468) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136348821) (lf 3309953) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 954873085252239432) (lf 1564823) (lf 1564823)) (node (lf 778331) (lf 8855446063959214129210) (lf 778331) (lf 778331)) (node (lf 974935) (lf 8781343810401557757964) (lf 974935) (lf 974935))) (node (node (lf 122608365592719) (lf 1134990678310223896) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 1135033559263707238) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 15972810803) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 7231862348601457147924) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 101716705222821) (lf 878296496611885096) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 1117015862554853472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664285675688) (lf 882808893070671932) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3195173) (lf 882808892869345340) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 882808889648119868) (lf 286727)) (node (lf 7315234829) (lf 1144006673658003496) (lf 7315234829) (lf 7315234829)) (node (lf 44535120453701) (lf 1080950782457413662) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 135802974634054) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980775231620) (lf 3359079) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8855301943827497320592) (lf 1116999922052169780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443416725) (lf 1117010365802020950) (lf 16443416725) (lf 16443416725)) (node (lf 958515) (lf 12617908284) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 107215269789760) (lf 3825410069) (lf 3825410069)) (node (lf 12953526441) (lf 1035944475614822484) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 9298240000213807661152) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 8191237151226128269324) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235080355) (lf 109964250284104) (lf 15235080355) (lf 15235080355)) (node (lf 4362592315) (lf 98966516662324) (lf 4362592315) (lf 4362592315)) (node (lf 16443547813) (lf 98415686975500) (lf 16443547813) (lf 16443547813)) (node (lf 116061638501487749844697152) (lf 1062930884510711828) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335435) (lf 3408193) (lf 1071964472044535876) (lf 1335435)) (node (lf 1062952877965025444) (lf 1080958477897957420) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 900814493943660588) (lf 1794255) (lf 1794255)) (node (lf 130307497500845) (lf 108861046964236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731948684) (lf 3375473) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593337364) (lf 1080971125435793466) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1144050655263965304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 13153992772) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 138551552508028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001394393243) (lf 1144031962425442390) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862815) (lf 10335739930) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 6051198666989325418510) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229436549) (lf 138551552606332) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 900814493138354220) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 1112518860265586708) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 8781713113267584204826) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 1008913530592428078) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845519) (lf 1144009973333737518) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 130851414065166) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417831) (lf 1026927930309902400) (lf 417831) (lf 417831)) (node (lf 16711852185) (lf 8855446056262632734764) (lf 16711852185) (lf 16711852185)) (node (lf 16712114389) (lf 14899216478) (lf 16712114389) (lf 16712114389))) (node (node (lf 6375596059) (lf 864774700667502616) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311917) (lf 1080989264223535204) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338129) (lf 13289021510) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711701987074490430) (lf 891790800135438350) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503515811) (lf 963857191004717086) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 900825488254632000) (lf 565315) (lf 565315)) (node (lf 16711983305) (lf 999897534573559844) (lf 16711983305) (lf 16711983305)) (node (lf 3408153) (lf 891802891542118436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155211) (lf 3539287) (lf 1155211) (lf 1155211)) (node (lf 106114751783057) (lf 878307492533633076) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698602707) (lf 1080969474155085888) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 107762474844186) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230218758660702340) (lf 10470162499) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 1008916280780783688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 9371954901322555981888) (lf 8255168603) (lf 8255168603)) (node (lf 2023639) (lf 7231862344203410636812) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552459918) (lf 86871888715806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557138605) (lf 1117024658312331376) (lf 106115557138605) (lf 106115557138605)) (node (lf 55531981545509) (lf 1048627) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023743073) (lf 738671711339446292) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 828759099802173604) (lf 878300894658461736) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670172895966150788) (lf 1117024658647875696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 1071960077420576828) (lf 8255283307) (lf 8255283307)) (node (lf 3375401) (lf 107763951337540) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 8707755023276515573828) (lf 548899)) (node (lf 59927477723149) (lf 878300894926897196) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646791) (lf 774711505353801768) (lf 1646791) (lf 1646791)) (node (lf 68726792429613) (lf 130849266335795) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 148437157003279) (lf 3539303) (lf 148437157003279) (lf 148437157003279)) (node (lf 434227) (lf 1144021519816441908) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 1080987066341130336) (lf 52232641470535) (lf 52232641470535)) (node (lf 111830139851395718072385586) (lf 14899609694) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640532) (lf 116561319952468) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622825) (lf 1117009268907638868) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 9298276037806919712880) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 891789697402585100) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528357437477) (lf 117660831678550) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 116558702706772) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 78070694699022) (lf 130307497435301) (lf 130307497435301)) (node (lf 3252619) (lf 999895884635029530) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3178821) (lf 999907977518104646) (lf 1597603)) (node (lf 8707709976289488437388) (lf 1135001673426501676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925315) (lf 1026915283510263852) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 130851279847436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11812348044) (lf 3359091) (lf 11812348044) (lf 11812348044)) (node (lf 101716973625493) (lf 1135014320964337722) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 9371846796239801221150) (lf 14430150809) (lf 14430150809)) (node (lf 8389599349) (lf 13154385988) (lf 8389599349) (lf 8389599349))) (node (node (lf 86322065875085) (lf 107212853936152) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 1035951068926492768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699514015) (lf 16577232932) (lf 140202699514015) (lf 140202699514015)) (node (lf 1139548161054703804) (lf 693632416530776078) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526037914533249156) (lf 878294296917508126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575999) (lf 1116987275252531244) (lf 8657575999) (lf 8657575999)) (node (lf 16711999717) (lf 891797393312735258) (lf 16711999717) (lf 16711999717)) (node (lf 3162383) (lf 96768029753380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176731410598) (lf 1035935128356700206) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1513271053890756680) (lf 864793393506025530) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503584177088541540398) (lf 11812372500) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564857) (lf 1080971125838446656) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 9371846805035894243374) (lf 16711753881) (lf 16711753881)) (node (lf 16980549813) (lf 6051171644292049518604) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375858207) (lf 963853892469833752) (lf 6375858207) (lf 6375858207)) (node (lf 11658900734477227950124) (lf 1135032459752079460) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1056865) (lf 1466448) (lf 1056865) (lf 1056865)) (node (lf 1148555360443678942) (lf 8781713106670514438158) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8486285992611741450374) (lf 1026927928028200990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 1135012668878323776) (lf 1728707) (lf 1728707)) (node (lf 16712081577) (lf 11811815475) (lf 16712081577) (lf 16712081577)) (node (lf 3244315) (lf 999889283538616356) (lf 3244315) (lf 3244315)))) (node (node (node (lf 17985282052) (lf 3277149) (lf 17985282052) (lf 17985282052)) (node (lf 97318390276241) (lf 954870335466537012) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704933445) (lf 1080973872201597000) (lf 5704933445) (lf 5704933445)) (node (lf 62129856946257) (lf 129752707727386) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838675991) (lf 92368641548328) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 1080973874818842696) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 9371954905720602493000) (lf 16846151899) (lf 16846151899)) (node (lf 1693419988264583224) (lf 8781388846397831544844) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6510092319) (lf 94568470110252) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472877) (lf 1144046256076603504) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418382426148) (lf 806222408020246540) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889590881) (lf 1062946279015677972) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3959808035) (lf 900827139132686376) (lf 3959808035) (lf 3959808035)) (node (lf 12027736550504451858498) (lf 1144050654458658936) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 876643) (lf 135802840023108) (lf 876643) (lf 876643)) (node (lf 3506473) (lf 108863462965318) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1062957271447371844) (lf 1204357)) (node (lf 103915728511117) (lf 878307491996762156) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 954855490448949288) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 129754385612908) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113810124972175) (lf 3260781) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482931) (lf 954870335869190202) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1135032460892930148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 107764756545596) (lf 2007251) (lf 2007251))) (node (node (lf 1270064576834289691) (lf 125353990381668) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228358203) (lf 1008923977362178134) (lf 4228358203) (lf 4228358203)) (node (lf 12913288357932669026390) (lf 16577036300) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70926889607277) (lf 1071933684510752780) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88255274378863047984037892) (lf 125357413072996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 136349912006776) (lf 8523341871) (lf 8523341871)) (node (lf 13208400242012121219110) (lf 806234503185203220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 8191237158922709663770) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 1071978764487606352) (lf 2483134469)) (node (lf 4228243471) (lf 810743599766863918) (lf 4228243471) (lf 4228243471)) (node (lf 8634058124478226382986) (lf 1144008873822109740) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 900827140743299136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868617) (lf 8855446054063609479208) (lf 16711868617) (lf 16711868617)) (node (lf 8389566565) (lf 130855172161606) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321998758028) (lf 774702708119928856) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738222026805) (lf 1080987068958376032) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 12616958003) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104597409980) (lf 738668412804562958) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3154452519) (lf 878300893987373086) (lf 3154452519) (lf 3154452519)) (node (lf 11806492703664705601592) (lf 1008905282241953844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175128777) (lf 1062947928685772826) (lf 16175128777) (lf 16175128777)) (node (lf 3326223) (lf 7305757420083579682852) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 1116999921649516590) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756680) (lf 1008908581582143546) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192058031) (lf 9932767252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 1135014321366990912) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 9150422829054728552500) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9298276040562678857908) (lf 639588121490604044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 1035911486507892760) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 1080990363735162982) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 14899634270) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 693635711844433940) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 162731479343142) (lf 1134993976845107230) (lf 162731479343142) (lf 162731479343142)) (node (lf 11953940565910847266882) (lf 1144024266179592264) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1117024664420122792) (lf 130853695766579) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178785) (lf 999889285820432420) (lf 3178785) (lf 3178785)))) (node (node (node (lf 95117487743109) (lf 3211615) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833297) (lf 1008913530995081268) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704818709) (lf 963886878959517780) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792662171728) (lf 103365099356196) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671562903) (lf 95667176431662) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 1135017070347386952) (lf 8120705081) (lf 8120705081)) (node (lf 1126021967331868826) (lf 9372081006510169096264) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056315) (lf 96766419140620) (lf 2056315) (lf 2056315))) (node (node (lf 158336117375006) (lf 107214061928494) (lf 158336117375006) (lf 158336117375006)) (node (lf 139100905971869) (lf 1144050654123114616) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 1112496869495832588) (lf 15369789605) (lf 15369789605)) (node (lf 70926889394241) (lf 8707745989688981749780) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1342130966965354530) (lf 1026913083346157608) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023060679) (lf 6862999526919656341528) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 1112519962998456388) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 129754184122448) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 130853695914094) (lf 286725)) (node (lf 7315234853) (lf 1116999921246863400) (lf 7315234853) (lf 7315234853)) (node (lf 8486466154191170060422) (lf 837756402578964510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712165) (lf 1071965574978715718) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7526974222789667537028) (lf 3375461) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7084346957107568115856) (lf 1080962875944468532) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 117112149942421) (lf 1135023664799907924) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990128) (lf 129753378816036) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7895918115861830975622) (lf 102264246198330) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 1026937272601968724) (lf 12416622761) (lf 12416622761)) (node (lf 191323345518682) (lf 9150621006130030886998) (lf 191323345518682) (lf 191323345518682)) (node (lf 17114833147) (lf 8781496932788888633356) (lf 17114833147) (lf 17114833147))) (node (node (lf 811043) (lf 105563586388032) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 92369446895656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676933) (lf 1112511163147206668) (lf 15906676933) (lf 15906676933)) (node (lf 116061638510497148659695712) (lf 81372451045396) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1335431) (lf 3309885) (lf 999906878006476868) (lf 1335431)) (node (lf 130303739076749) (lf 1008913530458210348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925325) (lf 810742501396086828) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 11812306956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638464533) (lf 1026927929907249210) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 1135039057962696816) (lf 14967038151) (lf 14967038151)) (node (lf 2056403) (lf 130854501072956) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 136349106659448) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1117010368419266646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 16577101844) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067517) (lf 8781713105571002810380) (lf 8658067517) (lf 8658067517))) (node (node (lf 125905692598437) (lf 136349911965816) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 810742500590780460) (lf 12819325103) (lf 12819325103)) (node (lf 15504007335) (lf 135799618797588) (lf 15504007335) (lf 15504007335)) (node (lf 3490055) (lf 999883785980477466) (lf 3490055) (lf 3490055)))) (node (node (node (lf 10000375941) (lf 3490121) (lf 1071978765695696990) (lf 10000375941)) (node (lf 131403519221927) (lf 900827139535339566) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972615) (lf 1035923582276649006) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 9530114062) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 466995) (lf 1008911878976176192) (lf 466995) (lf 466995)) (node (lf 15101239449) (lf 8855337969871575646252) (lf 15101239449) (lf 15101239449)) (node (lf 7852433461) (lf 1048656) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 878300893584719896) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1144037459983581280) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838175) (lf 13154312260) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747998) (lf 8707745986390446866446) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11342766215) (lf 900806796221415454) (lf 11342766215) (lf 11342766215)) (node (lf 106115624304816) (lf 1026922979286351930) (lf 106115624304816) (lf 106115624304816)) (node (lf 16712081637) (lf 1112496871106445348) (lf 16712081637) (lf 16712081637)) (node (lf 3227925) (lf 882795692287361060) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783081) (lf 837768496066019380) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 1135009371148746810) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 90170288537626) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 83572548526104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 963880280748900424) (lf 2023615) (lf 2023615)) (node (lf 745555) (lf 8855446067257749012544) (lf 745555) (lf 745555)) (node (lf 2040055) (lf 693631317019148300) (lf 2040055) (lf 2040055))) (node (node (lf 855771350710796430) (lf 1135014318682636312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399599773) (lf 1135033563021803622) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 15973376110) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 7305649324896429572116) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11879653541) (lf 783718703467708456) (lf 11879653541) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 1135030261064368224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 891816092325429308) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 1062952877964492860) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3473717) (lf 1062952874743267388) (lf 548871)) (node (lf 33538124849165) (lf 1144021519011135528) (lf 33538124849165) (lf 33538124849165)) (node (lf 180324806475844) (lf 1116979579476443166) (lf 180324806475844) (lf 180324806475844)) (node (lf 68727060930661) (lf 122052099571763) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497287824) (lf 1135006071473012788) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 134704470204565) (lf 1135024764311535702) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007699) (lf 13154779204) (lf 1007699) (lf 1007699))) (node (node (lf 1261038683667218452) (lf 109960827592776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526425) (lf 1080980468130512980) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034775) (lf 9372026976508780085344) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114816747) (lf 8707745985290935238668) (lf 17114816747) (lf 17114816747))) (node (node (lf 1017911383462019235) (lf 116558702665812) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592303) (lf 102265051545658) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 738668407637180430) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 7231862351899992031258) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3440961) (lf 999907975236288582) (lf 1597579)) (node (lf 1062946280693858444) (lf 1080971124496269356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 954857689472204844) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 9395896332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96766755192972) (lf 3457393) (lf 96766755192972) (lf 96766755192972)) (node (lf 93091568007182266614972436) (lf 1116994971498381370) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255893) (lf 1144052854287220860) (lf 15101255893) (lf 15101255893)) (node (lf 1728691) (lf 122058944790596) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 139647641542782) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001528610971) (lf 1144031966183538774) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612375) (lf 16577151002) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180221) (lf 666610815545278478) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6641602578041397330052) (lf 139648446849150) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 1008900884195442732) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 806234503587856410) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 846773497975242788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1026916381881040942) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 837768497206870068) (lf 14966972559) (lf 14966972559)) (node (lf 13503584177088541573222) (lf 9530507278) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 417815) (lf 1035933476740448320) (lf 417815) (lf 417815)) (node (lf 16711950537) (lf 9371954890327439704108) (lf 16711950537) (lf 16711950537)) (node (lf 16712114357) (lf 130857722298476) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080563215) (lf 878307490654584856) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 1080989267981631588) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838175) (lf 13288529990) (lf 8657838175) (lf 8657838175)) (node (lf 115457101795695841518534718) (lf 999877188910710798) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745419399) (lf 963877533244899358) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 1008911879311720512) (lf 581699) (lf 581699)) (node (lf 16711983273) (lf 1071946878650048548) (lf 16711983273) (lf 16711983273)) (node (lf 3490073) (lf 8707755005684329529380) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171595) (lf 3178845) (lf 1171595) (lf 1171595)) (node (lf 132504104607919) (lf 900818890849321012) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 1116998271174115392) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 108861986488346) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957683957892) (lf 13087506576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 1026930679290298440) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 9371900862525073948744) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 7305649320498383061004) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552427150) (lf 107212988186654) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138589) (lf 1117024662070427760) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 1466496) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023743041) (lf 891809493175287828) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3959808045) (lf 837761898996252712) (lf 3959808045) (lf 3959808045)) (node (lf 1630279) (lf 1135039057157390448) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 891820490371940420) (lf 893035) (lf 893035)) (node (lf 3408169) (lf 999906881227702340) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 8781541999571487998020) (lf 9518817198302440767492)) (node (lf 103915728511141) (lf 878304193461829676) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 783718704608559144) (lf 1646789) (lf 1646789)) (node (lf 13429788193594314408036) (lf 16576938064) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (node (lf 483379) (lf 864793392365174842) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 1117015863360159840) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 15839133804) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 117657408987222) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1135023667417153620) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 9395658764) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 8707754992490189996044) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894308389) (lf 123155772432480) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 123155772473440) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 1071955127135223822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 96767359057946) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 1062958372301406278) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1135014320024813612) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 1080958479038808108) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 9396289548) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1144016569262653498) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255881) (lf 8855446048566051340318) (lf 15101255881) (lf 15101255881)) (node (lf 8121131109) (lf 13288210502) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914386186389) (lf 711652313336627224) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126003273486450842) (lf 1035951072684589152) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194702) (lf 1441843) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105000128700) (lf 792723703900438542) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8412526040113556504708) (lf 878296495940796446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575929) (lf 1135001673762045996) (lf 4362575929) (lf 4362575929)) (node (lf 15504023753) (lf 891811142845382682) (lf 15504023753) (lf 15504023753)) (node (lf 3211535) (lf 1062946280089419812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 1071953480082833550) (lf 1080959577409585198) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580936) (lf 900822190525055034) (lf 184724396580936) (lf 184724396580936)) (node (lf 13503584176538450182190) (lf 103364025614356) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182981059645083369476) (lf 3441021) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515687) (lf 1116998270033264704) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 8855446057362144362542) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547861) (lf 639588118269378572) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1008913529116033048) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126696718380) (lf 1135032463510175844) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8657838161) (lf 974928) (lf 8657838161) (lf 8657838161)) (node (lf 1148555360443678910) (lf 1062927585975828494) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1384489) (lf 1080950781316562974) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 1144019868133081152) (lf 1859779) (lf 1859779)) (node (lf 16174882985) (lf 12013928528) (lf 16174882985) (lf 16174882985)) (node (lf 3277083) (lf 1062939679261327396) (lf 3277083) (lf 3277083)))) (node (node (node (lf 147337511018500) (lf 3293533) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030833321) (lf 963869285632622644) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933397) (lf 1117002669220626504) (lf 5704933397) (lf 5704933397)) (node (lf 70926084202577) (lf 130852219371546) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 5838659603) (lf 107213659177000) (lf 5838659603) (lf 5838659603)) (node (lf 8120639541) (lf 1117002668079775816) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 9371972920119112007752) (lf 14967070875) (lf 14967070875)) (node (lf 1693423836756623416) (lf 738667313292935180) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6510092313) (lf 94568469520428) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472861) (lf 1144046259834699888) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604253569890156580) (lf 1112470481216372748) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926889590849) (lf 1071953478270435348) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1342104577880981538) (lf 954870334661230632) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12027664485213765386246) (lf 837755302798901272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1007723) (lf 999906881429028932) (lf 1007723) (lf 1007723)) (node (lf 3522857) (lf 999907980739330118) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1071964470836330564) (lf 1335429)) (node (lf 130304812916909) (lf 900827139401121836) (lf 130304812916909) (lf 130304812916909)) (node (lf 181426532859970) (lf 1008898685977493544) (lf 181426532859970) (lf 181426532859970)) (node (lf 13429788193594314358828) (lf 78074720927756) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 6420178585566483398790) (lf 3309933) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1532083) (lf 963872584167505978) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 1080990364876013670) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007219) (lf 108864268189756) (lf 2007219) (lf 2007219))) (node (node (lf 1270064576834265106) (lf 125357412974692) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4094124059) (lf 1026938375871692886) (lf 4094124059) (lf 4094124059)) (node (lf 12913153249393756520478) (lf 9529876494) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 8389615725) (lf 76974404534284) (lf 8389615725) (lf 8389615725))) (node (node (lf 88255274414894044026257412) (lf 126454307315814) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 138548935262332) (lf 12953575611) (lf 12953575611)) (node (lf 13208400238163494748198) (lf 1112479277846396948) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3514795) (lf 8707745992987516633114) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 122054381387856) (lf 4630618117)) (node (lf 7449600047) (lf 878300895061114926) (lf 7449600047) (lf 7449600047)) (node (lf 15906480325) (lf 837765198671986734) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 11812323342) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 954868683447631936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430052505) (lf 6862999537914772619308) (lf 14430052505) (lf 14430052505)) (node (lf 8389566549) (lf 13288603718) (lf 8389566549) (lf 8389566549))) (node (node (lf 103364630364308) (lf 878296495538143256) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738222026797) (lf 1117015862219309152) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 12617932860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 882802293517877262) (lf 2089087) (lf 2089087))) (node (node (lf 6912548903) (lf 837756401438113822) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 1080962876280012852) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128745) (lf 1071955127940530202) (lf 16175128745) (lf 16175128745)) (node (lf 3391763) (lf 8707709969688055742500) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9666409167489918418951) (lf 3391829) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 97318524526761) (lf 1135002772938129454) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 1026922980091658298) (lf 1728595) (lf 1728595)) (node (lf 140203907735759) (lf 122055723565076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466535) (lf 1144019867797536832) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 9371846808334429126708) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 991351) (lf 666609716033650700) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 1080947482781679640) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 1080990367493259366) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 16577708126) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8707556838504631844884) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 97318121824421) (lf 1135014319085289502) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953868501719538221060) (lf 1026943870007279712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1080990369708572840) (lf 135805659381870) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3211553) (lf 8781713118765142343716) (lf 3211553) (lf 3211553)))) (node (node (node (lf 95118293082253) (lf 3277151) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751733905) (lf 1026919680415924276) (lf 106114751733905) (lf 106114751733905)) (node (lf 7852433429) (lf 1026937273742819412) (lf 7852433429) (lf 7852433429)) (node (lf 16175194349) (lf 107763145932836) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 95667175841838) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 1144024265844047944) (lf 3825541145) (lf 3825541145)) (node (lf 8389402715) (lf 8855446078252865290324) (lf 8389402715) (lf 8389402715)) (node (lf 8523849851) (lf 999895883695505420) (lf 8523849851) (lf 8523849851))) (node (node (lf 158336117375000) (lf 98966516621364) (lf 158336117375000) (lf 158336117375000)) (node (lf 139100905906333) (lf 1144050657881211000) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681093) (lf 891811141905858572) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926621089889) (lf 8781532965983954173972) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1342130966965370914) (lf 1026927928699289640) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 127008023044231) (lf 9150395792063801491480) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943843) (lf 108857020432435) (lf 16040943843) (lf 16040943843)) (node (lf 3309867) (lf 130853695766608) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 7305793462074738245692) (lf 548869)) (node (lf 4094009357) (lf 1134999474403246120) (lf 4094009357) (lf 4094009357)) (node (lf 8486466157489704943750) (lf 963857192145567774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 1112519963132674118) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497320616) (lf 1080971125033140276) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 1008923974744932438) (lf 16443416773) (lf 16443416773)) (node (lf 958563) (lf 130852890460196) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 107214867136570) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1026937276360065108) (lf 12416622745) (lf 12416622745)) (node (lf 191323345469524) (lf 8855473106447699329120) (lf 191323345469524) (lf 191323345469524)) (node (lf 16980599019) (lf 846753704350023692) (lf 16980599019) (lf 16980599019))) (node (node (lf 11208532131) (lf 107215269888064) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 94568470151212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676901) (lf 1062947927746248716) (lf 15906676901) (lf 15906676901)) (node (lf 116061638510497148659564608) (lf 8707863083279293595668) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 1597575) (lf 3350935) (lf 8781713136357328388164) (lf 1597575)) (node (lf 130304812884109) (lf 1026915282369413164) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 837764099160358956) (lf 1679499) (lf 1679499)) (node (lf 139104127590605) (lf 103363488743436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015053) (lf 3309935) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538661720085) (lf 1035930178205564986) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038103) (lf 1144046257217454192) (lf 14967038103) (lf 14967038103)) (node (lf 2056371) (lf 12617515068) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776339) (lf 136352529252472) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 1135024763170685014) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 10335182874) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389566525) (lf 1062926486464200716) (lf 8389566525) (lf 8389566525))) (node (node (lf 125906229469349) (lf 136352529350776) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 837764098355052588) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 999897533499818004) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1062934181703188506) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 1071986462277091436) (lf 11074117765)) (node (lf 105015240155279) (lf 954870335063883822) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714439) (lf 1116988375569465390) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833839) (lf 122055320911886) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 466967) (lf 1008913531800387648) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 9371846803936382615596) (lf 16711852233) (lf 16711852233)) (node (lf 16980582645) (lf 129757271130206) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080595991) (lf 837753102903230488) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977645) (lf 1144037463741677664) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 16577495108) (lf 794719) (lf 794719)) (node (lf 115457138711704186634747966) (lf 882783600880680974) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503532199) (lf 954849991749959710) (lf 15503532199) (lf 15503532199)) (node (lf 106115624272048) (lf 1080966174814896186) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175112393) (lf 891811143516471332) (lf 16175112393) (lf 16175112393)) (node (lf 3277077) (lf 8707745998485074772004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 97318524493969) (lf 878304193998700596) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698586323) (lf 1144016570403504186) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 11812421658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822122132367603810436) (lf 107212585435160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 963880284506996808) (lf 1368215) (lf 1368215)) (node (lf 1007707) (lf 9150593972437638709312) (lf 1007707) (lf 1007707)) (node (lf 2089207) (lf 792723703766220812) (lf 2089207) (lf 2089207))) (node (node (lf 999886538786652302) (lf 1143997877564981272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021037) (lf 1144040758518464614) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 15972884590) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 738671708118220820) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12416524453) (lf 878297596123529256) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 1144037460319125600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 999902483382517820) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 103365905219644) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3506485) (lf 891820483728162884) (lf 286739)) (node (lf 59927477723173) (lf 783720902490964012) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 1134993977985957918) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 129754385449040) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 148436083138566) (lf 3457383) (lf 148436083138566) (lf 148436083138566)) (node (lf 8855301943827363070096) (lf 1135014320561684532) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1098995421161226388) (lf 1144031963566293078) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 811091) (lf 13288996934) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 109964250185800) (lf 10268893333) (lf 10268893333)) (node (lf 16711688377) (lf 1080980471888609364) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 9298276029010826690656) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816731) (lf 8781532961585907662860) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351717) (lf 116561320050772) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 105563586428992) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 96766553120782) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195139) (lf 738675006653104154) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1062958370958999622) (lf 1335443)) (node (lf 1062952877965025420) (lf 1116987274916986924) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695883) (lf 963864888726962220) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 122055186694156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96766755192972) (lf 3482023) (lf 96766755192972) (lf 96766755192972)) (node (lf 103916265447589) (lf 1116999922454822970) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150857) (lf 6862963501421172195358) (lf 14430150857) (lf 14430150857)) (node (lf 9224480056518695862450) (lf 129755526299716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 139651064135806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 1026943869671735392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612319) (lf 11006271524) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527037) (lf 666610818766503950) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113757855906) (lf 139651064234110) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 1026915282704957484) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 96767358427162) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 882802294994272292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 1026927929101942830) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 864790094971142196) (lf 16040714383) (lf 16040714383)) (node (lf 13503521126143666995246) (lf 84672327663636) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123072213014) (lf 1035935129564659776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 9150666019036560490540) (lf 15101141145) (lf 15101141145)) (node (lf 16980549861) (lf 15838740588) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596055) (lf 900827138058944536) (lf 6375596055) (lf 6375596055)) (node (lf 95509714830349899919687724) (lf 1117018061242564708) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8657838161) (lf 16577511494) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 8707863079980758712334) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15503581351) (lf 1008913529518686238) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 1080969473349779520) (lf 1614019) (lf 1614019)) (node (lf 15369576617) (lf 103365904662579) (lf 15369576617) (lf 15369576617)) (node (lf 3162395) (lf 8781541981979301953572) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1269899) (lf 3195229) (lf 1269899) (lf 1269899)) (node (lf 132503030849681) (lf 900827139937992756) (lf 132503030849681) (lf 132503030849681)) (node (lf 8043744303020015894674) (lf 954873082634993736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 10335420442) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 86871083409438) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543157) (lf 1035937878545055816) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 9371909869724328706120) (lf 8255135771) (lf 8255135771)) (node (lf 1693423836756623476) (lf 738667310071709708) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8191210140077751713934) (lf 92369446854696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472885) (lf 1135039056821846128) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 1048695) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023611969) (lf 96766956011540) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7181033517) (lf 864783496760524840) (lf 7181033517) (lf 7181033517)) (node (lf 56630687899719) (lf 1144046256412147824) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255299691) (lf 107764152664132) (lf 8255299691) (lf 8255299691)) (node (lf 3424553) (lf 1062957276011003972) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 891820486949388356) (lf 1106053)) (node (lf 97318390243469) (lf 864785695783780396) (lf 97318390243469) (lf 97318390243469)) (node (lf 745539) (lf 837761900137103400) (lf 745539) (lf 745539)) (node (lf 13429734148749317144620) (lf 1062971569863491678) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96216999387271) (lf 3195245) (lf 96216999387271) (lf 96216999387271)) (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 12618104422856248672326) (lf 1135030261869674592) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056437) (lf 15973351534) (lf 2056437) (lf 2056437))) (node (node (lf 1270046982769172498) (lf 123154967126112) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9150449853405299277976) (lf 1144030862913814612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 52232909938719) (lf 12013633548) (lf 52232909938719) (lf 52232909938719)) (node (lf 9372081034554964132026) (lf 891789700623810572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894341157) (lf 123158389817440) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 125354795728996) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 98415821193230) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 7305793443383040573466) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1071965571556163654) (lf 1089541)) (node (lf 3154436111) (lf 1144008872681259052) (lf 3154436111) (lf 3154436111)) (node (lf 1794187) (lf 1116987276057837612) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 81373390077966) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 1144021520219095098) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950551) (lf 7084360464600666636328) (lf 16711950551) (lf 16711950551)) (node (lf 8121131093) (lf 122059079008326) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 756688309610414104) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 1080987065200279648) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265145767599913156766) (lf 1466544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105000063164) (lf 7231862345302922264590) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 8412526040113757855876) (lf 783713205909569566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8657575997) (lf 837768496401563700) (lf 8657575997) (lf 8657575997)) (node (lf 15504023721) (lf 1112497969947000858) (lf 15504023721) (lf 15504023721)) (node (lf 3244303) (lf 1071953479344177188) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3260753) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731410574) (lf 1080971124630487086) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184725470322760) (lf 954865386053599290) (lf 184725470322760) (lf 184725470322760)) (node (lf 140203907735787) (lf 107762072190996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981059645284720644) (lf 3359103) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515671) (lf 1116999922857476160) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 9371954891426951331886) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547829) (lf 8707502790911056789516) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 1026904287253135384) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 1144039659006836836) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843422) (lf 2023504) (lf 1843422) (lf 1843422)) (node (lf 1148555360443547838) (lf 6051225691885624573972) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1333096278779019300) (lf 1080971123556745246) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1613893) (lf 1008916277358231624) (lf 1613893) (lf 1613893)) (node (lf 16711753897) (lf 16577331280) (lf 16711753897) (lf 16711753897)) (node (lf 3293467) (lf 1071946878650286116) (lf 3293467) (lf 3293467)))) (node (node (node (lf 17985536013) (lf 3342685) (lf 17985536013) (lf 17985536013)) (node (lf 106114751766673) (lf 963877534721294388) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 1135017067730141256) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084186193) (lf 10335813658) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838725143) (lf 94567664803884) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 1117002671837872200) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 9371981927318366765128) (lf 14698569883) (lf 14698569883)) (node (lf 2040053) (lf 882802293383659532) (lf 2040053) (lf 2040053))) (node (node (lf 158336117096472) (lf 107213927710764) (lf 158336117096472) (lf 158336117096472)) (node (lf 103915996946589) (lf 1135043454868357240) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 806229005090111500) (lf 15906676963) (lf 15906676963)) (node (lf 70926889525345) (lf 7305793440084505690132) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1342130966160048162) (lf 1008898684836642856) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12027736542807803314182) (lf 1008892088639291416) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 1112511166905303108) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 1071965574777389126) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 107760730112068) (lf 1597573)) (node (lf 130304007577741) (lf 954870334929666092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 1080956280015552552) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 81373255860236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600770206283894702214) (lf 3342701) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466531) (lf 1008908580441292858) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 1135033560404557926) (lf 14967038163) (lf 14967038163)) (node (lf 2056439) (lf 12617121852) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501148690) (lf 126453502009446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8254890043) (lf 1080981567642140758) (lf 8254890043) (lf 8254890043)) (node (lf 12913288357932669026334) (lf 12013649934) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70926889558125) (lf 8707863078881247084556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99517413499043) (lf 126456924700774) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 1008893187614048286) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012120989734) (lf 96766955773972) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3547567) (lf 8781532969282489057306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 1071986461069115472) (lf 2483200005)) (node (lf 7449468943) (lf 864786795295408174) (lf 7449468943) (lf 7449468943)) (node (lf 13758931085) (lf 900815593455288366) (lf 13758931085) (lf 13758931085)) (node (lf 62129856929839) (lf 103363622961166) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 954870336271843392) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 8412526040109193527340) (lf 16711868569) (lf 16711868569)) (node (lf 8389566517) (lf 14898937936) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364630364300) (lf 783709907374686232) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311931) (lf 1117015865977405536) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 16577429564) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 1062946278613024782) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6912598055) (lf 878304192522305566) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 1135006071808557108) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999689) (lf 1112519960179884058) (lf 16711999689) (lf 16711999689)) (node (lf 3490067) (lf 8781496945983028166692) (lf 3490067) (lf 3490067)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 1135014320159031342) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1035930179346415674) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 129752305074196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 3539327) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 1144021520621748288) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 8855446060660679245876) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1040503) (lf 6051225687487578062860) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592731) (lf 1080971123154092056) (lf 122608365592731) (lf 122608365592731)) (node (lf 103916399665325) (lf 1117019160754192486) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 15839158380) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 693635715065659412) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11342766245) (lf 1144021518340046878) (lf 11342766245) (lf 11342766245)) (node (lf 11953940559313576148996) (lf 1035951069262037088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117019166727536808) (lf 11812208691) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3277089) (lf 1062939680603734052) (lf 3277089) (lf 3277089)))) (node (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607913) (lf 1026927929504596020) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308434414017740820) (lf 1035944472997576788) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107185) (lf 108862657576996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 107214061830190) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1144024269602144328) (lf 8120639529) (lf 8120639529)) (node (lf 8389402709) (lf 9298167936022699835476) (lf 8389402709) (lf 8389402709)) (node (lf 8389615707) (lf 1062946278478807052) (lf 8389615707) (lf 8389615707))) (node (node (lf 1335331) (lf 107214464581684) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 1144052853146370172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681061) (lf 98415686582284) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089857) (lf 891794095449096212) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1417261) (lf 1035935127954047016) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093634) (lf 9371846792941266337816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 108863664291910) (lf 16846282987) (lf 16846282987)) (node (lf 3326251) (lf 11812208720) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p39350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc21c843700da01ac016802b00521be437b85bf0b96131c25d856508de247c3bb83c3015643c43738437085e01bc03690bd0a6e059416f82e70d5e1d3c12d4b778d4e0baa486d0ef21ce437c12b8b77121a247e036806b0156245a486c06d00d61ddc4868705015624a2486c7770df20e8c373866f087210bc036806b0eae1d548798667123e1144486826b0159247e21c842f0cde199c010802d214a354c87a826b048a0bac253890d1d6a247c1f78914a1eb01b4035802b00320f04056892906de0dcc48081ad11ee064474050f38dce0e8c3aa86f90cc21ddc337806d00d60f1c1e180ab21e30a241b9892896ef1b9c3378b3d09ba137c2f085e315ea1ddc36a84650aba11445bb8d530e0a1aba877d0df217e439c1d186e704ae249425f90ed0eae1c1448b8777125143b621b842f00de01b4016802b0042006429b80f902c9439e036806b21ce134486950eb8b520baa873d0df00da01ac055892507461be426183c321ce43a6035806d015623a2873c06f00d600a400c836d01d604ea872c6e7075a1d5c3ac86a7048a0baa870c40b1a95437e12b90e100da01ac05590dea1c701ac03680ab1211438687182570cde01b403590e121ca1bdc055828f12121de487350bd875a1b9c3ab86a72179439e035806d0156437449450e5875a1b9c12b866f00da01ac56a877916ee1c143aa86610bb61b3c05590dd051d4386036806b015e4382871c2570cde42fc14690df21c324942178427005a008400c84c3096e13341f28401121a3a44747840b1d19437e4848783122d43763828731043a1cd2862cad50f062cf252cca59218a28ba866c1ad0b2942f6037806d005200841d6875902d60914521c10505d5283e0e982ea84af42f412b806d00d6283c866868114864374055828ca1bb09dc49050db8f3a1f3286cce81081639f2521d0bf0511283e217802114b2295434185c50b72174420188fb04f6290c2138019005a0f9c01581b12162283a866c06d00d64334869c0ab124905be298816ea0bf0a7482f50cf853a1b9c38886aea19b008421790cf0ba216e42018427003200b42e283e7219a436486d840b00da01ac86950db80da390c11f8ebaa1b301b4720823f1d61435e16d86aea1ab2b240c98a16a1a702ac48650d185360af2160c29b0581433e85f8920a19b01b4761823f1c8942fe036806b015542f685e90bea1971c1439850c98e423fba863c203040a3bfa82fc71120bd43160f68aac9dcf3ed41058ee6a18708b41b581b2a17b42f42dc90c4a17b01b403580ad085e109c01680210032249448f85c50ba20f9c48d8403121a3a3c1f78915096224441ec8e8c84af095c31d90bd217e19f432d90c3218b430449250c380da01ac2e285d1218602b4479891b123e1b84035806d015a06f4824888b0f421fac86282fd11c94316036806b015a07640c78193045a23da861c021085e100c2138019005a0f9c25f84cb2182243448d891f122a24441ec83ef1d514306036806b015d42fe036806b015a248285ec25700da01ac34080ab124142e60c981d6a16b1dbc5684b5b841617b430c4257886e10bc213806d005a006412a8b5b0812095c37481cf04b60e7c1d683ab216a2dac5688b7313aa16cc85c83e716962cdc26184b7161a2c7c29f83d90a323ab285ac26f0b7224925adc06d04aa2d6c13789250ba224325adc06d04aa2dac57886e5099a2cdc85c8ad104d6248212bc06d04aa095c85a8a0116d62d6c0de86e50dc224841358ad105ee42e459b84d1098612dc4ae8b0d163e03cc1f7845f03b6126c3f590bb91b2218285cc77b0ede2dbc5b983ad216f1c143aa50b584de17144924257881217742ef826f04c609b448f8019005606c412b88f2a16301ac8598203216142ce7168e29081638aa858c06b1c4642be1058e8484af06f437084270812006401683e71236242447b82f70326075c3f582570ab61e8448a888b07de167212bc4b112220f6473e425584aa0b8412b50ad830e074a3e3c8a50f8d0aee14d82ba8e771cec34b8736a1570a743858334996f0bec17a8cb687930a7419743c587920b4c1e250a987461d5a853c06b008a0212852c4a50801428e03582250882011c04350a1913220de45d8836893b1b8c24e505980924162201c3d10805427e0358049087e021a84ecb7b167a1dbc56a509b842e021a07cc0fb01f214dc21b8034814301b4050509991961fda3c9c0750f561e4c41b83dea12f0c0c1e150958a0a424e3d69091914a21ca847c3cb0ade0f7a3fec3cb0ade010c1ef47958f2a1ff2846c04307960f7c0ce883b0fcf21fc3f3508b8e121cd2844c4f10d5d1fe646687f8a10f0244835d06b0ff1421627a843a833700ec0cd8074a1070c341e35081893241fe349886320fb234c45a483f919620fa83dc5ed0c2d41e6167880711b2204283bc7f711961e9a83ac057012141ce1d7870520c541c63d387b391961eca837c8cb0f9d41b63e8906b919a1ed2834c89d10fe1eba0cdc19b20cf1eac3f2c8bb0fc9419622f8498a0c71b9c2958756a0c31ba40e382eaa0bf0ea419b505d87521c44199505b889e029282cc43f07cd415e373866120ab073c2d750538ab615ca828c07d0285413e1778293032e0d1c154504d83d207841754d058dc21b8c682504b85de0cec1dd50498ab6166a377c6dd0ddd2ff617782f917f9) (ReplayFast.packedGroup 6 0xe8c8ac850b0eaa19644ed913f060218ec44582910526290c1818a6491171b743478a51154e06ec1c991408d1f1b740de86f3117a1e84408886111160b3c2cd868f09322a741ca89ca94cb1b7451d8a6503760e4c14a9140a273236445e51098d621ad435c87350e620dbc30f8a7c93b71b7449b8935127e251c4a982ff03760e4c14a80f7059e204440c87a10f3a22f443486f30d121262054c0a913b5438e36e913894bb07b451549db8e6e29744b18ad902e245b44ed4b1f8cb20eb412d4a5d84ae1dd4871492985fe1b748a248af915e1fc2054c25700da01ac58f80a914661dc4515910911ed02a61d18257015229744948257074602a452e914d11f52976036806b22c6442452e516380da09ac1e382d504a102a68b983a322b2095c036806b01520a0c0f69162a2e70e8c8ac916f83da24128b6c06f00da14ac0b34a438dce00a401087550eae283c8b7852b14854566037829d0e220cda58fcb1f06e224c458f837104ae45648adc9a90ee226828acc36b06e20d641d1914d04f225bc1e390f7228f25f418086dd05261ae44bc898112d606ec1c980f122830b3c40887a1227322f43794b1f8746095c89c8b1f140e1dc45008279228144e60ff89630ee2257489c914195620c0c1e04b1f84ae0e8c8a09097163d44fe07980f113952c7e5588a5d037644fc07980f122ee1dc458f816f13a94506036825f04a20b541e04a5d94aa1dc452e4ab180d609e4558822ea27f0bfc88286dd00de01ac8b1829507260b3c40887a1117a04fc4d082ff0dba1dc454686b90de524a6494877112412ac6035802b003209e431081b304511cde12b806b00560064558913f14422d0439b911922da0e8c13c9141045e08a41e08621060606ca8a0d11906e2265239bca2116821c148a08ac50efe2cdc3118737225e26528a0c3730e761cd4369914722812d065a08b450eca453c8bd8b36a27f2ac412b877d0ece456c8b9915522b228dc1b9913e93c3281c4f08a0122f70dcc8bcc6230e7545ce8ad82570ee62ac48b98a3322da09e4036806b015a24a28bbc0f301e22c9c0b789daa2e7456c12b877d156201bc035917314560dcc8b28141134145d633e8730a2e7456c1d186e70e0a1d54558825722e619f439d5173a25e0dcc4b9515b84ae1e043b3877d1562446450b8ad115ba188c382873706fa2612558c2571562453c8ad917195ba1e045a2515b84ae2ac488c87050ab227dc56290d514f21b4c39a837b1329452e41688c19186230286ac347223d156612b911903fe01bc3be878115a227bc2ac8a69223e0ce41a090ab1529156617f87050dce1b7421b842f05361b4c39886030c3e435456486b50de622fc3cc88870ae615642ad86af159a19643aa875322470ebc24f85369563095c8a5912522b60ce48918b4106ae0c0c5584b41a2b22d143ae8b40a2b31dcc3b38b7e956345b48ac8773156245340f68a5ca29b01b4136914ca2b30e8c8ac516f8056008432c865f03a545668ac83c6a2db45b459b877316dd45b63b8877d1681458e55887711551452e12b915b06720dd41b7835d229645ac8b1911f14c945ae4ca87671359458e37383a30e0a1d54893d11f14f21df48938a84a297095c8ad835d13ee1df43b38a0b07461c148a5515b83fe456c3be87730ece458c8b389ad074645244d45169850624a28a4c6e70e761c148a4516780de01ac09f51658052006438287350da21b4c07551638872109c5b98b6f0e761c148b0c63322bf1b3c39a515d966e1d945a2515b80de01ac09f8994a2b30a0c48b5157850624b28aac77d0ece2dcc13c8a36a25f0dd41be912ea2a7436c46342c385360b0a8a8c341223d453e3b38769158944de35c9136a29b197c12a514b93da280450586e70eaa197c4f2c1ed13c94416037829d2209452633e8754a28f09dc48b514583b61bcc8a1c7f1115e23128a0c06b005600641148629036544fe0358b73227628da89ec29b06060afa89dc623045d44e649d827912b944de1559135901244ce3cc88bf0de544c61b78379225f285c3c08a20a25b15ec0d8512b83da28fa894d11f14f1449e32f81ed147544964fb8773140d448e88f912194f21dcc546511f85fe1b7414986b90322447637982a9223743e445f5119a2322d043ba8ac4a2331dcc3c08ad882d728843b98a3282cf059c171816a921b1b9c486511780de01ac88ac13b1349444e0bb91118f5223343ee510f8d461cc20b7c3af02dd44363698734a2171b4c417c7050e691e7e3cf882ea2130a0c057510787460f1a882c39d065d440e36c836f0e6905be037806d020605ba880c867111f22bc44750ff91a61f2a459c7a111661a4a87ed0bb0f9143ee87c87ca905720ac87cc8d3101143de16b82d300de01b40b250f58e221d5a879c7a110220b3a877c82d0fdf230c3f750bd91b2222a507c02b00421d543ab865f0cb2129c507425784ae42fc47948ad915e22b2486c3a30e0a43b43ab425784ae243485e90bf21dd43c63c1876b15b943be484876d1259439e496876b122d437e3b589aca17b01b403580ab2179434e5248a2103da2a7a85ec06f00d624b43af892911d2247e1ba813e921b095c3378439084e01b403590df0746439c486891f015a249448b86f90dee172c3bb83c112520dcc38286330e61247e48690ef21ce437c12b891f00da01ac869491f8746)) (q (ReplayFast.packedGroup 6 0x28045b986e707461c148ac875507862aa419c837306de449c515416f84ae1e6c3b3816b058e02a40b787cd127e03744d647cd8ece282c3f88a9106720dcc3e6490d8dba1adc83286f3092f44e4430416f861a1b9c48683a30e0a05bc3aa83c7092e19fc39847f180de42ac3b3830d078a0f0c1d1839f156a26dc8aa479b82d60b1c054825713ee1e6c3f88b450eca2cdc4ed82c704ae02a40b589f70f361fc45a28765166e0c34015801905361b4c1b783c5057a26a449a81b093b727dc53c89db220a2ac454f91511441276e19c8373223e28823f8c30d07460f0c19c837306de44a4510479b84ae0b1c4fb82ff02d602a436e806b13a22b14382877f166e276c4f286f3118a1e6c3f881d7031e278453c90d51442188c116827b122d27860c7829b0da60c1c15e9131032627824f2c6b10d6a2786597861f0e61276e03681b9037a06ec5998b1f149127468a79170935307fc8aa8b4082d7095c163816b132a1dcc4d4416b84ae0b1c88c912500de01ac09f833906da0dc4890911f02d5125e3738437085e1a5c34e8757141e14da163c0a904ae01bc0358497058e04ea347c3a922b10b1e037806d058e059c25c84cf098a033406e868f0d6e1ae4538468f8d1e1b744e889e922660aae149806f00d60aaa4e8c68f085e008401684010dba1cdc4dc8a7114da29d407b845f0de622f445f87a10f32218442e9065093611fc28c83ef07b22a445408a7d0aba415c51d899d837624a239bc2930dba01bc03586f3117e1e64155c80905560ce409f42c78972131436e806f00d604fc09d8339019a037485f868f058e29c41499136858f1a3c36e86b70e6e1bcc45e87a110c20b1c3448a748e6f1adc34786dd22691a3e17f82f513d11a2614982aa858f142c36e9065058e0b3435b86dd0de622fc3cc88090556240224bc0a90972131412b86dd12de26344c882ff0d6e1bcc45e87a110c2125c28590650d1e03dc4b54497815213144c684b91322117c12b86b712de0bfc36e84cf13121bcc45e87a110c21cdc24b89a922b61a241f7875d133a26b4374865907461d624e5c6e70e0a1d4a4dbc1ed14c1258e58b87691579255e46988be8e6f117c36e849707de2674374868f12d603dc832850b0a3226b43828753215219644c2877f13411a3e037806d02ce03ec2958165135a0e843b48984892f01bc036849b092e03dc285816712d51a264d48775130902a612b80a90d1e1a2439b875d135201bc035813a8e6f01bc035813b13591a2612b80a90d1e255c39b8029003203343448a0b16fe1dd43b886b315ba2dcc4b189b701ce0db48ab83c4936f0c0436e84ad165603cc37989b1a2a604324b1c06f00d600a400c80e5152204fc19c83710f9b447c51b468984ae02a434789570e6e01bc035802900321d943b4875d16de2b645038689151a039409f833906e2447c51946898052006434480e706da45a41e24689819a0c0436e84c1095a2be459380f3021a1f243e687a10f3a218446386f30d121ad424d8b5307de16c45b1495792c61d744b3468f8d1e247c87449478a7e155a4a1c6b70de524fe14d836f06061b4c15f491f80de01ac48f481180de01ac40881411309204606889468d1f02a439b82570dba1a3c0668937098212b4408877f0ed20bec5b9896715fa2cac079810d0f921f343d0879d10c2231c37986890d6a126c5ab83ef0b622d9a408cadd1022252a49bc06f00d600a400c80e701d60dec09f481186021b74037806d095a2b04079810d0f921f343d0879d10c2231c37986890932142c28c816713811a3e037806b02762614330c06b00de04ec3b489ac8153095c39b80a9102201bc035893f0a5624dc33089ef0d1e04fc4b7468f86ea25ba330c2570e6e02a4408893f0a56142c29289370cc224ec3479164927701bc035893182762612347c947067200a400c82a3223e03941be8a168cc31c14498913f12ae198436891030e6a26e419c837506e61a3a498c06f00d624ec09f893092770ce41b783731286447c49d49578e0a01b403580f10cc21b44881873506720dd41b980ab12021a3e88f89728cc31c1437383a30eaa18ec8ac82ff005200644d8837506de039c4be895705261ae4330868f133926c638286dd00de01ac09f87350d621bcc45e87a110c22634832899092af01ac037813b06de451a49bc3b10efe24dc0b8895c927f1c1437390a90eae0e241d483af075a24dc4ab893f12961dfc4ae495793de1dfc500493f81e20c0449f86cf0e6218a44a9877f1552297452a4953952a28fc0f68a16928f26141bd8a68927f1b744a3877f152a28fc49f8ac8928f1b745548a55169624fe14a81bb0d6a450249bc9c10efe275249ac61f0e75222e13d822c90231c148b689cb10221ac435a87310c3e2b244e8817112ad20464e5916d102226c449b48118e0a1b9c44589bd0ea614941d683a90712272c8b686dd05fe251c37988bd0f4220444db8935127e254c0dd80f7059d26de38286e70ea614948b6913f136d26f63a88556936f0bfc1d6838922da1b7437988bd0f42204416781bb147e05c44db4947852a2a544de89469117272c8b687050dce45643aa87570c76196432f850b0a4a276c180913f1362222c14a8a95137b05c44de49b193de05c44d849cba2da19bc3828719074645348ac9109139627844f289ec93971b9c8548525229a) (q (ReplayFast.packedGroup 6 0x1b9c21c8437084e00b40148abd08ba2b0423780f70f36142c48682f514d21b4c39a873106f218cc14d87a18aee1aba3cdcabd08ba2b0422f802d005210dc23786b70dba01bc03587a10f3616dc2e186d315922ae453483d905ea1bcc45f879910ba11fc066893088bb1adc38286e70dba12d425c85251572252c3ab89cb0f420c0417185a70b6e1bcc2558ac9117e11741ec879910ba11fc0668810932b03dc22f849a8f3b446c344425782d602a43bf879d04ad259e21c842700de01ac09f8731126b0df4319479d8e0a1b9c21b842f00de01ac016802900421e7436785cd0b6e173c57a8b5f08061e842928731164618a42c3857707de28bc49086af08de120c88a492180d6371c1018d7c8f3b1e7426684c1099e218649b91168f431c143738439085e27923cec439086e10bc213806d005a00ac01480210ab2170457a879d214a169c4e5479d969e1c143d0869b0d621b443698b1115120f643ce87cd8dce14943ab82e309551e76588806f00d62c8c22f87cd101e1e7442f847f019a44523e6c06f00d6413c51789a506fa04fa3d0c7050872109c39a87310c660df44d2479b8e0a1b9c3ab89cb05b6168435745598e0a176436384c3096e11bc3cd873084af1db43bf816b015210e42178427005a008400c8b7b0bae170426884c3096e17341f38afd0806198c5b38967162e2cac5ab86e10ab61b0422f83ef01e60f6424d901510c219c43d088850ae105ae0b582570ab2008421780a902d6095c4e886e50d8e175c2e08403005a10e401585cd0aca109c00c83e700da1f3433383ad038609440f2825d04ce18cc4908935216228843c18a16926b2ae43c18ae884af05ac05482570b9a26545b589a91269265605482570b9a05ac4d48935132926a621c842f00da1b9c1d190b713d21fc60e1826504a1095e0b580a904ae2484036806b04fa02ba12bc16b04ae109c21c83730c6600641b7802b036a0d7419c89a913b61fc459e8a89169e065c30785551fa91fc63be8a9f14f22cbc14a86b90fe1276e517877d144126a6054825702d60dd44d480a9061601b403583c7015e0e8c86f8916935310bc2e086e508720ef4132827d0cce42dc873499596f61dac59e482f85261ae4417495387420f1a404c1c304a105ae05485d304ae175440486d109be05ac1ba895304fe0c4488347f1832e20ba0b5c0a90ba605ac34090c113b505ae05485d50ba6202436889a90d2a137c18886d304ae1ac434b85c9067200ac00c875505c20ea43f88295132a0df40da81eb0502245c492912f02d61e04564819714d105ae0b5882f8dba0bd488e4809805a10e401580a90b9216f42b285d3105e0b641858809135120be05485d3105e0b9437389a904fe0f1a417c0a90ba6095c41789a906ea254a4f6c1eb136f0b841e34953a2d62692417c02d087200ac05485c90b7a1594404c8090f9b1c143aa87cd21ad202638291748f9b1c1421b842f1396448c3aa42bd875a197c0e1825a84af02a415e85d304ae1b4c41787cc8fe32ab454a8781153d1f364db82bc858f1a9439a42bd8152095c14d83050da60af40d381a30872109c319873a84af01bc85580a9087210dc217842700da00b401580290032095c3e683130d8e175c2e985cd07ca27b416387f1166e2a145548b0d15e22d2c40483d912a628ac1a081971f711fc63f8895310122b143b68b4493db1b1c37285c10ba61c14399879b08de127c4f2c757139627861d6866692a701ac138822907820e8c16347f18032109c01683e500de42ac21c802b0c6606d439989e50e0a1dac51b8b5715fa2ad45488b170682183c1ec90088f9b02a44a989d1061627843f88b3d0ed61f345bd47f193c202a44a989d1061600ac00c893513da0e8c1e08271036a1fc24f0c0a912a62744185802b00322dac49a83a3078209c43f889ef036927464e88b3716d61e0456849d1a18a27443be8ac48fe3254c03790ab015227844f789ed167a1dac3f88b7a93db02a421c842f126a27443be86e70e0a27b456249ef815210e42178b3716d61e0449a8ad10dce1c144f6c30b07461d541e0826513d316dc33349e193ca27843be878113d22b4418583c1074624d24f0c427087218cc5568a89169e28bc4f08b6a93d327944e8877d15522b44515826503da29524f2c427087218cc54f8a79166e2cbc51089e1832e0d043078fbc93a31dfc3c08b3692a701bc85580a9136e27444f0826904ea29644a9878121a52786054802b0032278417089e505a607ac2e481b493cb01ac89d49e1a29226da4cac995130a1e044d249db924a245c3c0890893a30c2c1d1827f078126de05489a904fe0f124d4c9d12139095e037806b027e095a49ad15d0efa1d9c5b9455990122b142ac8b44901343c485a8b72858f01b403581e5015a245c496876b1241095e3688257105e0b1a3f8cb6b218a0c2c3e6c3a3078209f4492479b8dce174c2e085cd0aca18cc35782db05ba1d54333825d04a115663b68b36858f02a44d285d3135a26543b589a084af1b4439a870522d505be33385b70c6505ae53c878114d102a612b879b0f0202a40b59167130905ae0b58257058e02a44e8879b0f0227bc3be8ad102de29a42ac913082df0ce417f86dd00d60a4c35c911f0de6285c45f86230f322024154818f045a09ec48440a984ae1e6c3b3877d02d60b1c054830d02de) (ReplayFast.packedGroup 6 0x26b639d8bb4935311c407547b1904e1ec23efc8a50fbd21be466886e9343424428249918166028a4c4c3cf087e01242c683e6930b030427a812a93031bac373853e92fb108c20f89738dd61b9c29a496b8d02199a4b3c23503f1258e105807692bb24b405c881c8fab22943ea495b831e08b249bc93700e9255e24480e692a71ca4109861920d201da4a5c6191287247c43a493b85420a7c01a4937a0d2186244ec87f113a1862498c5a70822100a405c03d101500a6014801b0882022a496c03900e524960de9048924300e403c90690c2d247e43f889c922b10fc045453d809e0fa229cc53d085614e2488c65d0cae10ea484c6e7075243d23abc6e70ead241637e86df0ebe19143a349018536037418382be865f0a7419748fb8b52074a427c84f083923de3a2885291e700f4477c07511cb115446bc7b1104e216a197c3a7065d20d61ba83c49057233444b482990561a22217c437085e43b41d185348fe312e429f474b87460c3c1e34325852a0c9237ac2d705a60592330c8d911ad149e276815502310c8e17183c6847702e408c4237901201d2010c06b0dea01b47a08de11bbe10e4037806b085e0c8c47780210cc223ec11d8237047e4014474916d02ce24b4334850b0a4e1d2c48a88d711b623644618829102a04ec3f888e501e60b3c18082fd124a174c47947f180de01b407d80dd02ca24041d383a1120a412c4844745919a20d2330c32311de01bc03687f0864701bc330402180da01bc860802112120e841e382d702c90086860806d1e8223a403781670a1637847ca8437085e008449685350722040c0b283a70756241447d8323063a08fc0f687451fce23dc46b837711b22404414904a90c31e9c039481d8232204683787a6901701cc1ee88098f62209c41e47f18756094417381648f6f210c45d87b68f37001c039479989d2046237ac06d015d19867ca806d02923d0207cc51f08b221e44658850805b015c03b9071011d0086037802d00560064010842f00da19840b38531075e059407c891702ea2392330c8ef02e6245a2acc8c31015117606886888557236440e42578dba1bd20b7c3ab04a105ae15580a902de05ac12b8437085e247c185827f078e0e8c1d085570a7e12d44c4425780d601b4054816f057a0aac12b85d302d6117428585590cc22ae457a8ae10ed20bec57e852515ca1cde07b890c8cc301bc03584cf126e04ec474455980de01ac33084cf126e04ec2ac466195722bd44e2876920e62bf22acc93710c226144b590730cc111762ab816a857b0a0405742ab815205bc2e982ab0fe22492155c0a902de0aac17d82f5057a247c13f83c506de25f215ec7f112110aae0b780a90556247c185827f078e0f141cf839d06e61562155c16b055612e4375825700de01ac49b813b130a198438285250eae26f44e542ab815205bc3f888e9015205ac0b782570ba6102426d87f100de01b4035891f027e04ec1be8369021e0aac3cd907302ca258c1d582bd0ed211748958a94857b1adc035806f0276033409f837b057a1cdc54842ab80d601bc09d80cd027e0dec48a88090ed20af44888901117e1adc3cc82aa901303dc035806f0276033409f837b0dba2af453486b705561e6443188bf20ca146415e47f1850243023cdc06b00de04ec066813f06f627044e389b90ed21adc15e873792ae0aaa2acc979130207b44b942bd8dba0af438286f30d621ad435b87310c3e2c1215ec6dd12862c5a12bc16b0aae05ac25684c10da202a40b7806d00d6095c3118559057a1a3c34180af11ee45bc47d4559815205bc0b584ad085e174c21b853f21ee156413f8281121224943b4892c8ab301b403580af124a24b43b489531211095e2138019005a10bc21c8021080217241f385d3086e01b439887050a7e16f412b86850cda0eac404425784fe09d40f2825708ba42c455c876915e9117650b8769145d095e3cd8afc82df05ac0b7825715a2117426184c516d625743b48b7320e605c44ea445d80de01ac22e813b08ba05bc0b5825715a20334586806f00d604fc49b837b09a22a145b582ef0d8a1cda22ec16f1341095e48f89a082df05ac0548439085e109c036825708ba130c36885590dce1c141d187350e621fc485b837302dd117605482570616247c22e83a3078e09f4474445d84ae02a422e85cd0ab3247c2ac89a48f3742c451b445d8152095c0b5891f08ba15663b289ac88bb10e4217806d1022198c3cd855910c2175c25b842f0872198c48f8999131226b422e89909023247c2e089a48f37134426785d888bb10bc01680210922101c213801907d6247c01484090bb21344073893f0f360fbc320845c8f3729445408b0912b6191406883d91ef91566132825488bb40541ec898c84af095c0b580a9087210bc213802d0042006422e89c120e62b743b28ad50bae170426184b70b9a2ae420083e5159a198c55e8ac115920fbc32083d92029117612b816b015210e421b842f084e01b4016802b0052008400c814508ba2b542eb85c1098612dc2e68ab908020f945668abd1582156456483ef15ba14fc1ec85192021117612b816b01521d9456e86e70e0a11742568ac1085e008401684c108022ae426286d10e621cd421c84270052006449d84830f36259c319837901c91e6e2db86290b0e15dc5668a170d5e0fbc490445d8e0a)))) (q (q (ReplayFast.packedGroup 6 0x41d2074c0ef003603a288ec4f70d5d44661d28882a22f17c440950858bee0864842511588f6202a884c7350e0a19a2882c155011d23463d787a70f2a1ecc468510388f60f7287fc7b521eb297403b50f18f1a437a876c585082a2292874c21f213d439e38c862ea1bf1e9c03c50d788220f9a869c40921a54356027859307d5434e82c83e28eb70ea4388875a8f43160c3d050c5875a1d5285bc413117142d620f842d0c6542c644787c0a15301342c2909ca14b41dc0fb509d89120faa84dc5f7210b19fc319507d8faa1072834c5670c6541962fb867d0c654176805905b8bf617e482cc481090e1aba82ac4e90239413e2718502907b20f4825c7b100e5412634185870c6540563688734a01710f434185850c654016023821701052dee0208b7a88d311a40654fe781720f2c2f6841d0faa04627eac0fd020200d27cac7b3011d3df63ea87b9011d3d063da808e9bc306040fb4ddf8b4e0ffa6e3c567082222926bec44b2109341625283fe8f2f17b40c08797109d32de2f6881697fb039c36b81a9060e43425b9cb7303ed2dfe436850296f7185c8508b2a96e71ffc4274b6f887e01240424af183122bc25b5c87f11192d9e37b89da96c708fc0fb4b5f8cda14e42cb849107f1234e27188d2968b1124031823501492d06274811a967b12143574b37807201e2599c619165f106c2824b2b88f60f82593c8a70c9d2c5e83784e9162e046246dc4e3102d1efe3df88da9647138c4094b1fa0de13a408e8b178022204a588c4e914012c3618c81fa961303040954b058bda204a57ec44715f3169c3334af58496028a578c57b0b421592554c44900c60292521c71107520cc24e3c1550a4e2716004808e932b104c20149318b4e100a492c063104d238e2248063013d23663d9809091a70f3440948d18122002c0fb4793807a1e4a40ec039103923361e58aa89197112c4e348c38dc6265245dc6e1124922e622290a4916f01ac84d48b58dc241222cec6e10b39167e370859e8b331b842cc459b8dc2166a1eec3cb07b90f861e583e087b70f2c1ed43df87960f7a24cc6e30931228637190648de31b7437846f38dba1bca24dc6e309351d2636f87488e9b1b7c3a647478dbe1d1a1fcc3cd07f10fce1e683f287ef0f341fb42a985260aa2156c29305590fd61e683f4910f0e2c8254883853a2712418c44d1485209e22389308f4b20c43d24805906220123fac8310fe91efe46187be80bb230c02e4797904e1e5a3ffc8270ffd1fa641387e88fb3209c3ec47bb904e1eea40bc8cd102d005646680148fc723343f140bd910602f23c7c8830f1d21a6441886890bf220c42f48459106211243fc8d311691e8e46987a290f3234c468484d91a6221a40fc8d3103d200646c8800909721fc471482590fe20923c8c8bb0f21210e45d88429027232c409478d91961e32424c8cb1141211e46588788d2722e43494819916e1a4a20ec84b0839205e424841c902b213420e4813908e1072167c819059d1f0640b82ce8f7f205416747bd90260b3a05ec7bf01791e963e080bc8f471ef405e405d8f4601723c7c7a500b900563c780148f2f1e5c00a47918f2200523c6c78d002924560358914920b0e6c4824ae98dce42da29ec3cf0a792b9637390a895c30bfc65b412d80de04b2094c06f025104be037812e826301bc098440787a2101a1ffc3d107fd0276036809c95bb01b482d40a580da02923a9c6e70ea52b6617d8bfc866f0a7419b4335853a0cd23adc6e70eb51d563738754825701bc095446f87a611ba044c06b0111022e035808a810701ac04143e5879e0f923acc6e70eb1032e15080ca857f0a6c15f4ad58dd241522d7c6e90b5d2b46361904e880b0f44202440187a210022b2c3d50ac90f8e1e783e287d70f3c1f543e9879e0fa21f3c3cf07cd063614f818c814701b4051409f80da027a043c06b010d0216035808489571bac2554acd8dba3412452c3cf20b121f6452887c903b02e440e8078958b111c21d4ac18f521ed255ec24321592ae612182ea914f21fc4534ab58af216243574ab18bda082c49046518e7e19423d4c8cd0f512ab602581b0955300f4108856f0f251ea63d48aa7841601d254fc853153b23343d48962952b428430b4a91881600f422b8a8d90a62a2652e8072950b1ca42824a81859e1a4c83e8812836f079c17541af836e00740d7446788ce13ea53cc15705d529d6007811c9287250c30d4a7181d604f2536c7950fad206e167883110351f4646687d094d323043774a658bc617842ae85ae94c31b1c3994a4380da13d40ae8a4294bb23343d44a59879e013c1f34a558e42402a4c2c06f1309294614e905c94932b1c56f876715ad21ce43988a51071290e0958023013d27de38787568fef27dc3fb4a3f8aa61412199c29d066528ee3948618916b22d43494a37823a003c0fd4a33808a04cc06080ec945f0c747374a2b804a06c2510c0270875285e2818a0f90de214a44bc897119a214a3e1c8cd0f85282e3d687df02f9281e06a87c591761f12500c0b902391f3e3e789f7919620ca432c8c310c927be0e1825286630a7419849e990b61f8641387e093cb10ec4edc5ff0bfa1aba4c8c06d1321217687f885c93ab159c15181b493a300c421d49c78ea214ea4e2c70b066127061ea86ae9047233441149bd8a8a14124dcc30b0781) (q (ReplayFast.packedGroup 6 0x1d625decbbd179e0cec5e34c25984e309419d8c28a5b302e401c8fe50239207672d881d1cdd4b5e01e8074a5ab214422c49c7a0de1ecc4e352d394ba214c22b513b807a44ea7f2c7d50f5a01e27d6c21304223eb27dacfe5041a3ed2968c04107b94b3e35c91e6919f0aac46752cd807a08dc1ee52cb886a10ac964c6e90dce198a963c0571d1d4b160328402a587297459b52c1809603923c9c3cb0f25149e8368526a57f0f942ca43fb89560fec26f52bd8bce204a95dc607102514860a284910a414ae60a28536a56f24b495ad0930a054ace94f840b23ab475442952b189d21412957c05707ed26864d0841ca55b424428451a182ba4684013809ea557015c1fa52a989d208ea953c8730a0d4a963ec8876a5470f744398502a543235c22c529f8816227a158c2b101c94a762f681faa53723dc1ee5299807a01ca94bc44f01414a562719242a1f70ab487d810c8c7317140d846318c62109431c52938a4a2b92948c4f50259072601a893b03920baa384c7070e1210ea8c4c04d081e4622947c39b0e8d4a3600b802503694a2e2718814a513102c22a52878d721bca942c70306490cce1ce8332a5070db41e1528180c61124050527f8dfa1d1a93ec3ad0cbe2ba293dc6590eb149e61bd8900a4ef48cc04852758bee18d2939c7050ead26f627189bca4d700ec1088074a4c319fc2278666a47f150c229523788123a7c91f8e9d1d1649ac9308001006e01040218e551cf6085c45b808b014e48dc71f52619d16498441b885524e31154936c54f1d4d49868818e550aa201141ef856708aa21443d992611d46087c0439065014e49b47525261a206395402283cb0bda423c4098e7b09d2085c9308e68a4df085c045526da3ca38fa935ce9f0812389c934c03d24cf2a3444f52658a9e19d4229526388de44d2930c1330115497e2f287190c694976428889e916f011c45b525b830606fc0fb4b6b96d622ea92cc2a903ae495e457880ca3b34764584524fa49e15ca92ac4350c65494e11a9074a4a3075c829924f909a1fb2926c7190a092cf62468b3ca49713d4924c1331611491e46b889ea48b13a42815243883a424428052418dca176a89ac6390c661c1c89a523f882a3a6a91ec1e504320a3a878c203030243c291dc58520c9468622691a0a47308d40515237826639a491ac89f02923e567ca8850a4671eec42d523189d248be4098850a45b02e427487969e8302e47a0489f8aa211523f4c7e9113d48ae4288452a453220c09852278b2608641f5905b0c6548964218854a447283c284522191ae01d290fc4e9102d48760a8809293cb0f444f247f780861fdc847521b89ea05b290cc4e1025d485e2fb8668a42b1eec427498582ba26125fec04917f947de36b91f6964f2c9c40a5213a0fa0472908c0a72009483e1988713087548362b387190c6d482e3858332a41307541445207957248160b0809ea407011421f9186a40314fc25a853aa3ff13cc21d51fd808615bc1f051fb80ae023a8fcc4a908012ff60608a3317fa24528fbc1a921a1461e20a9186a38312248e051f588f6413c8e6c4e3239947ce28e84910801279622389e4a3e317b40fb5153825e454c09551ef88f6440c439904ea3db1c848f5c5530a1147a63d991e4a3cf0bd437851e5847e41d28f1c2e704a547862098930a3bf018c85bc3d1216d477605c9194a3b71c441d48754a3b30e9c09751d7847e421c5b151d58e8a440e0209102a3a7087c043517182a2151c8b8457d89f213dc2be51d1887e0f3c03580a72343057427a809f014610ec0118247234204c22bec57d0b1e1aba57ac0a715e9473e437904ea39b424420e51cba09e459c8e4c7bb10ed471e11f91c596c641ac83a51c3817246128e0c40f07c93d061e68057029200547a051bf8396158c0c651bd89c2204a8ddc4e7064946e627491950a8e41bc5bf51b7829625728dac7b112592ae604f8ab9014146ce18382bea3630e9419851af87b22b2a8d6c0a5235705840b182ea95730eac55c51a988e2413e2a3904ea34f051429f51a5818204ba8d1c43b025e46863898330a33f151c8cec4e30a39466e1f283e70af241620d0c1a1006946662c6853ca32f052c276895ca32b052c2768118a32717c40fb508580be01841754a79887a42120adc15b14f1464636686f921a1463e098918d948614fa8c5c04d231310f48c3c48907c9461627481491efa04628c1d0f30fd6076a8c0c9db1af945fe33485b10cd945f6088810f05d545ee2f6820b03f641dc03b5177903621aa8bad06b01252b161e88ac4a2e705140475171a2ce05dc8b7c7df0f7145b63d99166a2d7019c17551698292023a8b3c151011d45963418632a2c7127c237515d80ae05248adc08f22b341c40395157816a04c28aac23f012535f60378d7ca2a70e9c44150858b26421289dd13b00e524c62238930a2a31614452514f8b4e17728a6c441044a011c0454ac58bee2b128a4c809165510162d58404a22b0f2c88a514782aa024a8a2c39f078144fe03a913b90120f7a89cc7b514ba01d289bc5fb226b17e4357513387ee08d42cb8666a2631c64280512f84062d8e2f8818116c544ae2b383dea253205c43d5127879e10f421d51258be2205a4abc04d12ad2ab621e8aaca24717dc223867d15f1448601781b0955b164c52c47b7955a0afa077c3f70f6e) (ReplayFast.packedGroup 6 0xa5c01e93ca93c3278433153cb8f1a1e9c94c53c5807a0a64149892d08f64f1299cc04b2671452601e914912594f2633b854f08b14f1e14b8293007606729e2ca070f55202e1e5880aa78710fc45b53c185320a4c23d80d4a77f15442814915809224529c2c795270947568ea889ea77b23dc22953bb844e021a9dcc4e3256d46d68da88769013202459b53b78f66455287ad35f21ea214a9dac853113d4ece3028812a76304f45b753af888a10ea9d6c40b0ff94eae22a93a9996e214a9d3c0d900694e96826828ea747014485b53a1894a104c6ef539180c647829c1c4e30a0927061e989c0a6eb089431b5373814e4a5a9b6c83710aa11524c4c41513114d160998984a427018c98a52098ce6115a8f3c23524114276026909ca2db112c98e511ba2da214288cc58507cd43562389067887a103c7e0c58507c53c1e21e90d496af152c22a4b5382a2151c2719344969f04b409880c1028519ae022808a86cf0d9c88c449781e6479c24b849c8ccb19ac216866496974e5c88d92ce959311040454aa3863a17c49094a7d818204a21c1c75912120e8c1c14a698d861a22526c6c306821a3a513c513260d27ee36c80e12365266606e936c923706fc32188b491ab1ad43f7c2ff0de11a3e0cb82a884eb0bfc12b402b94d22352010c021015205ac5a9802b04ea2d5a015c021015200ac18583a3078e0084054802b04fa246a015c02102d62d4c0548ac90ef21dd401542758ebe1d74015cb4b0ba62d3a010c0210056289c037806b04ea085409f899884eb00ac513806b0d1e0ce411887ef15924e4453e9191169e27ec551833f16a6188c13a8a4d04c2246a4fdc06f26e509d619c802b144e09d44fd82ff0c0610e4213806f00da2d2c317938304ae2a8c462831d115a4dd479947ef80561fbc513468f8056289c3478ac90fdf09dc48d468f8fde0e2c1c8868e8fdf00ac513806b0fde29f44cc83771e0e3f0401d818120cd4e163d780748fdf0bbc1dd882d0fde00ac513891b04e609844fd8a4d0376076a015c1ff0872109c01586330d060082806c3bb0d724e12015c1ff00d600ac00c93a3274206d40d893a51e4e081c010900d123626641338361149a07b455153a5805600640ff81b5036201ac105820900423c1c9d28b5306f626629d2c61116960a0448d53a38406081479353a180d63f7c1058ef4a7230cec9c8539f915a19e29cec6b30de14e6e0dd81d6a7331afc344468f95461a3c5ab53978d720aa29cac30327271b4c868539186922a8c9c18b52a71f0c74713538d9e4e081477a538b8e020c929c4c3ad0eb14e1e1d28668a1bb1b1c86e5385a296479a9c1c06f06ce42aa916c03f245929d684c906f03f207d420d8a74a2eb45d45b1506780ea419c0ce538189d204644088076a6ff1c0c3a4537d860a1b5c0d382c0a6f7159c89d537987420f0a9bbc309057d4dd611f867884eb10e4213806b060a068c114823121a209d436b86d30c5d4dce1e4833505a61a5c86853718db2038c89e536f912e18629b6c06f00d605029b5c00d0121245e48c891700694d169a2851ca6d31eec440536786e20f129b2c409266d4d8e15781e703594d8609990a6a6b7011c9ad535f8aa2116291cc4e9063a4cec0079238a6bb10cc336535b8442022a9acc65f0d094d5e224806311c610040a284910a394d5617381eaa6a70c1c15d465380c6216432988a708361932682c4451a094d4600d812ea3d347a4428534f8496029c9404b1f863a17c458f534d941e14129a5c43300694d261259280a45f48bc229414d80a6053404753478d9a240294bc24b252d40267868207201128ae00b8a2a9153193c3ff88a8a68b22043dd808ea687080c8979077166d4d0652e855510a6116299fc03b0833080c03a4417882e004420c933b063a1f5c99ec79503f54cee18e811ca6730ad40d6533780c624c299ac1351309164684980768aff16442bf86aea667113404f5331a54224b2329c44910b2214445388470a3e146c0a28491014a101c11a85970ca54cbe2a18458a4ab108c92a532da20623dc9324395852a0e5440d532b837a16762ad859ca6530dcc39d496b889e092c4b553278ce611624e8c06f09f20cac4e853258b0e11041129064a267015c3d9883f22660242991c5ed04120c7420e88150faa1e5408e800f2539423e021908f10761e5448f856f030208142f6908d253a186c15183190e320e12990c441044e022298fc54709c62a1291cd06f2132046c0fa8145247147ce27188470f66151c8b3815100a247ca98ec83f0f66015c955808f09224ae292dd25b11694c6e4398500a633161c31853178a0a412c43b52b5a56a01e298ac3d1081e22e2989c81100e54c46031930f87a222e2986d04d05d64c2e1df8286a6134ad403b4a5988222962983c0f7114110160338404a2d701948b55305887e0f92981c3af02614c061888112a5ff271c3d352fd8e7e193297dc8c90de526e613e89b8a5f301241f552f783ca06ba97ac02f003a03aa979c1d725e3450c379422f80fa08ba977c28307894bb61d092e291cb239403952eb8ab62a028d3c73d234d4ba603184490801377e2238ddea5cf09f41e252e584fa178a971c30d078527464e8812ea5c309dc1e252df809603ac01781b2862f0f1418b52dd841a01e296dcb9117260f645cb4c298da21cc25e3c52b075e))) (q (ReplayFast.packedGroup 6 0x384e2718b269c1b4cbc46d88529bd305fc0d84127874e049c0b44ddb8bee43ba6ecc5531ba70edc0bd41ab848e028c1d0828a834306ac0d04dd1835e24fc1474dcf803644820f1c1e3056606ba6dcc143178a04fa6d7d09300f1367e02f92049b27057456e8d91804604c26c7c423086a18d255cc0611571363637486eb00c6101a69dc03d063a4cf403c4d2f8406081c7df4af989d2138c73847cfa2061f3c95448b98a86153c76548099012440a458d22108ad0416295853109b102fe02f8161094e02fc0878104911306048c94811883e4fa2402ce5b1cde477475f47f389da204a348cebf1d861a2e27191168ae71a0c98c434f83c632f2166c4e909c63e92165c4ed0296046a164c50907b21152162c2a1053a04ba04bc09f02ae2ae202ec05d1172364c45c805d012e363c10c8d8d043a36440ff8603059a0b1414c82cb05921a2c3488295052e0a4c01e83cb00ea4f1c3d787a714ba1e54412878d10a607d49f3857304820f6422a8457100a22c433c87770f060d3a3c7c40b08ad15ce01e80750f5620dc3d787e7259a0f84205878f0fe622240ed81990ae5200e2f2881280bb025c0ff88b9059a0a6416582c9052a0a5c01e83cb00ea1ebc3d38a5d0f2a1e344298af91b5e087469d881127c207d46dc8241253e01744014af9812e07fc01e807514ba214c57c8d2f1ba6373c94f803d07960a5c14c87a70f1a1ebc3ca809703fe22e416682cb05920a5402e880327c209040fa4d2f95f2025c0ff803d00ea0f2c14b82990f4e1e340288a5d10a61eb48488847043234ec6ac8d2f1c263834125844f0cfe17dc56e866909c6151c0a2873d0a3d3566226815d013e09840524d2f9a5e35649e3905516ad2be604b81ff007a01d452e88530f5e1e5414a8297043a374c6cf929f03f607d49f3866f1ba2179411a8ddb08922be26e6c023013d3726060813500960ad40764d3589f2447204bc0971a6936be4088dae9b87108c21a86369b3f4f146cf81352532261452e8dd910a64cba68ed0911379025e45c80971a3936ce950807299b7007c01981ac812f1a0c04b4cbd855e06ba5e2c0c102612e8620f842d0c6d2a4636b90d086a71bac08182ea85230e04091838682031ba492040978522025c16282cb0d161a4414a86030202063c2c381e50c620a241238883174e2e845e2924f21710a4604b81010b0e48f40f2863106de06ba080c291012e2a44125844f0bee4b2494b86690512028c08083af2099025e04b8cbd0b0e18c438c8cdb06a53366181937886a70a54149803d00e61ebc3ca882519b20d4c6f44cdb8b0e18c40f281af0da6092c22785f7221132f604b803d197a336c103807527f21ebc9f18dcc99b70a5414b803d1bd2370c2f8820327c933669f08d3a997b0f2c12590770bee49842d485a7089e092c33492c9012e0ebc0a28291052a0a4c01e8db300e605740ab87ad05d641343ef828707620c3c181817b1212336c66c8cbd0efa4fea04bc0971b92161c0f28631035e0dbc14350ef8b4e49826e4cdc915230f2c9e58051007a01cc3d787951522358a6e4c0970796113c2fb9261259219a42d385a91b9241de9e78adc9b930a440a283af1b66055c9864db385320a5401e80730f4e29748378853022e36e494f8db2812f0ce411a82470496025c13582671b92063c2c38631035e2ba41bd8363058a0b2c164829518c2319c60b8c5303ae1db487783ba9b9300f483b80730f5e1e54548cdc9007a01cc5488a5d10a642dc9ff4dc99b92080c9f353ff9ad6356433a932e952335ac6a48675152141de14a82971b9a080c83b9298a70b21642294e13807a3a7c7098207270a4f829fec3bf051d4fee1038ea6a0ef41dc0fa4353840e0d4a9fcc03d00e61ebc4128295052608349e3835327ef159c9fac7190c614fce15a81aea7e319d494c93ef91ae4d7a9f6c853253d43ee17990faa1e300ec878519b882a466a24bc6b9092d0e0e4e58382a2eb08fc8ba4bfd97fa4be28e8c44d23a14f0602093c096970bd45a5533b89d24cea9cec7712739105e0098416a7d71ad4379523d8d0648f2941c303250549861259260a093086482440bd853202f23d2c2990f491e8e14c87a29657010459553bb88824eea9cbc2f5272d4dfe1cb937ea30f01348c3528785ea4a1a942c3972509458e278916295eb113c57a51c1809a470254aca9507bd4dc61b69370a72b0dbc9ca530580924c1297cc43f25f149e6369927895e317f457853e9885a18d29f3c295052e451e2f881fa823f451c836811e8f6f1edc0d753e18be24f829f2c07520ee07ea47bc8f707bd4cf63d785f126794f8e2f8879527c14f1e01e820d278e01d29f0c295052e081c0fd53df873e4b8a9eec0fb02d945962b39164a7b70c0c1e353d98f2a4a729e3c7af0fce4f1a324c3cb09c64a642a381510f4e1ecc42388130126192428f53d78be24f4a9eac7a7108e147a9e9c4e30796213c3d89298a79b191428f40f989c6150c31f864901f141561ec904e917341546b183cb1aa24f3494c85511a921e9c52e87b127960f443d9885300a211549af8409117235642718151109e18fc04953d184062dca158c11105614f3e02893caa0ab0f2c9e593cf00a2015c6a483d1088e4a6445c87a723e63562408d299102241529e7c409253229749da8d50a0ab0a6414a9054a79b0f2c02b93cb8532) (q (ReplayFast.packedGroup 6 0x2b0403880ab007a0f2c46687a9041651ec3c98075116223cc3d387b10cde18142a0884f09c22f2c0f28289042a016a5e5c5411d0e152c741844b27424c7473f4ac1807a08d45e594291c8a3ad402b8ac10121521639183b706a950a611a803d290a1ea63d486771c992f2e03880ab082650a476288cd1d022f2c1058baa9797097c10a94a3179550a6209823500e202ac01e9429290b082ca425429919a08d471d8e4d03ca19dc2aa8bd908b61a0413188591c962eac453942928b6391c2cb8d04a9470edc74f54a19d8a102c75e549f8ce63b42a4cc6e50b2a1762a36c68b21bd0d3e10a834ea5e70bfc97954298e7e19c42f381ff007a1524a14885310b21d14453884b07be194430982350f120ec4142544b914e216490454478ade511aa14c54908a536fea368b369b7b36f46df82ea9a3b34743d6540b8e4250a29a0c0750cee4d029ffc5950bbd4ece39085e7079615142718b23248622541ec925b8bce19c430a516d8dce19926b7c4e30a010d8e1b1812e9ad719dc76845178cee512a02dc03d00ea1ebc48f93ff03ca297442987a70f26159c96683cb0a2e3b146b78d6b116251ec9d98ed109c2453c75e805b22da3b2a28bc1e500ea1e9c41f87b30f5e1e5448f856729323a7c2f687230c3219c4761914f1d6a47ec95792ab1026496c07b8517281622429ffc66f11623b149ff8e9ea93b138c75048099012396aa4dc3b106a924de76185ed0ce224daa4cc6771161506e2b7941b0ff924de3918936a29f104c8a754978ff207daa14c6712851525610a93f2a927214c415948ea92345ac987548f8bce19cc30c548d8bce19cc30b46558e7a1952a45cec3291308fc468c8d100e934d669a8130a90f0144987548580ea1ebc3d387950f66521294dd29b08ad5216a2f8090a7674ecc22b54838b161b4c0d74a75863a29d486f46558b2e1952a40c063080128fe3908a3ea8ff11ec7305121856a4482a3ec6f70572122c36d547b8ce622c2a3cc23d04722a02a3bc43508de276aa3ac4250cd14e0e2a39382a8e70c7453a547189ea364a709ce131d2151be05980a090330e741ae8882817b02f440c546d8f5620dc595546b82b62aa2989d313232951a61ea81890069519e14d80ea9c27384c01e83cb28ce10242058e8f1d2a018c2248403261e4e442cb8e931d2e143e10585e70ce601d43d787a714ba229c95e88530c9a143c22c52bb8c7a146a286d3ef00e513ae95d850488c31b3c2ca405b8ce600f41e5879300ea4b34479856d0ad218143d38813107e1184275850d10fe0fd41f9888d00b6166aa33ce1328ce50e474a54678f523a52a32c30305d51ea601e84570f52214aa31c5670f2551862a588f2a8bf002c8f8545d8df21782a29d453254a4aa2a2dc5e70c9d50163399404a8b3440c4399452a8af12440a2919ca8ab138465b545389d2514623d8502a89f124429f544d912e114aa25c54f08b526562248994a8931be417553bda77a440a709ce131d21511e1ef90a1a142186a960c30d0225493e09c82b5249e00bc96054458bce205a840c869260d11e623c84732101510e9a28e6ea883002c94e53e39d7e39bc9f18804a7cb0e8c3ac40c38906030a709ce1327ca3892a12c6730bce15bc1028a94a7cb3a54a1283cb1d2e19cc2f394411d2648fc42887f31cce48fc42987450ffa39e44378d371a7247bc98f8e5327ca3a2aa20c67307961544229885310a21d14a0f91031cce4d1472953ff8bda4ffaa1fc8a12202496aa12d391284a3a52a1ed10308f64ab441c54259d1e5094a1c878ea877127c35754258796214c2f6942511b63a4aa12c3cb196e13848ea84e91ca6509473354398cee3a62a1bc14b09da147aa1ac5ad080d50ce18e82ca8187030c8b1543189c632da435c39510d550ae2cb942aa85f104c200542d8ace2a52a15c4a5080d50a62f38618a84f2d140bd542582ba49228d2c1332349438e85e90e2a0a7414c45a90bd11091fde3fb9406a84713b48949204a8430ddc0d9541f89d24af28f1c2e323c550762719322a83720ec48f861ca80b15bca02541985360a7c0d9541780061e62a0ac1390105504e3e88798935302d44d4541193b619a2a07c31903f9503609a812ea81721a4450540981f60baa093c0fd024d501e2f682051bc150162f38a94a80713a499143db88e20f6a5a2c1451689500601781ac9b1b11246c64dcd889a05746e68130a7ff1c8c30c4e139c263a423f4c7e90c354fee2a99030a7f3003c06a53e5826603040238221056a4d6c04180e508460444924809527c94fa62ab8c30a7cb0304023806d0842108c01a9249030e056a8e6d1cd263d4f8e276907ca7c3234c436931ea79f16a42f053cb8bda4f1e46993c589c6151c23d8b7e9c27384c2058e8ea67b13a49af930da57a2142927c221267106de0ef81b6a4834d7c910cb1710a142b62f38ffea0ab16a48564e1380c6415485b8e131ff548160a584ed0a393ffe276907d23b9252e98f87291295384e224840900c6100c2cb840109224cdc7fe8e130ce23ffa709c3cb0bda3ff47fc9205014a08d470952059ff20514877481f903e1ef28c9c0c10266039a890c0c1026a4b0288bc41d2122442623d904ea1df138c20e887d0a8e147283bc4f517894156224840900c6100c2cb93371d2a3a5c33990b71d26152c99786530e7e3a627dfc85926bd) (ReplayFast.packedGroup 6 0x5362190ceab064236faa73c31902ba36e44c251eb8a8e34ee0a5851e8643010c7168321079a17c410180790f5e1e9c3ca8813297e1384274831929ba39ba190ce2d1d3e45dc3d787a70f2a08341e6863b0d2217c469d94bf102639bc18c84e1064136fe7558b7b00863b0472d8e2d08f6539c10e8203166e36fc3d685670d0642443188ec50e3247aaa73ce2d1cb63a7c0a182a722ee1eac3d687c52122035482780b501723afc73784f502ba04aa8f3c1810fce1e540cc91e71111538e27185f1079a533c5b98719046a538aa72c15d20ed538e40880a096f72dec74054e18e52533aa6ec0c12819510e18e94be96f73aac2b78b7b29ba029c02294151d3e083c2f383cd0e52186ca6788951d7e2c7ca2154df89d228faa6ec56f0086179c1f68e2d0422016c03a87af123e185c33894a0a9b7536c74d54b18e4652c2a6dd4031cd52dee5bd8eaaa4b71c8492d4b7b9d02396c2b785e7040a536c5bd49219242536e3388ec4a9b313a4a6bd07d255153561078f02a9a70bfc0eb54d18e521422a67c68b10da4e0aa66c6d30585532e104894a8f7f0ed43df54c98e523a7aa63cb5708124d5a989c13316dd220644091dca61b13a420b9322a47f0f34339930d247d1fce276814b262601cc00887a714ba211c3f988530a3e4b7631e932ea2ef00ec96e42a5854a45da9e8c5f103024f42440d2050fb22202454c5f111522222a62c20504163baaa61ca13032a28a2a60c12f063252fe0c09146a97b084c1088fb8a9770a9c0ce53fd843a4ff2a0ac21b282936ae03682470391045e53681169b5336ac6d482ea9b3f11346cf540580865012a12c04328490e1e3e8887b0a3d0a461c3829102750b1e34d82c6a97303cc48654b795224e4c31846ff8dfe4a7aa5ac2031fa54ffe37286e90d2a1a849ff4fcd84163f32a59c195105d2dde34f8b76a5434a8403a53efa7de01e27dec20b1f79046e08b811b001e106c0fd54b1876e0d42a57d21b025d52b61bb80ea9f7b081c7de49c5829227143cc54ab86b604c2a54c8430ff5374610c8dd0a94f07240e682eaa853081ca1445ada22a16b26e8c68303ca161c6e88572a94b0a1c448c2d5112116b62d692691cb551ee2a78e6286c706bc6e7925506c549c626885e29757081c74f4b67840e3a8a448c2d304b516b6a3d868316ce0174938803d00e202ac9348d5500ea4b3489d87af0f4e1eb42b387950f6620fc848889104323a042b5912f1d8617dca53814d1d6a015c95585ad22ce5292448c5670c622eac5d8871908264e0c75a92af255647ec83a88911235529e8a7825d15f952962fa8478a9471b1c39a4d3b830234eaa45c21d0c621cbc89a4daf807a36bca424b67a4e22d9c72254898a9e1c9416454858e4a26f2479c5f111e551ee02d92691d81519e2a78ecea8cb1c942845271840e49c2931d25524c5518e0a48798a87f220c3184fcd84063f329fac58729294c1e9fa82c8a4e34c1c74f803d00e629744299270a60f4c1c0f2937b29294c1e9349306a853080c73d4fbd84063ef2a08c5cd0c614c1e1018e80a48f1a0c85a513f81861aba880c15123f542068808a269123420444847bd874619a2122c2450f792f16150946696cf00f49238074961304d45844abd8dd21b942f048f3807a522240ec29b053e06b2404c44d02ba027a3dec24905d51e4e88a8f668dff235c94c423780be0e8411b4605a0ea190c95745ad80ae4abc95591e5029a459ca1f456d82921bfa28bc553287913be8268288846f040411b4477877e0a32190c15d178908de0d98163853651920b0c06303ba16b455e405b8a2e082c40485170416058474081e500b63afc01e93071d3e01e43d69091263d058601e82370ff9016e105851700b600f422688cd1d0207943028161014a23cc3c980750546159c3d78a2b104a085474f94851d89058628b805b0416233474081e51aa235546a98d57007a05140b0816302ba39bc03c87af0f4e1eac3ca906f0f8a20dc1ef83dd0ace15b42b486ff1d3e08541a79495035e0bac72d881d054606e405c847709de045c069887f0642042408587bc91e7009400b803d0366159c89f460580b6145c10588cd1d02181411a85ed03ca00f43c980750ace1ebc3ca81f906322024a4a90771d3e29d47374605848608d46a98d57007a05748d58e6f14ea01e474f87ab069e20dc8954517807a082c466807514ba214c28b860503ca3a22302c05b11e6233410587930ace00f403a8a5d10a6145ca088e89089e092ca1480a5002e506402880230d0204043d3883f259a11c41e588b10c0a3af440983f707ea13842cb849112d6176c2378b66a8535044466820b0f26159c01e807514ba214c28b8b571d121e9c83787af0f2a35b41258ac10d020404a148ecb028a057473b86ff1d4d50a61a791ab1d955046105803d00ea2974429851728f63b42983d463292941560ae8e6897971d4406194109583018482a48f38416016c9c8803d00ea29744298b570a2e51ec8ef90448dff0c7494e800f022d016e01e83cb00b639146aa8d510bda082c3c992cd00ea15b42b487af0f4e247c3d9883f11e63ad402b907523f64abc955881322ce117c983886710c6223c43f891b0dfe1862479c05b1c8a00f403880ab15822334740820b0f26159c2f681e529161a042d38289051a19942ed82150f530e8c18783c280b7))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c19080d7014e179c339909922561f9472b8b6f213e081410d8e55027a252c8e88e5c8fcb035c1a785e7064219cc84c90ad2256102405387e50436427c2a88205113204dc41893e891330f346a847e5814e0f3428b8b6f213e229409e81ff0ace4744a46889511321f9401f8181033a0a9c3458ea08a2f19cc2f383cd29b63a6c1028517089a20c427a8966a15b035c190834f213219cc2f380a7225642b45b7820522ee3aca856c673014e0f348f3821b026e427c85685512455479e053813d23ce427c8e881ff236a3a84271923ea36b19cc2a891b4a3cf19cc74d8551040a46d6394949308a544ae0538e7d16de427c0ff821b027a39ec8e8894b1d0542662059099284a394284cc40b0ce635526d2cb6f0112087c757481d9ce639a410f8683054e08048f3434f81ae029c45b8423083e4f0c90890a306420d3c1e68e571cbe102c2f386730aa2114c429885111b620fca0f8e5d1c9e2074404849100a20fd21a7c0d7014e22dc211841f24224f0c8518321079a0d3c2058eaf12ce354673590ad09d221b451f8eb292cf19cc2f881371d361ca41048517291e05746e6889501460c6484c8966869f035c053832121464f0c1a78eaf265a3b3a1a7c0d7014e0c8410b88b7008e0794210841f278648441e685e70ce6354409e855108a6214c4288745215a0d3c6cf8da4a15b507c735434f808244ac5158dcf069e028404f8dab028a1f3c6964da58ce60f342a8845310a62be4a224d51814e4f0c90881371aa23a6c6aac5512779354605388b70846107c9e182172422011c1048d51101205746e6881d00a2028c18c8491046a07e4a5483f49aa3082428b8d51008250b26a8c1e5145606c4050817f046a07dc3ca85512709145e4a58eac8643145c06b80a7079a35441908b6f213e087c10d8e9f027a474476094e11d7d354628b83d715613496238841526090c861908fc495630c8474045179cb6145c2b380d7014e22dc211841f2786484485183cd1a4a406c2f38ab1203e496c44a9099257a13a47cc813702ba373474f80a3063208244b34d25814e428c7608b2b1076247c92d8ec495630f3480c8d25299e04dca64481d826e05748c68dcc8a2f035c10b804703ca2074053921121460f3451585171f0a36947c18721299e2ac47c0451787da035c05381e5008e01b410b8dcf145651a431d88b7083e028456a81b1030e027c40e83cd0a2e10242ef86e50df246ac0ad85f127c534961e6901b203242b47cc451781ae029c9e190a31d823aac76287210a2d2ac64049207069e04f249bc93f050d035e69280d71c591c7e0ae871b8a7615a6256853e8577057405240d79a4a0aec8da950e817702ec2b395011d8902ee72d803d03ca18ec76280d71d3e085402d8d511aaa00f40d782a301762a9a06bc213126d02ee3d587c50f5e1e5448f86710bce00f41058b5b15621c7c38d83d90ad2035c06a81090216003c05d947903ed46d672d847b255a3b0476287210aa646d428452ad9cb608642b98719125a3b143d685532559543e15d8d251d56355c6a9950f1d82396c01c8aa70f5e247c105940b1d8954063388ab09a4b544ca808d24a40f113490355138dfe3492a88c0c922c5349669282bb1c52346c68b804f0b1a543c71886732a2210241f484711c6a154439085092122215c9af55119a2e38a468d950f1c621634027841507d211c471a855124ca1c849114d259a4a0aeaa86c55126613496a868d251cae348ca878e5f0ce6082c87a550f84324172a86c92d14ba214c5bd9507125a542e52e88532a132dec2a893271d9d541e0f282190b0e06bc14d86830202417475954d98b1a10542f142bb8576536474086ff1c45536615d83d706425364a8082baaa0b5094718550396f63c9aa80c40b29ff475470f54d98dfe0aee15d8e811c46394401c807314ba214c5bd8e88a0bb41747e05177a4ca225ca055135882a17727dfc0b921e135c6827868b10d90e1e0a591dd09da0e1a15dd4d922ee3efc6b88d1b1a2e53bc2a88e1f1a2e346c1f6863b0286389c153843d082a16143418fc1057612042438c51226a4fbe26185e304e62e2a6b8c03b00e629744298b7b27de10f42c286831f8212046b88d6d29154fbe01d807314ba214c0a1889f081200ec0398a5d10a62dec3d69091087a0fb431d85850d063f0415d942908e24fbc22894ff1a4a348c284905b21cd53fe23894ff09863a9c1538c50a9ff1a0c2f185d903c216bc2fc94fd8c5e1c6428442bba3220b0c15d83050bb61a6416a85aea9ef152c3f94fbfa9ee38c410286731f7e247ca058e34a9f7247c7df54f7a9ee53e6108867321e953de72f94f58aa24cc4a79c6751d9d53b652e885316f63b3a8bbd4d922ee355c6a994ed29de3b02a78c319026153be21e85850d063f04240948aa2ef38b41e6863b1d3e08348bb87af0f4e1e5434885f11b2346f46c84fc1887a10547e04d91889a52fc4448319063a08d4737815d1b2153b67168e5b079a084459b87a7257a138472d8e2d04222cdc3d787950f4e179c59194eb89d23afc737844d02ba53a60c09407253a08d418c8d919b220292a6cceab1cae38a4a21c92d14ba214c6dfceb316f7155433a845886432dec7558dbf0641474e22091d2a78f0804a214dbf814e0f347608441043e17c40438017008a396c9e38ebf089a202404f8e6f028a) (ReplayFast.packedGroup 6 0x18c22483d100da1044a4084030922168c2d58d911cde03045584da59d7e179c9e98eaa8f633a7c8ef8ebf0426179c98f886d10ee2c8c3d8800700f12ac655880349b23151c0a59423240a0044a09887a999f0304195940c97f34c7c394820f12852ac61f9818c8d232ac447140bb80b21a4433980bb1cb2543471540bb8176018c98a8bf89993001ca0f4bf98d2202ec03184490ce6103c201859717f239742a5932f0ca61cfc7314bf9881e2fe47178b458a96138c99380630892100c2cb9481092219cc42c8851114e211ca2d8b450a392fe6339892d14ba214c5b3cb7b265e3b2a558c26f155126564298551264d1a4605d80591d6a104422480630806165c34893151d7d1a463488ec490931b5c357469189c6179c338873f147e1934424886c8a1f151c81e40bb817619cc02c850f1c52395c754892d14ba214c99791df1d59143e1e586911cb2387c2248063007a016c2049481080612942cb850f1cb91a463488e2b125a2974490c85316f63af2348c6911242018c33985e708ae2164453899523be165c71792fd1c692486339840923be38bc2a5932f23be38bc03184490806165c329873f1c691a46339892d14ba214c9978b7b23be3b2a05dc0bb0bce396c7168eab1d0208442b789208a2f081430b40bb9c5a3aac05d8e5a854b424c2844239923e2d9c30d405980b20f3411c80a7008a50548e982a5213e4c4c0ff86910a2e122498284090aa219cc1e691b508a639a444cd41f10a11a4674f8ec1280639ba152c23900b21a4402280a723a650541e682a51d5e3a8c205851703fe020c0998e73163e21449328ece8a2f011405391d30be2505475185171ce613a418e884f15461ffc00791468a2f011405391d30be24d1406081331d8e4014853928b1d0a108c3ca94c0854b01140539415079a0a9420594db0a2e39f43f2c13324210a963398045014e50542a8845310a2507c1528e690d164d1475046918472016402280a723a650541e68ab11d3e3b049089403026639ba11cc05904721a4420487e511322fe44b385850b1a3a1410194ed00ed2fe610580770f5e247ca468b678ace259a44cd18b12ce38c42c68e23040a19cc2f389670ace53ec30b47e5881238b402687e51d8210f488c47e58416179c1e689670ace1634740803b00f21ebc3d3891f257a234c30d84e91d7e1ca473793351d3d1a4611c80590d221f9444c881d113e214c52e807700e600ec74283f316cd226654f92088fcb01341e6806d1a36345c2a887e51c6210f42c2868307d611c4242848d0be244dc3178719299e490c71784e1089a449a3f2c5510ce6114c4298ccf054a389a348ce2d1aa6355c11c8059079a3544740803b0d223b0444c94291d3e17c403c946d0f5e1e9c75f87951b211a4601d83cd0bce084403c87af0f4e1e5495e88d309c253aa11cc05907da08e4859869108161f9483e820321b11f962a8840b079a01dc3d787a714ba1e544298b7b264e3abca8390d90be252fc345881306323ab427494e51cd51a461f68239216601645588eab007a1a4410582070fca3b02348c05900f21ebc3d387b10f2a212c41f83cd0c761a442f8844d109e13842748e6f130a057409a8db91d3e0c64521914703f214fc29d800b092215041fc8ec50c86192c39283b70f1108e602c8dab04722fe47148e7d0076499a5fccdab0dfe36ac02c823917f23324713929f10a6333e2f883cd224a236c2748e2f266a3882664c2011c452fe66d5855100b208e471180431b4a38c434190991c4e087494f88530e8a0f7471a86751996331426784b50aae13345fc8cc90a16333c18094b8a13336ac02c82391c464a7c42988510ff20ce41e68181224a2c7c345914709c23884a738e2e847308e4714889f10a6297403b907d84163abc7ffc2cb040e3a6a11cc3cd0dfe07942a882391c6219cc7ff845310a621443a2941f1c42082471394951b920f6e2b383da8473345c68d81e5009608642c3857303621c6401994cf047238ba7ffd1771c6936ae02c83cd1c5a355c6a98ab11d56016c01e804b03ca3b049fa82190b0e3a7c0d8820728da00cc75f8239817e08e26d2ce29280a388a6a8c58d12cf0134244841507d11266025821503ca0ad424c494b8812462a44cc43d009a161434183eb090a522a40ec43d21511f961658e9e8f8f164c21e909c893303b4017933887e707942c69494869f029c190c04528290b2e0f293f4854b08248da423d863a035a11cc44d0096078c0d88a2b1b9e061c6d591ac81af13b483e82ca80b30d3c06b80a70fca016411c823d1cbe43a472b423d814e0f3411e909f1d5e351c6a184410d0617c40c08da5010e005c1528ead29c6080474d8fff026e39aa152c683089a367c4049207035641349fe813c847b029c10f821b1d5e3a8c5b7813d23a23b1ca6787251d9d08e673e90e91d0901663f2832101ae029c1e6840b00b2397c220821f0be2021c00b8e6324ca214c89288db09d239744048e4e80b30c8420587e5069e035c02088990aa24cb423d8d5528b24a8c88188390f8e4f0427284e1083620cc41f883b0f2a47bc23d8041014e060402c81f703fa080418c82391cee04dc6e693211d8d08e6053881d1b9a3a8202cc0410472190c11e83f707e6002402c86e301aa0a9424c4899814e3a14220821f0aa247bc04394591d06005c4048e648fcb)) (q (ReplayFast.packedGroup 6 0x4944a585f70896449c68f892d0f4e1ecc8fd808f00a247844968a5d10a61eb484887df1bda38242a89149059254343bc817a929732c404991fb129608fc7024cb19b2a2dec6cb494ba746023a49dc20711e51ab63568d1f1a4624ec4a58d42927724ec00b804b1a2e438469891e1040623cc6b2493b853a345c69490e100de4a641e887a712761ecc028808f22ce051483b8d5a8d5b1ab468f8d17113e214c4288a5d0f6601cc03b8001006e00ec0ff9167011e05146b68cbf1962366a65fc29f0536164c0da4cb1853a36b483b8dca8d5b16b468b469d8e7234dc10f8cbf0d3a347c8ea889f1a46214c42880450fa21ecc56489c5026634a234eccbf1a3e1a0c87083d108120f2c10f844100d60a6c2a8869d12763684028909b0c6218cc6b287190bca08fc04887b50f6621bc3a2881710a214241648b2b09d211c46918a331a511a7668f83d70d3a0b7416d86ad05be005c02291e1216e348c2478d6504b6356c0b6847b047e05446584da18b0e34c41e88d1f00d60b6c16f829d159224ec0288da1026604e40b28d291a7a05241008da5863a32ba6d0c3d70d3a0b4435682df1a46044c247847b2396356c68284a50b66136a65fccbf081245446a14cbf997e350a6b6c29d054205140a481511b6236446fa4cbf809201ac1e7893b00a20a741508d1f197e34a444f88510f6634968b3808f1b4a356a65fcd1f009201ac1e7893b00a248d25fcc08f0f664972355c6030d561a7414d818f054e083c2b78595197d2a76209806890071ebc3ca912e8e7334dc401873917f22a7403193151ab52a7654e84091ab6345c6928d4b04960f342a88d6d1b421e9c3d68813212217b42818d5f1b4711c47e04da1a13201dc8c58d938416357a6b6c29d09c213a46c98d28953b0f3c036829d1ada013449d80511ab6345c6928d4b29ca34a41e6889f09d2214c4288817153a20fc2f28d5f07ee165c9304d6d9a2e348c47285551ad92fe639c880317f1366685b8d5a97f3345c6a18d5b0dfe477c6a54739900634dc353869d053a0a6c15080a717f2092c57a92972502051400b91d31b6a37346cc88871c2e369ca0a8133146615446f3873901ca13143948be49b33474c16e82db05a20b7c6f18da31b3236847018da89bc7474ca0a8de29c0717b46f2d221253d378e6948d4b1abe34f41e694029b9b36d469b80a71006373469b909f043610fc8c393b09b9b0a7444393131b4d36d669b80a710060a746e693c3213e086c6da829d053634a46988d3d054e0c745db4dcd814e2fe412592811a964acc6a14bf9814e0a745fc8db5910e356a5fcc2db05be2fe40b491df1a492fe605388e31a49200e69b880305b60b7c285816909c62fe46da8dcd1a962aa41258d2907a201b414f82a100c600d401b854b1aca1fcc68b4dcd85b60b7c285816909c62fe46da854b07da34a40a58d170dfe350c6e687dd10a605dc5ab8107091241f26e6ca5d10de2a746e68d5e9b6b029c0228af511c6474ca0a8de31b6a380c6f28deb84124c326f1c2dd05b60b4416f83cd00b238646f593231b7934966b280591a952fe627182db05be142c0b482d10226348c694814b23ba02e44ae87d52372345c42b8471014e2d5c471907c900734dc4018b5710a629744378bf92132348c68b91ef1a8634948274bf99a6e200c5ab885310de29745fc8d5f1b9a345c053804523a5373694c8077209e350c10184711e0e34c25fcc86f14ba138c98f8cb70796001c5fc8aa71a2d2fe60538045262650546f14a898496113c2fb867f0ccd200e401840905360a845448d4b0816350c02684892316259c0768d5f0ace163409a85ed1a622fe469e4a898812138c2a5806d053e0a841e892e900c6124401a804d008a350c68b83cb25324cdc3d38a5d1aca211c409885325ba146a401c40909c6152c03682d1053e0b7c15081131512029c691880307a2018c9ab803510f6012443791091a85200e05384e30a96142c0368d4b079a01642058d6520fa350c57a844f08e20f3c21f8b6f024a140c21d880310d92a2668b82df05a2044c204854b0a160a741508dcd028604a4162814508622a2484c87ad2122413c238907ca13324b46914a8980da0a7c15092e900c6124401a919d006e2a2443d4dcd85be0b44089840909c6152c2858d23125a4adc3d387ad08e2211c84893830e3241f497494571b9941f620486ad05be12ac81ec55709ad373614e829b11c62aa4130826b0701239601c88e49b5721545ab488789ea3732414c2ef067620a44434da5828a364627a81309993089c56447b181ce0c1c076479b840e51b2093c21d03ca161c2b9837b035d02ee02c80bb0f62049c3cd8e2b0ce6179c4a9935f1d3a214c428933514ba39b466480728f37049c3d880591c5619cc2f38eb7265e214c52e879b11b52d9e16a82e107852ac6a6a8eea824f018c85b80bb0f622ac42a8806308921044201859729020f44036804d1276363433985e7264e214c42c882b114e516c32682350e7a2aa408185ab0b46013433985e7238212244b384a1084610942b385890b6216dc30a948d0d5e1c640ff8717050e049c1d3816302d2048c0764b45a83e3992558c063216e1ec45588e2f08262d12558c063216e2ac44298a5d10a22a9c003803d257a138c7564ab18ce62d9a3d8c0591d6a02ec71691df0f62179c75f8da5009a) (q (ReplayFast.packedGroup 6 0x34c20fbc1f7106e21542f68e9f0816100c73d8205008615bc6ad8a948807029c45b8217083e4764936845283ef17b41e680a71d3e102c9d681211cf6401488184e91caa04cc7344121902620cc44a80a71d3e048474e84031d46185c73d88b72786085c20f8e9b23b2102c0fb46179d3a100c7518e9f040a4eb474d843f246e22942b38d5b0c2d100e74f80a723a601140248e551d36102c8814121883a1f5440a8795102620cc40b887b014e01b41e880630892238c9409373046a3a948f38e9b0242378473d82051d46474c0228e552206102498884031d42165c9ab8451164d37860539281046a018c9b98ea5102e228c8518ea31c3219cc2cb8d31081207de936922e824305146f081f71cf6003c0bf9005008e00d409081191cd1479e84f93c303fe378473d51d99a7e34f433981ab1d4947462a89223113d47061ba873a94db0c74a19818114da4a728dacfb9063a3e328d6c6a90d4613ea597c86f10562cba8d1c043288d468634b86a30b2919ae09c866aa3170b8416981eaa2ef1ffc43b514789ea49248d2815f1b0e483a898cd93113d44ae8fd923325111fce2a5803d0fe5449695e869c847b17c411e511ba18a214a88ac04909de10fc2259114a2334c7421a9132a22b0f3c8ff919a89df10942775111849e2b7227bc4f909ee2ad2335c441044e19aa887d2ff00e5233e380872b119e0c9285cc1bb2171431e0d191909a231db46884fbd8d721e749674ee7a18e3b9a774cea31f7a081477450e1a2362d5a86cd16724664cba560c1df1581435e2c5947c97fb04cc5fe50c5879a4492856c0c123b10ab636282ac8ae708642b950a985fe4e72707c0811c1d2d7e2258b5ea13301bc8d1509580de468283ec43d244d41ae386843aa097444494c4b7f88e22dfa07cc0f901253ed61e585f1246211527d6c4f5028a04aa077c6690cc608d42cb80ee9c371ecc409800d22cd3866339945a8d57052458b87a70d5522c601e840b1161364e4298d9310a1385e0a48c089c0b01245dc4e03814e384a277c5ff233506ae94b805f04961a040d584ee9beb17c44304def904e005c5dc4ded93c209426f3c5a7158a378e33189e113ed373649885a715fa0194133945d0489372e23883e29b83102488a4b37a12a2cda6ddd421036136d632f90c49a3b1b3c887859493df3eb47da4845966e1c8468e426984d227ba12cc3ab04b120f642288c687c300f441e83e09b630554954906d23f536b682791cb10ee00048254ccf89f2333a6d4c56725f1369e23891309b434da428d4d9b8aba41626cccdb92521365e27a806f07a24eba6cad06b03f9364e3e887b31389218601e83cb09d22182420c7b51082214c6c94861902621826c9c60508ad20c609b88309b171ffc4274d87826e4d6a6c1c14923f535de03b87af0f5a247c8488b2f965e186a6b9c0f1072a4bea156c2f301a20ab25b5c6e10ab62daa627cca719461d9c6494c25984a35cc626833d189d35ce1a3834118a511a602582b5036903f62fc856481b703f409080db08d1356e33b8ea68a5302841d5809e88db14a4291843a81ff11b407f80ca946f011c93747ff8fb21ffc51b4d4b810237ba6a1c3a3073a1c5a698c0630892100a510c06d089e288456e4d298536349610c81e50b0e06ba691c4130b4e178268fc7a70831345e05c933a977310f45dc4bc1882a2ab25dcc58521ad27a621e923a9323150c9dc494b889e264239cc9e902f51ab682b85e0854310f42c2862e824b2ee45e0834317a5020639c81250102347a14fc48926090206040829f05421aae6ad807285430a7c0a487a70f66023c02891fb138e36646a5429f81020a7c1e680570d5634a41508d5e89d7102c2d642a1853a0a8403b87a70f5a29743d9909110a6023c0a284ea8d57364c04042df8ce6543214fcd2901020b6c16f82c5053e1e9c3d68a5d0f6642444298d5f1a963494028800d0d5642dc0b646ab853a0a84275c13109c21544275935e853f24b403b8d231abe04d41098d3c81031ab468b894b1ae601ac14f82a11aee04cc09b8d8300a2015c6a58d231abe34f41e880350092011c0408d430d5634c26c1c7b31a4b0a741508d249aef1ab46944d739a2e1ab43ed885110da35cc1628dbb26be19dc6e04d739a52227c204935f0aa20a741508133026e35cc98284710a0614242708131028a05ec3bc8d3d0e52386a6b9cd5f1a46350c2a8847b29a234f26b2c181178b00fca5d46ad978a361c27486ad10da28fc6c54bc58292357c5e280b90aa213a48c28799001a1f548378857083a21b46b2935e9adb1ed43d9885110de1544274935f102e35963038504978b348c0a480450aa213a435687db10da05dc281810708e22f1234ec851264d049639c869d024a345c68f8d379a6e356e0008003230934de0398cb18f4e1ab63d9906f1389049634e8d370e721ab40928d5b1a5224b43d69091028a033414e82a1058a04c40a1821d09c21544a868cb10a09356e0a2829d054235cc6bb8151026213d46c14125824a345a658c7190cde363a092c6ad024a252e69482c585b60b7c14e82a10252486c1624125925a297442987ad2122033416e82db053a0a8409d8143024a04c421184e11296096c6588cbf8cde4d7a658c21d1b1e0dd4055828a9297087433f92750e321544282412580de24b452e88530f4e1ecc16d82df02da) (ReplayFast.packedGroup 6 0x133c34dd2ed097a4b8c1d19261245e1bbc34d8c4f09fe316c1a28c30989f32a461c8c49181b064c5c9499980ce111ca1a498d833e4e548c8904504ea4bb426784bd25c60e8c61f8c070a723b2a4b7cc4f0ee21d7465348f38ee6329246ec77111e5067e9768c0d185609d425e84cf11ba1bb40c780d9208a26647a88c8713f607944c68413246e36144b781c5033e061c4d29235180e14e41038df79dc20c749188f229b0b09ac13692330bb623a40d04c0d83ca2374376818f208a27ec6068a2b04ee3ba2606d3df060e47dc13a84bd099e2374376818f208a26644fd89a5181a0e841d19261180e14e45c28283015616d43328c8b8b0e081c78f80bb1e4130364fd9045031e23746438c2b04ea12f426786ed01b226645c28c0d012a4992606c567081216340558061246a058c60385391b0a44ec6fb498d92e2263c4c686b724664bcc0de899e934b304c6168c75184526364bd897118ea263a46ed04504ea134c2678c95097a322c4bc9235195614446438c6313f6320c97183a1181a289c434855311ba4dfa4bcc2e125c525be4c689a512de31d44bc50459ea2037409e4999933228dc13b935301be022a7a8cc87185603749768a7c9dd3097c5c24d5ba00a020c06f935298ef061c0d84ab1a5da02924ccd005214e4d4a480c4cf04eb240485f8274920309d44cc88e884eb321c13a827904da2ac44808283170e2e340f68b88972706ec9794b85970a2e4c5c48b9b18eb06eca6982ff0d6e4bc2558c2750da61b5c61580df04f20a0c06e808313f60fa415c8c870d062ac2639ca7d025e49bc9324c2b860e044a608c61317392ac66088b8715623ba491783d90ddd2ac675794bd15611bbe6168c57068a321213ac2750dae1b3497286ee983341342f146ef84ea1b5c4fd86ef26a6037c1f480dd0d9a1b4c34a829b0bc609c4826863101060e8c96d8a54982349b47748c2a8ddf09d436b86cd05724c042f145a39d46356c74f457b83da319a1fec5870bc509d68a192e3073e0e8c17082e525da0c1c868818f1202321c4fd83fd0af6178ca6c82750352161c144873b0b4612e46088ea70dde32a46108cad181e321464682ff01ee146448646ef98320d146318c3d0dde305a60ccc13184630dc377c1bb0ddd304660c8c4f18220d1461a875f187530463908ea294ab1cec6088c4f0e4a29547514c4f994a32a43b28cac98231cec753902918223c422d1d0d10bc6161c39d81a901562aa461f94a12442168c7534c3f989e23cc3bb875f193123ce654877d192d168e1038c751e2115ee643890125c60c1c15f82e505c20e8c1cf914307fa4bb453e80d901be43444fd84bf09a2301c93085390af608642c390b5051228ac05280aa8af70e8c172829b0e7623cc20f842b085a0f9491d81890af615942d18c7291e70e7c1d182e5053623cca3b866891e70e8c17082e5187e10941f288f318e73d4463748f385c20ffc2d185b311e531be6378c7709fe31c261fc29b187e0f9463991ad11e606a42d9926d07fe3d4663a94a1204923ce2ee85af25d2100451581ff18ea3c8c7a8902511e6411263ac7250aa6325a639c43b07aa48ea61fc423247615ec29e844287fb0c1c15f80d901be240486889fb053628dc8a68217083e108421184250e7619a41fe84bf2476062489643fda1a20a6c2f185e114ca486c2bd83fd247530666308c630eca319a13acc73183230fc63a8c7903761d9413a5143860e0794868427598ea306413a914329a549be2158ab8a4db31dc62a8345185549961d08128a4c314e46038ea0928f0f9420f8423128d48fe05183ff00d148ee23787170d5d48d637383a302c548ce1cf86e9039e058a094c12902c93c0e1048f028d37305c61083451825032e15f869b019548c662d8c630ece319a094d4af025148be64d8c5d068a30ca647c1cb191d48ae1a28ee8991f07440e24c87873a4b8a377d4d30d66450c3774c1184261ca461c4c0984261ca46bb4c07980e302464385191931302628a8513191d301e6048c070a22304204ec06104860272199c70b0665489e5ce8b9509fe2e4a911c0f705fe2432829c64320a548866188c3909fe30b290dc1a11521071606f93a6838307140e0520f90f21acc38091ff840a1caa12cc1c3013209626d5c31126aa4c02421c8431b55479e0359114a3b3197c12951cf898a2e5289cd1cf212b054427185510f6a214c43d8093279a4d7a838c607270526f639089bca0ab384c0584de1a22a3a826b6c225036134f68389166964f00f489c9166952b278493940ef80ae03ba454c149230a023c0088d6c8fef4e8474e41c1838200d2378c6b50de1160e386875288070f2c3454353a8724d7a0fbc6d9036904860368d3f1a7a029c0fb8ea30882474c10f8017003e01249b98e9b1d4a0f2c2f8812109c2100c02c8e9d0892238c94092e90a5210ec121835303d21a0c147830f0bc6160c25091368807029c0fb8ea3088248dc22491d300923a6c1e5801726e63a942f88121008a087c044949d212a04f20fbc5ed08063a741e681f702423a6c270843f0092016475283cf00da34fc69e844f0c2f13bc21d44039d3e17b4053806311c64a0411a86171d360f2c090840308124c3ca4e4403828a17b43fb8e7b08062144a4e8b1720a9185e03193731d4a19cc0539281046a427c9e181ff1cf622a42cb84538822)))) (q (q (ReplayFast.packedGroup 6 0xdb40e286d709a630ac07082b5136e12fc06c80df0dca0dac18383a124ca058c03692e900c2027404c809b244231bc1e380a704fa16cc0e9803303162e1437780c30d5e13cc29a870d0e9e10ec53a80590392056c21e8451192e3b443908ecc94eb282c22893fa9417316c0f68c42839301640ad840b1d61056e7eb82031e3502769328061074212fc372815b013a1bbc883844d0a6a10c40e449b78b8a26366408c9309fe329221bc70f211107160e280e118550e0e0238082838b02541b7836d06d60c1c61580df01b20ad45058383011610dc4c681c5153a107c2118a7d14ea0fa44db80b11c063eba53ec5ab078d10de04a836b06da30ac06f8383011610840358a0b153a0fa415a89b704fa4ffc21b498d884e07aa0e2c383012a0dac1b68c2b01be022c211841f14162a741b78307053626342d584d1038a0f1a2d5c3a107461fc21c1ca0b153a30ac04a82b506da0dbc18385a5070629f44c64383860e30ac06f8a0b012a0ad42d28a9d07d20e0c1b5836d06de16ac7758a7d14e91d2614180b28b570e0c04a8c2b056a2a7450583070b4a16ac3a48a7d81660a0c93847498ade0dac1b6836f2442184c77a855319e20f6467f45ab936e025461582b507062a7406f83e90e9216aa53ad22103262e822d5c3071856282c04a82b50b4a0e0c54e89b701660ef414181630bba16a42d58f251e2a01640554a0b953a30ac06f83e9012a0e0c4db836b06da0dbc0418a0b25b63c346088b86941702541b68b968e9336246bc856f1af5056e53e94dd24ca056c215843114e910de6158a9d012a0ef413e828302c6323c2ee4383860e044c21b8095060e0ad41c185a584fa27b21c1ca9d012a10dc1c183070536169404a8a0b07060dac1b6835706de0c1c03b8c37186630e4613897518261e9c35a870105fe1bcc88388bd187619843ae83970e921a2c93f4a0b886e0e0c54e89b7012a0c1c61582b500e23b9c14d85a5877a071614181c4886f2a744db809506d60db41b783b1060e041c6438541170e044c06f82b507d22e745cb92db086e184c01d8fc6886f282c039442f917e1bca1c1c09506da0dbc2689227153a12fc26886cd0dca26dc04a836b06da0d5c1b783070536044c06f80d9056a306c1de827d0506058c2ee84050b5216940e581d1157210dc91d8383085e323c214853724ca48847e6898d174201640c9820b1fb9306e04a830702260ad42688071136e0dac1b6836f1dce488254ec4d3012a0db41b784cf1836489a04ec2e918e602749328169089a2a7260dcc1d1836133c04a830702260a0c13e83bd06d60db464d806b01161084645810102c5326e04a836f06da26341b592211742064c1838113056a26dc6998163193632842a98fde994306e40c9860f0c26344c35a92f2993742bc9c68ef10e42183c6854c8b991e176a643c09506da31f61b79226983b306c04a836f099e26dc1b5836d060e307473c811301b248844c68193174207ac2138c4f81163b9a60ec095060e0ad40894c1b860e037c0894c0f9c263fba5d0cc21183a13fc60d4b85a9ba333c88e4ab988724d2a21bc437086200d20e2c5e320c217620c6c2b5031a07124dbc3070226038404a836f06d6370c4db923517420db455c83c715220e8491387f18fe2155a55cc09506d60dbc55849b7812a0dbc1b589b715631a0c3184a9d85d22ae2548c0b30cd6044a53ac06103930b8417481c894ab10842198636839301b40e480a087d710f41f549b7860e26da4fdc307078d263664d8c7d09fe3242213c427084207024bcc43908660702321c6450c863282010c99b004200d2480c42926b920f635b86bd19511a6e17f939a8d330bfc85c453b9952303c6108c8d24463212206c83d08190ae6220862e812b02541e242759c0602c20cfc1890d5d032e20f84230a75025618382751ea2067c21384210196134c04a921b0d3625e415c819f04ea411404a84d30842109c4fd890104fe1a640c78b848d330c1c9a990d1038a1a640c64901a08a24046438f51019626349328275097a48d49308c070572067c211841f0a6e134c204830714ea09c46ad81e51bee52dc2d6841514a929d691a819f084a107c3348f51019609d42108427060e025490d84d314ea158c2ed4a75860e071408945638ac6104c2d742b9931a067c2108427060e3d440658095243609d426984bd084a108c64389fb053609f414181130156071422085db0dd2072c2b191bf246a0ae439d923a931b067c04a841f1562067c2108427060e3d440658095243609d4269869b84da099491985da812b09d425e8901033e108c20f90451ea2025434d8061246a14d437780a3180e35744c649a5840e29d2377c3a102d11a6e0cf8425083e1a6c1cf826d039a2634964825a8d3709d4822869b012a063c37784d313f62e1204ac275012a104c4bc8068812b27ec822827509a61bbc34d818f04ee09ac4d2819f1456109425e89010846107c9088061012a48d429b8c0724c245fc64549a5934a30da34dc6ef04ea134c4809045190e27ec1838a9121a24e5434a86b1131a2a7413b869a953b25e418390d10d2a263413a819f083e4bb40518a9c931b0e7c0e681628ddf09d40cf9045060e09fc13e82711ab60794a5b84150885032e18380d90195067e4c6827f04da09e4183819f21a21ac49ca91911522411413a8c8713f6) (q (ReplayFast.packedGroup 6 0x11a611184688b170bd47de41f7891e162c0fb4c2185fe06f487188b4983f133455d4c1d88661084341863498371cb439789c09827106c30a4c118da60afa605c441008a04cc9b08b970161301e09b821b1229300e1019174979306fc32588b4977f206c46492868e8f03749a9468d8cc242ec3a3868d09352e8623d83cb0a0621b44388813106e17948348b2a973721bc40b925f0a092e5e10f8ac8962f13d4095485790ae2d5a55cc23f040a4712296c5e7041608fc46880050002421c8f844fb842e069a235c46b0a5a13ea54ec30b038607aa53ec371078529d62c684150a7921561a585049067102c4198837263a21542a092889477107c0454a0b8a5205a24f6c5ed041228ea0d5c44f03550a3639686ae846f092c560844f0d02079494b80a3051a005c0128236920b0a4c1c79079120926361ce835d078525e61d189f692df0f0c9bc839d025921fe35b845f10fd251e1d59408920b1afc1a482a88f6f0c2436687b7232123ce22f80d108fd23761bd910c915b0db466c48798d9a4dda197c123065d20f63668309058120ee06e836d0d9a46ca413c0f302191fbe079845f01a2126c87e810c8e570da490546ef8b06272c31a46a98e52523a2d5c0a7116d169610094be8af711c46d4455f8be2213a29dc5e7109d14e60c0856f0bda1ff48d1908d10760d0c9ec44658bda165c339864e884f138c2a19316838b029c05d41a7814e427a0c6c0811aa505e649781138ed2249a070cbbf06762f2206fc0811ba9027629883af02061d5c35284aa812b209c00b84111bbe10942ff83e507ce119455a4061873203c4879402b860e02541b7836d06d6071436b80610056109c08980df056a038405883c713f60e841d18aa901662454564808b013a380c20f842501961aa48bf84ab0d0a30fc603902481c30254213830702260ad40d3818d04d60384015836b06da0d5c1b7922102f215441018fd8834f109c1418095005601841b6836f034d06362138283012a0c1c08982b501c2037c015806106d60db41ab836f0a7206344c688dd192914e6910826b0a723c742a881788a732b2476782051d1112e629689f68873199c3aa4427812a0db4183811301c200ac63e440584163bda0e9c3d3079e123a0d3c18d192a2374649418d831a32a43bb8ca2831b1df44794179941630c206cc717138100ae0e2802b060e069c4f681e1060e00ac14d8095038a069c4f683bd20c209949be80df06d60db42d284b906ae133c2e4818d01b213142a086d70762041c91a81630cca1a842ca83e5128e107c0a2816507fe05e20c6c1c90aad03660e2802b0b924df404a836b06ae0dbc6c794dd012a0dbc1b6836b060e071401581a70b92363c408937d01b2037c2d284cf0a820ec4083829b031a109421385ab0aae48d40b183c720c212e468286630a7e05140b2817983a62e1c0bc84050fba1f440f88b40831b02541b7836b060e071401581a70b92363c408937d01b2037c2d284cf0a820ec4083863524ea16ac2ab84390bca10cc2af89790b6e0f1c25c8d05031a058c132923f00d205140e9c1d3080b36f402c8db683a705e458b87da839313d4a6e415b879e108431a8594805714e4015809506da018418389fb173500ae030809506da0c1c29c89b7039213141ab836f067215ec0ad8c21182e307c3b8802b03a5056e04a836f06da0184262857b060e14e44db81c906ae056c6328ca50a7625bc65687ef080a22f229dc39f078e12e437790e50a1614ea0adc2ff012a0dbc1b68061098a15ec183839f078e26dc919836b06ae0ce414d815b0dce48d425c86ef21ca09140dc850b0eaa1bec39587711902322439b8c0a8e570bfc19c87ef118a22fc457887923fe075a0adc2ff0af625bc3f7815b118a22fc457887903a632740de920f03ad14e604a836d0a72305404a836d00c2311c1b78c490d6624a41b7836d189206e40de9235188a312c374875d02c60ef474c453983921314030809506d60db41ab836f060e14e22bdc83d0d66321229cc53903da2e3229cc539078e0e8c74c88ad120a1d742bd453986720ef414185390e5624160f68c648e571cac456c1ed18c51cae39581ed182d1cae39590a88a73328c6528c1f0a721c04395c6b3118a22fc456887903da31843b8861102b61cac33c86fb0c761d520e4c061012a0dac1b6835706de0c1c61b8c39184e304c36e82ff170e27ec6118a75050630d40e48905117929d661c8c37078e0e8c61d875d1d3127ee1cf826b078d24163308295120a0e4c0dd8c3b21e612e43778c2f01ee300a4dbc39f04da0f1a380c2ff0de51bbe1d1852b0eae1bbc66781128c8714ac2ab45398d6e1acc68044058e060e5c33081ed0e8e31243209233193d074e38086110e5620f43598c82839330dc8548c3882b7309c6308c6518ce315c63186110dfa20f4015872a80c31344030409d8cd624542ca4061812a0dbc1b68c2b01c2489c04a836f06da30ac07081c509a631bc1b5922106ae26dc25f86e500c202c41de826b02c616cc2028a0b14ea02741f78c7f09fe327a04ecc7b09fe3232030c09506de0db461580e1038a134c04e82b5136e12fc06f85c5060e01848838539180e27ec1cf85b30cca400480186430aa6310a030c6d70b8a1b941b5836f077a09ac13e85b302c6018405281d3083e20440c592be813b0a6c04a836f06ae) (ReplayFast.packedGroup 6 0x30ac50a8ab3155618441008fde98573a9c6158c37946a07b452f4c2b868a284451689e3142626d40dd91910e8e28c4626893c94cf108400f808b115a1cec3f88a13151e0d1453347f186ce28541a68ab286cf0d041a18a3482e73a64210801f010e021410d8ea702e60cbc61b8907121622b461541739d32108400f808704363a9c1b388ff010a23c40b989070fe2242c13c8271124623d40dd8c551857240c1a18c2a98ab46443a39395124e239c4958c4d8dba0bfc8548c8311911fc60b8833b189905ce74c8421003e021c10d8ea706ce290c3f8817312153136473874712051fc6210801f010e086c521892f11fe3a9c219842904f20e744918669110619144958729208d05ce47884310066007c0138429006205cc0b889170fe2239a1b3c421003e021c10d808504be242c61b88f102e2239c3a3890306760d244838367125530de210801f010a0cbc61b89068e93108400f80270852029c04f80a1010e021412f87490436242c4838ea7186f0cfc615c73b12553056210801f010e0dc40424c059b264d7a5ffd13310a12fee019801f0b0e35b25fac43308420874615432385ae0c8a5edd327276e21425dfc54f28c92b36a1e8d74953b138c530c47b26362caa526d2a71655289e0758c372321288669e892c92f3388c02d8e84928f0f2c42743118622251a48dc70514c12446068809a911b1c141ba901490bb0c2c13f91068de30bec3788657a296195a413c20b1f051c1e52f877514b5197618089b10c4b1adc379453385fa4faa23fc45f104e217423f435d86ba19741b88c7886bb18945ff830f198e14cc38385d30b9a170467c8cf519ee25c4669891b1222223467d90f906de0d7466e8ce105e629324b8c39f04ca0f1a488c6bb0c1e06fc829819712211c1e5ed862517fe32e417e830f0e0e14cc66389fb19a625c467d895b1223244466e495b8d7e06444ad82a892e30dd463c495ba4ae4e6a488c1ed06ae3382299c53307851c1e4a48bdb04ee331c19c830f0dee4de41e1839d19c231e41a2834119f6337449f89110e0d252619c83c48e0f0ce41e2813f0e761cd4220821f0e0e4124663939506823372488c133211636e2435c36d22791cae1328a9c8c4b189466e883b18f1189631284d119e60c3c26583c319da31e427f837519f518963128cb905e21344679839f07420e746698cb319c206ec26584bf0e5633b46778a270dc621aa312c5d319f21344679830f099617342e084bf19da33d467b8cef122218941e34911873e0e846698cb32102246a3cbd1290a3d1cae07880f717fe12fc677412382460e9c395474986ca0cba32ed2e117b5195e1c683ba8c4b09f45ed4533873e0e746698cc703da3382297c2f70a4706f424b44dda5a601da26cd47b08b112e637182cf10d212721acd0850149026e179939880f7026c14192e10e92089c03f86850cbe195c03d835909b110de1ee92d100863d947ab8d831e550d66291897880f70a0c9708749044e0e8c63e837106e6026c110807b00fe1a1432e86570cbe19641e3830f21061b9c0c683590b8e12e427089790e1e13d405880a51552380c011802500a203942b284370db6063482c8eaf1cae39ac7548e7d007e02e41e687968973195c32f828309b10d6614186850cae197c1d183590972136651080b086b30a0c1d183c7061e420c26e416992e225fc0ca899a81370d6432c83a305060f1c87b830f06160bb416b809b21064b841b88c7d02d21d5c2978531159a13644a4865f0cb20a54488899f132624cc4bd8c1512fe03cc1c98bbe89b30e8c14192e106e20f1c16b835902d21d5c29790f7061e13644d3891089b30a0c4a444978d86065492c41698cba195c3a7895b02d10d661d18283078e0c3c84192e106e231f49f28755178e14cc29886970062007c26c409b980a2fd41d18283078e43dc18582d721064b841b9837106b20ce463e84970e1a18940b681690136256e4e8894980fe02ca312cbf525c20dc41ac874f130614ca24bc7570eaa14bc2958531092e2fec4a4891100fe18944ad882e892f125c6264c3da1f22d2e45f9286892f19642858c6518be316c60b8c590ee6125c5a583ef032a31542e38c5c980b0e8c14183c7061e4b841b8835918c514ce386870f07460a0c1e390f727ca14cc63f4bf5a5c20dc41ac8bf518c60c3c141910697eb0e8c1419083180a1d5432c92e106e20d6419c8c7d078e0bb41858bf4980b4b841ac8283074631f460282f506022fea602c70d0e1e1a8c970837106b20ce414183a318fa0f1c86082d5061632045facc4d17ea317c6028c17037a1ae414986dd0de620bc45e819500c2317461e862126b130560de81bf1829320e078839489b303940e984d89903196493d85af07a2111463fc43b0c4a1a1263ec30306d60f020e7c663039e19a263dc4e30aa2425446d863f0c7a024c9b4851e98e70e340dd82f7230531be2fb867d0cc5135e26f84d70dee50ea633c55328c9215e17990b09087150c271824b089e215c28f8145014a014442183f690af21f442b49478386251a62bd1df1cd911a601d82032541067e396872f1e0e164c242819f08d1312e01d88ee988f3424685877519c931161d48336987f19d474c46eb8cfa49d21ffc6eb0dd20ffa61dc67f24e930dea5680e6986704e49ad4c2f886610841138c2b983618d228bc5ed0a2d))) (q (ReplayFast.packedGroup 6 0x18cc31a87a10e1623044148a2d15560cf41a08ad3272a2a1a414c43308421a0c31a83d30c661e843829049079e007c2148675183a19a463785b310521e3c135808704023baa60ec3cf1d61098e13188c091ab05148ad48c1879e3a6a131c26308661084824878b879e39f2131c3cf02e610846a58433183a154c106803b0d0641241318829076e1e2a414c43308420f4c31988330e0a1e823c5c0750f5a1f7c3d788250e3201c4314835506a205ec1518319028a20a2131c3cf02e610846a58433183a154c38c820d007601c434190490dda464436389c10e161c1403c87af0f5a209442587df118223543c582630c5220a40a2817a983b1a0c21984212092307431a4c55886610c41878d4307851d263a48b7116da1dd45694c1d80e205cc0138c1d18aa26fc2ab8c591ab204fc5334c5981560d2c4914c5582e6007c0188c55098613445134c558e4a31362a98b42937f26fc59f8b430ee22cea60ec07102861c944d54a679356268c3b889a6937f26fc5b8877d16f126fe3bb877316d926d65758afb0eee2bca46ac17306762854555876d0efe2adc86e8aae91831c640b98a1306aa2a1c3b6877f1526437454548b18e0a1e3c5ba876916d920ce51c8a2d0eca28c23c7c78f0eda1dfc5be482d905a1db43bc8b80905b2dd43b18b70905310c41e78031026236e44c18987236a09c40b4478f95be1d9456b47498e8e2b6c3b88ad68e8f1dfc3bc8b788deb1dfc59f434b924e1dc4495426382e610c451c897714361d946dc9379061e28c20b9c3cf1d661bd476781730d063a620b9c43304c610843198567069605cc762840b22751bd61e78eb306963a641e894a100b51bc60a8915a8cc7181c469460d8db2123a0b9c3d102e63c5c1e79017007a098c21984211d32183496b87ab106e198c02d83df22ca40d2331c3d1079e195ea5090168c1b0f440b98f170c1a082c81a460d9d320f4470581731e2e382421984210c1a412460d8fd1041a3a9a306c2631839181600f803109160adc07545598922463229cc85314ba13ae1038076871b0c2c4b842638696098c1c686ff1d890e361e8903103fe098c96b8a5d10a6528444f4263871a0f3c0b98f1107a2405c275814504c63d1c8fd8e990f6a087410a8a5d205249ac7e44263879e05cc7888263203d13ae1c683cf004e10a429c837d06ee0dc41b285591e8e13ac04f4559879e00c421881311f4205cc78883d1202e07fc0a48d831376270c4df89dd0f6a1afc96188288a730f3c2188027085200c4476812b12da3e840a48f4709d702941308e9889bb1ecc41f86048727015c59341c7838e16ba1c6c1ff02e60f3c1e88ec51d320e4c78b901709ba19bc1c644dd83fe3b140b983d107260f3c80b8f17294213721c9c39302e63b140ff8431085200c42758539081622c43c78edb10a2015c87087b3107e3c8c6c191fb25563b940a28491231d14e61e78eb289d73b141c98e99079e3acc3378173086610a420584eb1db614e479386731e5244cc92e4539881605cc0ff84330852086477a929f10a621443fc913316c63ca21c9cec50696098e74c81ff079e098c759838d80ee1eac41b83d1007a52841ef805b0719098e013842904c609ec050438d8ace01dc52e88530f5a4244219842107a2154437f82c921ce40d21a5ce3502e705cc762432f8842007c043808523a64d9a12bd1af157d05ce1e78eb31d32007c0b991d3014e39341e88ebd1d3205cc00f8b97065e095c0208e63026639dc6c9929e865f0f44a50805721c210c421488331d95095e74c8173043e0f44a508433084245941ef4173879e3acc12b8ea71d3210840b98a370e920f44a5091d5065e0d2c0998e628697528444f8d931ced0cbe2a88f551e963cbc394929f0266214c799886f2561095e74c842102e61d241e783d11866361c75994a123aa3d7c8988f2e82e73a6421083cf003e0f44197821b011604e475994a102e647547c582051ed505ce1e78e9902e6007c197821b0842022c09b8eb302720ce474c83d1294228741c68a150696099c13589e314360e2c17b83bb105a156446082571462131c269883d143e24f450986c508b90d2e50e83391d3228441c9834b05020a0c2e385d113c6286c5148a3105ee195c46a434b9422287419c8e99069620f41b68a3114360a1c37885cf14510d2e50e83391d32284c1a5827d0bae286c51882ef20190d2e5098a2d143a0ce44f1828705e20dd451a834b0b9628c48ea8fbc871b0ce474c835b06c20da450d8a13146a0bbc29c8a11071a403451885d70ba20a1a29cc3cf04ce09bc1d289e3145a0cdc8d0834b9452530c3068fde865f0f3c7598ea7065e08041048fde865f0f4474c81732942108400f86f501160d2c3a48a1d086210a4521832f136a14e479d815124023f6a29cca1d1d4e10cc21483d10a721a04334866304ce09ac2da89e31436530c0b88747127914e629c90351eaa471c82346f586963a9c0b98e9908660f3c21483d103fe09ec130807d148619a44d1897b135e191481b902b1fc2411c205853886973a9c0b98e990e9210c40188a67069601f40978983130e0cfc19d89ab12fe4e4c37a830712da05c4499434b989a285454b834b0e762aca626c73b185730ac19e833f146930ae50d834515b5299e75392e104d60a0c13e8a6718561cec3f84c2b8842007c0458ea70e76) (q (ReplayFast.packedGroup 6 0x3ec4c3826302e60bec3ba87810ed226ac4cb89af219641cc368896d131e155c28585250e6e264a52bcb6d16ea1d745b848fb8ece2db2320c6cb03a510163bb899684cb130c07340fb880a098c32080fb04ca317451683cf11f609f40f28c1519e923ee51683cf140623ec6bc8a87032239f247dc36d1345099607d8641080a098c21083cf003e099451688fb14ae33cc043827d140633c418183c3073a07b45554cf1945a0f3c6bc8a8703223f1c1048fb891f7101407d864104d6248a132c0fb0c82101462e40fb81f61904202826302e610cc1e784291a9635d49648d7b02c623ec18786c7078627041b983750e0a35e448086691a3a09941358cf091f703ec202817304c60f3c6ba8d7b02c61904019801f004e00c447d833906e60dd46bc8d1d12fe25dc4d3802118c7065c41748fb84c61cec07d416386de425a07dc40504c605cc1e78c63060635d46bd83c306da299c6318303080a05cc13183cf1aea35ec1e1836d11da108418184051af60f0c1b6801f06d6022c2148433259219040b98033004e00c44fd827d0cce23ec2d98163015606c4052883d01f6039c2618553144a2cc44fc81930f1533d6a628cf498c735b46a18641080a05cc1e78c630cee33fc1b88907040a3f146bcc1e519b533fe0b98c630cee35b43208e9f0e462a3c5bc876517020d2c13b8a430fe1318e0b98d6d0c82318c202817304c635b432089071af233fa6bdc43308521ef61cf87bc9af30f3c019801f03d20efc0d68ea304023f1a67fc263079e19040b98d75080a35b448384290866350c67f8c650cd207b41d183c306b62abc3b88ab299ff09ac1a54cf199fe33c26b6cd43061e1b941318173086610c41e78d4b0aa635b42ab86f7138231541ad87170e9e35d66ba86770ce240726bad01b0cea409a6b6c64102e600cc00f802700622d0c3af8b4707460f0c53e835b144a2a840f68a4b04d6245a6adc1971f8d3566099813507864de41ce8db89a8735640b98d4313561ddc26889969ab3098c0b983cf003e00c40728d43135625fc4998777132e130c4c780d10e423dea6a1c40514ce05ca480c421003e021413b808a8c8310140b983c50c824d9c1b98901078e0c3c533490188660f3c0138429073e0e8c1d08669014a323452b8a630ebe297a320c40508660f541e7802708520f4448083c705c20e7c1d183a10cd2029464685af14ae298c52986411fe124061e282630066007c9b189010842007c1ba808b1dce350a483c6db146924060b983b1080a0c3c185843906060f1419c82631ab20f3c86446db94621dc4516440584c605cc21083cf003e3abc20289011a7a0a0c1e28339120e022c1ba835b06da1b6c18587211412356651a8d53951e447c5bc471b944a27e45258a7b12b62d0a36dc283031a05cc2198431085226dc88383c719da1c5c17283a113821a142ab917f0e361b6a483c9011a7a0a0c1e2840502e64d9c1b9807b135e269c3ae89aa92031014131817312020f14483936706e626ac4d3875d135e344e03d88ec920f241c131840512020f140b98d131462350c51a875d26b228e2483c2631202009c214946f120d350e1ba8976920f098c480890726ce02bc47649079a2602bc47c4901879e3abc13c828304da09fc47c88ff19e6531466d8357120d101613183cf1d5e00cc00f85d31a8634f420282790c7233fa202cd431a7a009c18789b7085202842e985b90b8a098c1e78eaf0066007c1e291071202101464690c31421350e18789b70b72098c141910712021a1269ec421003e305404382790789344e1e78cee9a0326ac4d38773132d33fea6288f899f70c348834cf98a56242267bc01f0062039426280ec99eb3c341018fc699e740241058f0299e3336c1e78f0d1f8e338410189e299df10147574ced99da33bc5a3875d168533be3b38773170133b65bc8b7d0ec22cfa56aca8715161d94549465b87aa0f4432d8ad499c3530c0c8819314fd33760de892899b32b6c0b9874915a616cc3bb8acf158e0fbc25b8ac299732aec65c85cb0e91334e65c87490b962bca65cc5c70b8a20a2131c263079e3a32659c55316761de45a14cad995a2e043b78b42995b1dec3b18b4699531dec3c08b789907320c5bc87811685329e019801f0b0e06ca643d0c7190d32862608b0e993f0c049f54c9d96fa1d8c5bc4c9b831a306a574c3af15d1323e0b98adb15ae1d743b98adf178e2b1a646cff1047e3cf2645ca4b03da2a82644c3b71fc5321e21984210ba61734319490783da241a21ccc8508722822642ca0306162b4a641c7750ef62cfa5a5c9610eea2532426c84d169510e63b88a048387070c21c4c818dce1c144e0466d886610a442e830b136e19b263fc0d11ec531f657b8afb0eba2bfa520c7071481317e62f8a0898f317340d64c6594ae296c3b88a5e98c709dc1a54c1d983a2d9262fc9f10eea281260ecb610eea2b3a414cabb15ee1dd457d426382e610cc21083cf20921a0c13188291a962fd2414c4330842087431a83cf0dca1b9c6e2883310521e3e3c78b7516da1da45694829843a10841e7801f06ea022c1018d7a84c71a0c0b98433079e10a413182d905ca1b943738df3259237ec33a8b7516da1da41e18ad284c70f3c755826302e620a410f8c1c98bb09dc4914c1d879e38a2460c7050f1d20a61e78d4b0d0610cc210904907a6) (ReplayFast.packedGroup 6 0x14943aa8a41014a2c9432c80f7183a06fc15e8a31124e0bbe13d807d015d0af61d8837707521c443a4877514860cdc1b0813715160bbc482892703220af462f488b82e60ec43ba833f11162d2c0b988c1116205cc1bb83b1075a1d2407d892704de09548f182531c263a2c16a8a9091630ec4458874891830ddc1d887490cbe22c65208927116207b451848b184f601f4059489d82e61d241ea83d10dc21b8c60e8b250cb216bc29282e10eb1222e0b98775109a05c44ec484d82e60ddc3218c82901f0ebc831480d81f605cc6598b030b8a1e2e1ec8b308e8f03ec2e685d30e0f2d341ec8b0e8deb32b456f8adb0ec22b1a361c1a915be1dac5694265803e00c426882648c3b33dc24741ad835a29222bac431006204bc67c812a86ef32743ba876917010aae3738705031a27020d4c1a90f061db45a342698066007c63c81b484c7098c37a8b3a84c71e0c3c08b6c835b06b45a38769167d06b63c0876f16f906a65ba876f1675051e598878116a103ee44e80fb04c605cc019801f028e33c456d873b06f60df40d481ad036a1b3c2e485cd0e62230456941a981f633c456d82630e760df450d837b14d60f3c68e8acb032e1e2a0d2c033003e17142e98dba828f33c40a341a387de12dc58e4147913a03ec13181730066007c0d481470e760dec1be81a3034a06d436785c911621cc20d2c2630e760df40b983cf004e10a40d28cf514621e043b4877f144a28e4516907324fa029415e88f8834b098c39d837d02e6108400f8087027204dc0d28a310f021da43bf8a25147228b4865855705021b442928dab0baa136a0d2c3cf07a21e2c10290131f3a3dec0c0803f1fde3d040538f448347051c44e82630e760df4019837b067206a40b983cf003e06b468e81a3034a00cc00f81ad079e27ac4fe819718ba3f1a0d2c3cf19c239f20d1ca311426278c17d87690efe1ae46708a39145a0aa493e880d142222bc9cd41478352227407d826302e60f3c3a38ca90e922de475786c3028e068c30481ff031e0f3c019801f076e32241bb83651b762a3c5598567272e0e2c30e880711360aac8488505256246ea0d1c18f16f21d240d181a50b7a2a3c5aa8c1d0d72156c4268574828f05cc5bc87691702098c1e780fb0e923abc51a814704d21c1c0f28cef041207b47f18ab3026e417a134c3ad0cbe09a20a3ca35031e05cc5bc876917021b9c17d86dd01f61d240c68ca916860f54019801f07a628240d881ad0dae270486785b10df62acc60e8295071630ac0de81d70fd60aac879832503da29040a3865f178e2772361c17304c60f3c07d87491d5e108400f86c3146a33d4043880f050228243c5885f87aa0f3c0c88193151e2d5436b8594901f08147d746c382e603ec3a48263125601f4445460984f624aa0d4c89d0c1223840d486c306ee4642361c1a902e60f3c00f803107a22a3c36185d30b82175c5b88b6515f61e0c5a184d1098612dc4b28a27162a2ca406883ef1eed1b0e547826308fe2d543618a09032a203c0b984d11899203e1e783d312ca203c25886cb091e2ca406680f321f5203e4b283cf003e00c458a8a2718fd11fe1ea83cf12d906a60b983d5079e0f4c23f81a90d922a3c2e2882d219e2acc19d8e9b042a3a3223fc18f0066007c5aa847f151e06cc36189451686130c58a84d112ca0ab4407885f096e23cc594494582e61e0c2e98b7088ff0ddc0d18879268e282406680e312ca0bdc58a86c108fe05d45a1447f92ca12dc23f8b2891c3182413183cf0066007c51a88e1128a2d540d885d303ca2dc43078fee928b063c0b983d507a617342d986c90b8a28245b2882d16e20bdc0de86e1219e1e0c0eb8ab316861fac14a838b09a212dc879896501e62ca2470c609146a227413183d5079e2514470896d8d9216524a2c3cf232220f409c8cf491c318245aa8a35113a098c0b983cf151e0d1c0cb8fc718ba3ee2304c89d04c605cc1e78033003e0f4c39d86c70e621c2c1bd837d12da264c0da88e10eda18245a68a7f166228a42e984d119ea27f44ac81390322123c7b180d1160d18263b6837b06fa00cc00f86c7132606d41e789d114f62a1c50984d11d5e174c67a8609128a27ac09b8ce11f1a3f140b8924093a31db41bd837d0066007c3638993036a0ce417786c313a231745168a150ba6278c67082a90bda201c30c82ab11364a1484892b098bb10841e7801f07a233d40cb8137010e3f0c7c684e9147e3ebc43680a70f66360c79b49d1879e3aba470c89d04c61cec1bd837d0066007c3638993036a1cc438283cf14722a4c4708b590c1e356a4c9c3d5079e16542e68cda91c31b1c13187310e0a227439d837b15260df451c80330dda05cc1e7801f0f0a2dd44708eaf0ba621bc31c8a0d298a064409b92b11f1925b62a98172913b03ec1318173130e25b44d3889d0ef61dbc4d589af0d8e432a44ec26302e60f3c44e8c5d1355227644e897f12da269c4cb84d10062007c26180e710f21b3441e842126b603ec4c3826302e60f3c01990cb06f226bc4bb876d19de268c0f28638913b265c4b689a701f6261c1318173086610841e7801f07a610a401882a3132624cc0728cf113561cec363848f0e62432c4c789d10e1626bc068837f0eda3dec7ac81ff09d2141443a85ed113933c61318173079e31763908eae932725b426889a692db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6545bc86b905ea177c9f5865b118a22fc52f88af21f21a641548a3512560ce4970459f871e2c540d18b79151e1ae417a829302e61cf40eb8a5719da16c42e38b6518fa06f436f84c5095a1bcc4b28b29117a03cc1f790bd21e61d042cf438f951e184c5b286bb071e282235dc17303461cf40eb8a5701f617242ea8b5507b231f2309c1a302e61cf40eb8a5701f616c45aa83d90b762bea1c7c1a316f21ae466e41d78eca1d7c5bc41a38e7a05cc1c781a303ae130c30986090d762a3c07d84b7099a13445948afb12ca0f641798b550b661a1c5b2460989860a6c30446bb82e61d7c0d181d70986184c07d8a87096e13342688b2115e6257c38382f30b662d74343c3ef0fdd184e58a875f161d075e0eb875f0ec22cea0ebcb710ed62d0a0d1c5d10b8a068c5aa873d01f610c421483d115f60f6458a86130b7212c45a18b65165214d428883ef1d6d068e2e2818d071e1cf40b9876103ae2cc4261860909a2171453f84cd15da130c583801f00620f444ac80eb01a216e45a481a31cb1075e2e881730ec21cf436f843108520f440eb83950c262c0c26584b112aa174c58d85350b7227e40798b3505fa0fbc0de932b1a923adc44987431035184e0c6838f0e7a130c30484c314e6184c0ca86868c27130c25b8b010b8a184c343c5d313e9184e019801f07a207540d98e7f07de16e4585439595d6130c57141d782e61d840c6838f061e1cf407d847107b22bac2dc85d315de27cc3048a6f03ae12dc57341d7832a0bc40de80fb07b21aec37e845f072a1fd40eb46098dca10cc218801f0062134436689c10e2e0e741ab928301ce21e21cac55b0dbe224c3498bc905260a545228a6f153209b41ab9144871f1cf401080fb02e62b6c37a875f09862b4c55f83778b8a133456582f787b22aea010c0fb02e60ec4010873d0ec61bd41bb882d099a130c2e281a595f605d658a83d916a900860108b8102e605d41d88b7905f606945aa86b505ee438c15e42f780422e040b9817519060ec45bc82fb034a2d5417b8829096a2ca435a86dd178e476c4ee8ab3071e0a5407b914102e61d2415f85d518bd0bde5bc80fb02e60f6458a93eb117a232485e90bb057a2f1c4ee91db15660bdc2568b2885ef1b7407b839505df05cc1ea83d1037216bc60e81bf07de290424e850b27110af63a4863b0cbe19645208c1d03b706fc45a41a583b605cc1d8817500422e043a485b1183a320c5bc82fb034a0af462f82bf10520eb432f8db50eb22f1c388850b0a4a27745598b29071e0a541f780f70971076e0b983b102ea00845c087490b6230745bc82fb057a317c15f8a4105ee28d40ed86090c760bba304c7f511921fac85e859b0d0e1bca17bc2fb03b60bec3fa88c90de60f541e986b103da433c55942ef8c42182434242bf8e9206f40dd8c1d0cb6290215ec1730b921d220d2c17502e60ec42e3874882eb00845c0817307aa0f4c0ba85cd0d9216cc2e28a09219e2d9465982f7037a2acc37084b709a20a541c58b2912ca03cc8c14175804203ec0b98b5502ea0694659417580422d5407d8175168606962668afb07b2130c58a417580422d5407d85d115f60f6458a84cb02ea259204ec6cb034900860b983d507a21dec15e8021013a265c6568cb320ae36d42e28b350d2e1c4459885d3154227e419f82f7037a1744575880d092e29ec0d2c30901c60afc0d282c0813b008415e80fb0986027417784cd0cb6167425b83ad0cbe36d45e387590df61c4428584d10ba6184c3aa838f11c227d458589511602230454d48e187b227f45a48959163a2a94460c2f7037a1d1e07983ef052a12e2309c9f315c62bb44a78ae715322bbc17b81bd0d7a03cc371845f052a0e2c97542ef813a05cc3bc80fb0e0e0bba04ec1730ef20ec41ea83d30b9a1b242d984d10b8a20b45878a0312be2d7425b90cf05ee1b840de8b211556117c079829507160b3c434849b07de334a010c2bd02e61de407d8021013a130c3a38613105a13342e2859c8c2705cc3bc80fb086610a425b8cf9178e203c37d84d1099a184c2d985c50ccd184e31d861315e627cc5718aed15ce2a6432c86bd08be0a54458cb6b15dd184e383865911160f6452789fd1692256458e86131549222e52389f5161625445808a9b0c271b8407986128e8f13342e9874715e5167657f8b5907b22c6204ec1730ef60f446568cb31496027458d85d302e632cc4fc82f7037616e42e285d1166a2cc457583ef0b3a224c3fa81da80430af40b9877b004232cc52589cf0ba627e40b98cb3195a0f541e985b90ba22cd457586e1101a132c3658955219e03c45508613852a31ca010c2bd1116174c15e84c3111600842e284cd01f616e43098b07149e274c57689fd169212dc17b81bb163a03dc22f83ef0936227643388af03b5184e35d8613113a0f64458489d93e6291444e8aee9163291c4fa8b0b113b0bdc0dd819324a1222e15e81730ef2275c268817112bd0bbe2668af280430af407d8033003e009c01884cd05de262c2e2802107b2130c4c742ef857a13340138429014a222c50e82ef121d222e26180fb1116244c1ec85c51239222e07d80b104f621362e284c314520f6450f475593a60f644e443a995de16f44f9436186ca290a15ec1730eea0ec40138429134e1d246418377109a276444e888b155e1c4448483a91b6a) (ReplayFast.packedGroup 6 0x305403e928313f609a423f825284bf027406c830f220e1b9407d818d17ea075c26182bd05de097c0d1809d07461b244c9928311d90bbe372818d17ea0a2410a847f03450af604e830f01b2009c21489fb0156190c052425384a60afc1ec8a1d148a27cc15e8a6e857f293c4fe8a29057a29fa129c9f5148e287c15e8a7283af130c07d85cd04fa068e48e890f07b2244a06cc09d061e04a40b98033003e009c01880d903ae441c0d1827d04a5068e177864102e6036404e812903ae0c3c1d183c3220e1b940c68bf503460bbc26586cb05ee0afc1ea8339003e00c41e880e514fa264c2ee855320ae2554179871a85ef0f4c1ea86cb219e0f441b581d306460ad423f85dd20ae154c64542ef82e603640d189b5013a0c3c09481d7220e1b941d183c3031a2fd401982ef08fe08542e6933904d21b24435840513450bbe07d81730e0e1ddc167c78b1605068e269809d061e131c0b9812901b2075c1d183c30066007c01881a3057e0db41b585d70b96039c0d8883c857f29ec3bb8a8683470a8c04e830f02e604a406c81d7220e1b941d183c3031a2fd400f803101d6068c581895501a21c844cb8a7d064609a423f8f69032e2cc20d1c77709fe2c3a06cc09d025203640d18b4706ba131c27f8b1883470c3c88382830ba2243a06cc09d061e10240d182bf0b8a0634372809d025203ec21984310b3a2a4c365838f01b10afe04e81730066007c0138031220e0a0c2a989168347102404e830f136e171409480fb034611c41ec859d149e0e8c883885d078609e44fe8339057a28a20d1c409013a0c3c4db85c5025203ec0d184cb0b3a291c1d1910710ba0f0c13c89f50672287c15ec2f112b5068e04e830f136e06343728129057a174c4e081a318aa25a44a089390672441c178895b04f224f215ec4090b8a063437280fb07aa1a5c365859d09ae2b920d1c2f3013a0c3c4db85c5031a1b9409485d3138216e462a8339057a068c5ac8a4f220e256c13c8a28857b283488381d9850623d20d1c2f3092e03760dd81bd14a50276094802101f605cc1ea83d315be027453580dd03462b1c3bb8ad30b8a16e41cb8acb159e253417981d907b22afc36590cf0ba62a5c4f883430a45076601080dd03462b1c55d84c709fe2afa0d1c0dd004202745358c1f0042068c25b8ac309862afc07d83d91596173466c89f109a20bc43f7894c8347130c55f837701f503760b9802115ae1dcc5638557004205cc56b8773158e027453582f50d7e0a4c0948adf0a1614942958ac3138603dc0d18a97068603744a681d910520afc45082bc857f008456b82f510c643e422e82bd89822afa0ecc02115ae0a4c17a81a3152e076443488c7250d07660108ad701ee1b740b9874902522b7c24e83ef159e35cc32c82ee834703dc0108ad70dba05cc3a4812915be0f541e98711219e476c6da863b0cb2290460e8399037e1f04167888f10d222d44508acb0daa2afa06ec02102522b7c0b98ad70ee62b1c2928ac30a56270c07b850b013a29ac17a84c5121a2afa04ec021013a2b5c35981730ee62b1c4c3802115ae05cc0948adf03462afc06e8829096a2b0c0ec86970dae203c56589c301ee133c4a683010c4a243445e850b217a0af43a941d995ae20a425a8ac30dba1d2414d86e707aa0f4c4e090cf0df62a5c14a8cb90baa16ec5658c5f183a156c17f887f085d037601081a301ba2afa0d1c3cf07a6038c30640dd80422b5c0b98749053604a456f86e701f60f541e983d915961b5c2e489c1219e317c54b82bf0e02231445781a3129a037418382c1031e4bca0d1c1730e92172462f82bf00422b5c17f86dd079e35cc0ec89c3031e323c33e91a0813b008407d8173034602745698777158e130c25b84d1099a2afc561894d15760f6422f80f3159617342d98cd913e22b3c24d82fd037a227204ec0fb0b8a174404e8acb05ee2afa1cbc5c5159603ec2658abf07b2134c55d4323944a1ddc516425392461ddc48b41d796ea1ddc5a341a38042261a094c02102e61cf40d181d714ae04a43ae8ad70d7605cc3ae861304a60f141ad89a684a705cc3ae8613078a094c1b889a684a705cc3ae8aaf0c260c8c5458343072e1afc14986fd0dbe0f4c1e88a310ec2296c1cf865b136e2d8416a82ed06160c3437a8253140a2584403863b037a19843a690f30a1603cc2558b248ec305cc3ae8a310e8707b455746f585da0c2c154819114091aee0d1802102e604a43ae8ad70e7a075c52b818d0066007c1c78aaf0d760db494183c50b3e09e4141827f0dae28c469e8a55036248aa35dc1730eba269a309c283124d0e3e181839d06ae0f0a094c17303461cf40eb8a5700422b6c1c7812906da1aec1e241298dea05cc0d1873d03ae295c0108adb071e0c0c4db8ced0c2610c401384290062155c25a853f07424de41e383570506028409446f582e6068c39e81d714ae008456d86bb0645184e3098b1500422b6c1c7817303461cf40c680fb18fa0f645aa86d70b3e4a0c4d546138346008456d81730e7a075c52b86130d770a0c49546138e7a06340108adb071e1b649ed859f886610c4172839d01b10e3e0d18b7900422b6c0b9873d03ae295c54782f5071e0c2c2de8b650b922d549f588bd217a2f244b88a5e871f28241c78b1503462a3c0108adb02e61cf40eb8a5719da167c2608a0916aa)) (q (ReplayFast.packedGroup 6 0x6a4563460d8da6240a304c29b190226ba2d8c32f1215167e197890b01361dbc2b6c2ab125d158e3c089268abf0394247432f865e23b2291c5230ed61d9459f452391f62cea27ec6c719010cbe04d801f00620dd42af8173238213f4197852325064b8c1e180eb061e223449789270eca1a0c491455f906a026a291c37508620e741d08db88a271dac0b944ff8da2320227ec09b06ea47041978142892f10cc210836f127e4e5413283c52092470222ec9bb0e6e29da217c7650efa2d1a202c0fb0b8a13340d143bb95561d9455b43979a5e0804779438f89fa204a1bbc40b1d210dc61ea83d3053621221aec38b119d0d6e7638eaf23de397a0e3c3d507a2071a1a5c30105f22b5a1a2c3cf07a23ecc7d8840b1f5d0086010806115b504a6030812917010d0e3cf83ba866f18443078b548647144c59642f7831e217a06ccd2901b10bce2a086c285b71b244c942bf85e6117215ec3cd0abd0aa6220937484ff0df48bc42798b1a296213ac1cb0ac509c6022919284b3099c12c424d849a2b02030c71900c109b63408dcc84d30b945e5425f840a53a20edc2090ad90766339933c83af41bc91c40d9809e41f204ecabd14c9026e4958061813a05cc06c8061137e026c14181d68137026c04e817301b201844df8ced10ba441c18183c506720bb416a83a323b207645028a3114b6256c54541d98ee61c6a0ebc033003e009c01889270ee6245a04dc09d02e6036403089bf04f24d9c680406181360274094806103ae0f140ec835b135d0766094809d00c2026c0eb81db01f62adc4d7825f073e26dc0ec82d51c26094212fca3903da298a0edd367135d0186030809b01b2027412f81db26ce344a0edc09d01360364030825f04ea0f1415e81db155e28c40f68a5a83b7027406c80610136097c13a91070606217417686b3013a0f1419c8061013616ec2e386f314aa0afc45e88bf0d0a42f487c863b04d227fc0ed89e684d3338445d82a91505097e42e8279050609b449388f511fe23e42e386b31726064c48e41d9813a0f1c16c83c5031a10cc218842107a64d9c1ad87170f4218da0ebc283125d026e06c809d025205cc04d83a303b21dc40eb8a872506299a0ebc1d900c205cc3b881d7099e257a0ebc1d900c205cc09480d901361dc404e83a303ae0f0c19c8c3d04bd075e0ec806102e603643b881d7013a0c3418183bf12be2a1c94388bf21f2097c1a6890725c2248a12fc911194107660b980d903b2319413480d9124e05cc06c81d918ca2db4094809b013a10cc210827e83b3036404e81d904d6249a0ecc0d916da02740b9812901360e8c37380fb078a0f1c168834b016602c46178e0280c3036404e812902e60f541e8806101360e8c0ec825f078e0c2c13486ad14b509a606c809d02e604a404d83a3078e0c0c5458021061610e417683c50672256c4839367134d097e06c806103b202740b98421003e009c214825f140a0c2c13e897104e202840438c5884bf036403081d916da05cc094809b013a10cc21081d504be3194134827f84ee1b6c31a861104fe1d0c15ec3a30e220cdc1ad857484ff290c7518345155d09a606c892684bf0f541e886ac83b302740b9812901b2018404d83a300420f541e886b30ee2075c0ec83c30672097c50182ff04d21ab4632426982e6248c13b86db12b607b4543838f1555097e04e81730252036404d83a300421acc3b881d703b20f0c013842904fa25c460a80a118b107661ea83d1190a24a40dd81bd18ca415c5ae41d782e61dc404e812901b2026c1d18021078a0f1c19c8303190a2a1c88f890706e2299a04dcb7d0ee22dd2030c0d9013a04a407d818d00c20c2c13f885d0b7a25c41e38b7d16d2298c1d0839d0b3e1b7435981bf13be2adc2e4859d0db22a4c17a8d7304d1018606c809d03ae097c2d882bd140a27fc0ec86b30dba0f3c1e99107078a09d4176830d06060ce44f3893913d606fc14986f3117a22fc03090f91366026c22e880f019a27d434b848e857b16c415e830d136e441c14189270d66037449442bd8b620af44b082fd0c260b6a177c52509b50b6e2d88b61037a441c1e2827506060ce452d8a8b0d7e256c92c8a31031e01ec3108d3d04590af6359899d0d660af41368cdd14a50af688383c506060ce413a8a3d223e28441b8897a84eb441c16a83a323b1097e06c809d02522df4506825f152609d4531826d078a0ce488f8a3906e226ba13ac12901b22df4359899d1419097e09480d916fa1acc04e830304e9075e06c809d0252075c5be8a0d0d66097c13ac9b7133a298a134c4c512d1097e5ac8b7d141a0c3418189691526327c0ca88c50bbe22bc32d869b14c5075e06c809d03ae097c04e80d901f609a403d80b314aa09d2134c3c50672075c181892711ea2474a59890284bf027418182ed04f20a0c13683bf148623d447c88ff12061fc44ad41d7936e441c13c8283124e23d448e88f911fe1acc60640d9813a04a407d830f01b2130c0eb85c5099a167488382830345075e06c84c3013a0c3c372812901f6075c62a83c305b60e8c4e086c9099a16720ebc0d9099a075a129cce113fa27ac0cb89e283af0364261809d025203ec0eb860906ba167458c8a930b9a16cc25b84d1141a2da4596896905e21a1a0ebc33901b2130c04e830f0dca03ec1d19107031a2fd40eb825f1202) (q (ReplayFast.packedGroup 6 0x3dc0cb817903ce056c53f8a6b07b229cc182828102e50c1636886e70e0a0bd41e783d3111a187217ac3d507a6184a140ca870efa29ea0f3c0f70226074e0c684fe82b71c1407b819702f2063427f870704ae0e8c0b9877d059e4a4c04d82a309b64b8c841833906e609f4129882e81ef068c0cb8281060a008404d83a300c22de417a836b156603dc97089b9146a0d9c0e940f780c20e8c151843308420ce41a3863502b62b9440780f713b9056e1e791a119b6079c0f283c681ef0bd421983d50a16149459480f7105e24340c78b150daa056a1b5c06107aa0f4c38890cf121233e494986d50a162774594873716290d1e030809b04ee4d9c4d54305832e0bfe4df817285030184547802106060e8c37383710e222acc0cb83d507a205cc140905718ca0f0c1b581ed120d0a06181809b078e09f42f0419781360634140828300c2065c19e8b7905fe2a3c181910685ff026c14183a3210601840c6833d12ca0f541e986b9250e22fc87c82ff219e1b5458a8a4306720afa17fc09b00f6018451a87f110ba074e88f8a08832f0a04030809b05060e8c841807b02f210cc21081970c6e28d44b28b7916aa0c0464f83d90d6a22fc58a90f903a62a3c4a4868e83a7026c03d8061146a0a0c1d18421003e0c0c9b886d90782022c77382b503a5065e04d828105060e8c841807b031a05e464084ff0d621b4c0898819072a065c1ec83050c1a28a4943830101a20d043ce419794e62c1c50f8197068220ba140c18d02f20bfc0108c8109fe0cf483986d30eaa044c12b8347050229cc583898f04fe318c50f428182f20d1c17d86d30d62026c1ec860d0de620bc0b888bf031e0c1487c86890722033413f8253050236aa1a3c6d3092e0f645398347080a287a24bc60d068e28a4202c27f07210e5654d83d915490e464c783d913350bfe0c682ff067a008217fc14702f2063456583d905fe2afa0a3c18d02f205cc6418c8109fe1b3c0a383d916061e04589433d8d9e320217fc4ff00410be60c6839082f3063417c817905fe0cf41c8c4fd00410cf60bc82f915762bac1c88af685ff2aec5758aff0ede05ca17cc17905fe0be419e83a32106063464086d10d8e137a19ec2f905fe05e4575803315fe0cf40c681730ece2bdc37285d30b8a0e541b791790f6d0e562108033003e06cc1e2837506e6306c6278a1c867b2bfc0bc8aeb0a262bca189c08b01650be617f809b04d609dc5228a1d103207b454c417982f22bcc1898af705f22bfc197c76502e50be60bc8af305f20c4c57b809b02e61dfc55d827d0616441a189c31315fe01841558afa86270be42e08aef0dc20c4c0bc8af30136018457d84d1129e05cc2e684b70eda2bb45738abb01e609f41c68497078e29145378389037e2f24149885685f30be417fc06115f50be617c8af702f22bcc2a0809b0866007c214803109a2253c0b984c3072a0aac57f876d15760c3c24b89fb131a29bc0758669148a2a6406886451eea07b413b8a1c85571b1c15542f982f21bb42f1817915e605cc030876515f62bfc0d1c6cf055505e60d189f305f22bdc17f809b02e6018457d817915da1ad437988c5115e0cbc19e86230d0a177c32c8aff0ed22aec1d4c37325c10cf657b89f315da287434c8a450cb6177a197c09b04de09ec52290b914390be64f9809b031a15041ea83d30dca171425b839500c22bb457386c115f6117c36386af0e162a641798abb05f209bc13d8a4503da287217cc06115f61b940c683d507a61b1c357870b15320be43118c1b143a0cf474542f980c22bec372818d07aa0f4c36386af0e162a6414a86fb0b8a2bb4342863b0b7222c2179c09b0842007c0eac283078a02cc1ba83730115068e0d185d315ed068e2de809b050206340308afb02f22bb40d18abb06160f1433683c70d0a0b9460d41a38d6a018457d817303aa0ea404d8281031a0bec3b486f315fe22f445f927d190242f487c8a450da606fc53788b515a218ec50e86230d0905e604d818d08421b3c30f859f02e6320457f876915760a0c8e080b326b60f12089c1a31625026e19782f305f2044c489818d01361b4464085b102f205ca17cc4c30809068e57b83d916a1044e23880fb05f20bcc2b684d10226068a2b6c2f905e6188425b856d022611c42d880fb02e624742ce83d90ed22bda2b6c2f301360f4c1e887050f99044e2d881730226026c367856c8c430be4238832f05e6101426d4305929e0f644ac42f98b620bcc26684cf060a0be417d8960860b026c18286210d9e2472310c5b1065e05cc31087690b8e2d42310c32f031a026c64085c716b1183636786d314fd0c1636085b1065e026c306830501a224cc4b0827f0de624f445f90f915a10c1630680cd0ace0cbc04d8033003e188454586d3134e09fc1bd8c1105860c140d8462182e616c43b4809b125e23b4481870511b918360c6809b0c42249c320860d190119060b985b10ed224ba310c9270d8216c40b986f3117e43e41db8a68865f05cc179832f0136242c49186210efe41cc49388f109a205c44734625926a33da310c173065e242c491876d125d184e14d86d30d5d183e38294a287231e040b942f385e605ca1c5c39107162ada2cfc3d5079e187c2ca456381c6074a179c32f05e6242c2b1891884c7098c5638ad70efa2b4a179c09b0d8e167c48c41a985e6) (ReplayFast.packedGroup 6 0x175c31981970326133c0ba41938dce05cc38282f5003e00c4075819303460c2c0dcc9a3134e1dfc4c341a383460894059809a834710cc21481eb2316070a0cbc07d02d2175421984210b9e18cc0ff840908e213fc96682d105ba02046bf822503d505a60e9807d086210a40b484d3097a133c0ba867d13962ba429b417582e633ec1314169834605d4373870505ea094c018801f01d605a40c9c09b02f30df4828417580621b9c38282f5003e03ac653807d081205cc7d98f610227440c2a7936c81e71e4c777407d813a05e404d843308420f440e2806100fa04a401082810e960e8c1878a3505060f0c31a8b7106da056c16d833680fb01f40e2809d086200c4079830f06ea4de440c813102261cec00f8031032e29c2089c0f3038a027418786c702f2130c25882e681e7027417c809d02e603cc0ba85d30b72044a0bac2fb0139044e0798033038a044c00f81b102f20274363807d0dca026c1ea83d30bba0634357870b02ea095c132838b109a12dc2ab850b11c22c1c4fa888b032609bc1a24175813a1b1c0798033038a044c00f81b107a205e40b9809b086210a42618563096214d4129829b02ea41540ad8681276607520bac033003e06c4341834481e70714089807d02e602740bc85cd0b8a16cc0ba82ab0352130c37c8173035212dc07941758dca0dec64d830081e710c421481730352155c29f81230a161b1c372801f00621cd439d86a7032e03ac09e815902be0bac0dc8175129a2b0c55f8a6b13e2286c07980d10d8a064487d4175871605d43b68a0315562c845ae895f05fa1d1a0bacb69152625a45968a0d05260bc407983ef0971044e04e809b06fa4b840ba81130c521cea0bac37d02e6130c80a870522f206a2089c09b06fa4b8404e86c702e60634640827f05e501f60308173038a02740bc8315099601f4089817509a212fc14086290c460b9c16782570f061c1a140c09b0252008413b874a82eb02740bc86c70d9205d2089c07d013a10cc21081130d8e1b2431b4113850201f404e8315038a05e4219842109a212fc08982e7831a10c421483d106ea32049bc853504b20a6e75f840b1d6d0a0604e84cb02e6071401086c709a2063464082650b8a06a203ec09d038a0a6c03e832305ce0a02191c09d09960184372817907aa0f4c0c6883b0d5e0b6c363817485cf0be404e407d8dca026c1ea83d300fa02cc13b818d00421b1c357429b813a132c03081c502f2026c35386970502320401081750e9620ec13b82da8503027426884cb02e6071404d812924f209942e282db06024b840d44265825205cc0bc809b0b3a0b3c3b5876f0e0e095c1ba92ee838b0a6c04e8265038a0b9c140830188fe0b6c10a80e285f706a426182f285030274363817905020e42179c17904ae1c1c3b6859c85cf099439d829b813a099436381c50dca05e41ea8033003e0f4c1e8818d0d5e306c0f6829b0e16174c30f8623036630941298e9f08163eea14dc173013a09943638c8103da268c4c3876d135d07b637286c707aa0f4c357870b1836026c18789fb25c225dc4bd81ed1305099604e86e501360994094802107460c3c3a5818d05062fd41e14281879e007c1e980310996157a132c1c5013a05e404d83d507a60184094802107460c3c3a583c304ee0b6c1c281750d96433a0e2c09d01360f541e983090d9a01840e281290042433c3a589fb156609dc61b41c5813a026c0cb90550dca0a6c1ea83d30d9a1abc38281730e760dbc1bc81c504ca261c4cb876f135d071600f86cd02e600cc41e860903ca18e44c3876d1345065e14d86e5013610cc2108c1b2322321c5fd90490165044e31b85c50c6903de09b8cc881c7384c058809a813b03dc04d8027085205cc089878f013a09f41c6830b078e0e8405280b0813b03dc089818d01c605cc04d878f025210cc21483d1157a065c1e2826b22fe2d9c04e41978d9e0f541e78033003e0dcc1b78c1b2199044e07180f702521b3c0b9861f0b3e172439d8113028e059613f837b19b5051e4d789a70ed2261a089c73b26520dbc66d40e381ee065c18080f7032e05cc3c7818d02260f3c0a386d107a6123c1e88179098a12b4140809b08620f54019801f0852155c29f82f30bbe1ba4357870b01c609ec3408683036216bc39d815b05ce0b845c2856f02ca07140ea40e38136007c05980b11c26188c5648bfb01c6094c1a242f38f1e03342de82fa832f051c07b843308520bcc2f18197071a19a2182c52316fa10bc5ba4301835a05ca17dc30105f62df44b08b2516c20d2c07983ef0ab604343e490bd2176166439f849c85f71ad417d87690de62cb4182896886032b5c561894d01e60c044d88c9e8503051c07b8b51050205ca182c8c701e6436c086428196b21da43b28acb05e62d3212cc259168e0c8c4ef425984b2273c28889cc84b3145428c8b1a83ab3f5c2058fce838f09640d8414781ee04a2089c0f7025205e40a380f70b3a044c04d8421003e071c0ea8256838f1da40b941978bc6071c2ec4147822605e407b859d065e1c1a07bc0f7032e051c2f1809b00420a041d1827d078d0a06010830b0bc5056e75c840b1d81051e07b81970dce10cc21083cf07a61c1417a814702b61b4461487350c4a123a0adc17302b603dc0cb81790e0e1dfc0894147828e056a0f3c26302e5056e373870505ea)))) (q (q (ReplayFast.packedGroup 6 0x4b220d9c20123ad06b610f89e8835302040bc41a5889e1bdc37c8269034746ac1ac4173843234942b9868303ca05cc1258936832b4534220821f209207942b985870bf606520cbc5930c61065646e81ae832706c41fe82750bb50626394944d0c3105e600f804909de10fc035824b089e10ec21f8049082a466c452870f22fd05d6429882b13d905ce227867d0bee349412586690e0a0b2c8864169836206bc0c486d90d5d059600f80c1009a00d20a3c29705321e32094c4e912b9048e952823a81f7083c15393f9178903ce4138edc81d70ddc74740e780ae4614001915c81c72a345bd409d803e072c0e880348137007c4fb906b0ead01f687f8d8280f7018c9408449046a1194203406181da1324072401f803e03ea013c05721b200860a88c7a803f007c013802080674a2491283f68063015c5a9402780c2009c00f803116f2131c03e4031803e009c376809d006217542648a0912ca171c5aa8533118a22bc2dd8b65037a00cc9b889aa8067007c5048b55151e0654a6940318dda00cc01384c309820272013c3b1003e009c1d1807b01c600c41a383c7078a05cc0308a3506060c2c21c83391aa500ce00f82fe8063038c00f809b04fa09ac13b803300c200c45bc40e3803e009c030874b0f52038c269807c81c7026c13b8a35006609f450482f704d6297c58a896505fa4e6c3f690f9055a2a3c1b689aa80f7009c00f809b00f60a0c03080e30b8a17440d240e380c2007c2198421013a2de42ea85c70c6e1a1432f803081a3034432e4033813610cc210828304ee18d2018ca09162a297c51a82f718e9009e094801f80fa038c013801f01ce05ca00fc0eb01360dd401892ef003d00c6075837525ce026a00fc0eb06ea0f140c680eb06ea026c01380e300fa10c42108033003e10a4018827702e60c1437286c7061e12ec26385cb26f214d493181b104b203cc74141139ce644c472440f3831e074c9ca825281d703ac01380e302e626bc4cb876b134503ae03e85d1004e038c04d8421003e05cc0d683a905060c4a073c1a90ba206b206ecf1b00b23c4a013c07d01c6009c06e8031099e007c26080e7127e13340b440dd81c605cc03e809b099a009c3698563086210a425a85570a7e22b4089878f06f61cec2ea85bb0d0602c404c8e8b01d603741db8ad70d6e24a2075ca0d140a1da44f8402780fa133c2a080e308121c6404d8431003e10a40188027099a130425a80eb02f205cc2ab853f0246051c19c83750f1e044c0c685d50b76171c0b2825301e6306c82a826f02ea2a2c5578b7d14b628145a88b2516c20a4c36287030c96117c5b54175905e29ac3b48a92828f048c0b983d10136108409e873b02ba02c4341923715aa20cc1a083bb155d03cea1e8d9c804f01f426780e3004e03cc38584c1131e25fc4c389330d8a065c15f90f9117e13344d38147259d03ce0c6802701c603cc0b4c14702e5044e58c8b130ed22afa079c6e50d8e2702013c4310062009c40c812e804f108400f809b0752022c0c6854101c601f420487190866009c0798c1b05b20b941e38cf705062b349bd863281e7026c0f683a902e60f141418ad510660ccc21083d1246e0d044c1402782e6026c2a080e300fa102438c843308420f5400f802708520f4404580b3050609f41358cdb0cd2074c1298169014a133467b85db0b5e0b549bc8339022603ca0b4c09b01660f440d140e380fa102404d84210066007c013842907a21b9c38282f502d205d40c9854120e6038c8e0818d011615d419e80b3036a09f41358253014a068e2d68eef1dda3b4c76f81492255038e0b480e306721cea071c1930e0a05d437382f50346038c2ba81b281c7068c0b48705032630a483986e705ea01f4218803106d204c407181c2834705cc0b4870503721b9c17a87331d463a7c367891b0345070e00f80310276133c07540e3832605cc03e8541037205d40b486e70e0a0bd420487190842007c045873b21961bdc07181390d9e4bdc08981c51d8215bc5a88b4d0efe2b2a089c1a308aa214c43781130a0a13a47ae41a38cee2d345b68a870ade20ba0c9c07d0326175c04d81b902d2038c13e81e6832705a43828193034605cc19c81750dce1c1417a81c283a70f541e78460837305a439d81b902ea1b9c38282f500fa17540b985d10672070e2a98a2514f627e488f8b3e837305d493e86e70e0a0bd403e85d50b8e094c0b98cdb031a13fc4e085d10cde1cf420487190862009c21480310a8241cc25a80a503460ce40dc837506d204c42ab84cf0c0a142c0e281c315b22b8456b41c59ece51647c741c387a2116c429885910a21d1442587b30f0a10dc417845c837315040b9873d0842007c018808b01da15d4079845b10b2212c3c483b1036731141bf41a382d21cea0bac1690dce1c1417a807d0812026c019801f02ea17542dd85c704f606cc115809b04f6068c03d81ff0e321b9c38282f50cde063427f8339133e070c018801f01da00cc0d9847b0371070e5398abf160e14bc4fa41b99ee6506c7b041a381360df411741978676260a0bac1690e0a05d40c9c6c70e6105d60ba809b02d241520bac17302d2026c13b873b06fa06e20b4c6e7013610cc2108027085205a4341818d17ea0cf4307863302e609dc10f826104c641cc05280ab013505a603e8433084205a42e185cf0baa) (q (ReplayFast.packedGroup 6 0x15c4548e6b1d1a1a046a08d45079a079c72b8323054e00fc10281810fc61fe441180150332501c1aa80b718e5079e74d813305e23aca0e5c2051d1a1a0402b88a91cd6086c0e541d7879a138c90a9100839704dc1618c34837b02040d480571d5e072c0de8ecd1d2a301c0d98ea28397015c0468e730226470c204829f1cbd06f604081cb037a3b1a0e5d1010f6a21bc0eb41bd9ac206f20d4c0570aa239f474288a91cca39e46038e7b0e52072c74386730bce4c9c429886f105606a20e5c0571152399473c8c071cf634cc03585ed27c20cba0d4d4d10af618520bcd455249103ee2a88043079a08ac14b80fb03b24c9c4298851105605e40d48e3d1c72301c71f820f0d5106a63fc83cd00b2399c34590c51d26138422681d482f338ec02c8e7881f7012421f855100d6020419981a910a6227c9af84090cde4c141f384710ace072c0bc8d211c7a44548c38e471c6e138c01f850310ea21b443887e720de1f148ee8e39180e03ec71f41798aa20204227818103ce05e412581b883cf10fc8c3804908120f9c0358d391ca644540f3803f1d260c0473341cb887e3a5c72581a7230e086c73081210e52072a0d4c3370ff201ac1e68081030208142f69407253a487c46d8235063206a469091151c8d06a619e94711aba06a4749433d9cce34b40d443378ff20f3474b8e4b014e069c0ff81810bda4a7490f88db063239d44438ec8866738ec6998e87035239e2197d1151d050a5e73e8e41052e3ac402c8e8c852f020414b8e571d1a0f34043937315ea086c02885ed024248b49f08e6b02ba3ab214bc2970647214c182d35f058719dc7594297879a1fe4746808703fe06042f68cb7253a487c2708319234a39aa115c04301023abc7248d611d2a01640bc8ecc83af35840358415222a4c148d48ec6821b04cc06090ad052d03d622592cb12e5010e20592b3253e214c3a28043011a015c870913117f2051418293ad1cbe044c9258ec680874a7c42d87e110a220fc429874525661544115840b079a02041618043275a0f7423983231cbe39240538087089e4dcc57a832103fe01440a281811d460fd43c681d701ea05ec0bb87a3076a1f2c0864323a53e214c3a293ad062b3924183c0591d990b0e94f885325660f341618e851ca238ec57a81450bda379446d8e65268a3a0a161ce3b00b23a1a115c40b256608ac161805721c244c45fc8145060b3944741924b1cc90b0e7098f3484574a7c428883f0f66214c3a28e1308160f341918043275a15ac1ee8f3f00ae438483a814d255e4aac0a388a10dc206fc23c886709ce223c40b85ef0b35070e0838306820b2c5c13481428067070c1158033020906961828e26820b1a0c2a880811a36388c71494ef082a10f42c291871f82417471381431c3e121c15382c327de3142019d29f10a61d1442892b30816070c341822b0aa20204711804307ba11c418a85f71c3e00cc70e805721c244cc2258e2e8067346c20586830496113c54492170b2e16a439e8033108601447178add034a041408891aa862b4a7c42987450816010c1ee83230ad6214441f87b3079a345468c8e3300b2387402b90e120ea053495792ab08f2191c273881685ef11c420482f6845708ac18a432388164a7c02188f68457110410f909b0cfe49d43678081062617dc0358551079a43b4191857705f6390475684e30456440218ac21f0d0643b418a83231d6236fc8f48e40864711041e6840b25664a7c42988510e8a1ecc41f832300860f7c1ee85670ad618cc2f2921f065e015c870814d255e4aac0a388170dc2139c23c432f9c6e302c71c43239c7639448988c0b1cc90c5602c80a723a6011475892b31cc10bee225829905f50c4e10f8086860f11c41384305913e214c4378c671c6903f62d080fc86030f348ee80b911021f4c1f8879085ff45c48e5849108e20bf6083903c85f7112c964908905010be623882f78e32474217ac68b1fd9070e0e18e2521da3a3215cc5970065070e0e18e2505720bce9598e5285730bcc335844100d617dc205867d0aa24a7c429886f0e8a0f7c1ee856708e20ae438c82f52706141427084e90502112c7c942f584e228cc183939285e7010c73c41c3a56639e47298e25253e214c3fc88510cd63a5c74582f303fe070c5b184031cce38f49a28e9285e719ac7458045159204cc73384e9044a3a62178c6770e461cec65242e7884e234c303932e85b319dc16c42dd973a53345c542db877e068c484427b841609ea16cc54f1b650b563d9885116f5067e111819f0c6d0b460a2823516bd0b3e93582bf94ba214c1a9401f803e3f5215ec01f294d0ab600f91468383007c0e042ab803e11b20d0c01f03410a6600f8708852f007c84c4293803e4602141c01f1af90a0600f843a806b007c01a427f82862e6213dd40b112e2dea137c8790bb509a627a94ab162d0996111931884c708045b141cb8bda08040e5425f8ffe251a12cc5272209095e44c920884a752541ed8498847711ec1e5886f0e8a205c2838b2b0bca4832117d34d08a908ae5cd87b4844b2dec392854f269907b67be8b4083d7086c04341e7803e13dc30b41d582ba097a0e9c4e30a8614120e8c1e908ed072e3f48d64838b2a5463741c38be213a418e87ff057906f60358081222906e6374916c810f4dcc00b844f014e1a040d58087084a) (ReplayFast.packedGroup 6 0x15c40ce437182623e821b5c0391d0a207472843698bda0e3c5ad42f18a86138c01c892d26624c5c33187a685a34ea499742cf80ae1ecc41f809105a247ea0cac2cf010206547468e791d2a0bc421e89e9007617dc33e862f03fe01d438c87ad212210547e083e708e2142400c835286cf17dc21e858505420f8c38c84710a110d6621e85850542369c1f143538cfa17dc21e858505420f8c1f386d1003a03f417d88b88697416426b43378e5226b2167c195059e39e2197c2d91d310c1e038802787da009a182c7510cd10bfe2a78eb285eb1cec64b42f389c6150c9a6932e85e3161474a42bb8e762e7215cce8704020482156c1211c7d00fe01f80b903020c743c887d31401096602b82588553086c09c8914853f1cd414bc44b0551075e27982808397113415d41a584464fca05bc0331799009e00a8027016e072c04680ab03ae069414f88510f6641d411a8e250d02079414485ed03fe0cda0d2ce3113d22ab47838223081211c40d241d780ae15440eb88a91c5242cc71092b3253e44ac8708e1f10a205147179077107e112c27a83f5161215620ebc0571c5242cc718913121c217dc33e8e211c5e0bc414141cb802a009c05b81cb253e227c9af8e2908122ab414b8e308397005401380b71c3a005401380b70396075c2c68851107e214c1e6844f032a079412582ad0b2e17b465b88db243e13847178e2102ba51c456e802300a228ac09583f906c2513a156c1e50d02163489a41d79c3a214c2a883cd03ae1a041258e2921664acc2f68e1f243e236c7108e2f02ba51c499a8add1486014415c866483af180c0eb41cb802a009c05b8e1d002a009c05b819502e638c20cac015004e389405bc2ad039606544c48681042e154430182f306721ca410482f5253e02da17ac72903ca214c4288823165e1ecc2b3907525ee08d4151949b050d0bce179929f06090bce17981e50d02085c02383cd10a6214465b87b309c241d48fd8235028a0a1c92482f51d3604dc096812b06ae500217ad2b305e20da2179c05711520bcc94f8e6a85e7015c45488530e8a39a4735840b256608ac72742f1884a107c2058bff253d0ab60e581951312015c45483cd055a214c4288cb70f6613848fd81451d1a399c92482f2855b4a7c74641958396020415689890386065494f8e40832b17b41e6885310b621bc3a2921f0fc2065472042ad9312072c3018e8d1c2638f2115c1390085072e4c49325039608ac2058eae8457015c04690e104563b1a154c4f30bfe0a020e5c1cb264a39220e5c98901024c9460781c3842e021a013c0150396009c0e18e1d1c66154417f425b86d615eca6841c39312070c2a882ff0386015c4548eb10aa2015c20592b3225643840a28e751cc2492c76441c38386392a129d0ad05d5070e71e8e410aa24c9c42d87e110a61d1443783cd03b206569598e370816154471c8133146e108c9248145008638fca6881c302ed010e0f28252804f072c00a802700862f04792832f1dad010e00a81cb004e010c7928ed7032a3c32021c0150396009c0214195a3d24a7a021c5870156389410c868303ca374491e828900960e7c63b825a804f262415483cd032a010c1569021004e3d12156c3cd08164acc94f88510f6620fc156805722622fe48709075255e3ea40a28f870c8e46f492442ada53e21442018f4e85530654115c5511c923abc895840b25660514089924b1cbd010e0218f52832b428c0ca80b0839700541e6822b039615441548e3300b24c9c17888508553005411581cb055238cc02c8bc11dfd0aa600a822b039638cc02c8efd1dee138c88d929e8397072c4c486030aa20f341548059264e0c1c17a885085530f3476484e31d6232dc9f641cb93120aa402c82ad03963aba156c551229a161c1ac92b3253e214c428886f06a60d2c09984031cb90aa615481cb204d0aa62a883cd229a161c1ac92b3253e39844298133055239d2115c01504560ab41b3843f06e20f3402c8eb10bda4acc94f8e6110a64d1490f8e7486e3180c7098e8c86cf0d9c156436b8e52304c542436793120d9a1b4cd871ca90d9e2d586031d1a384c70188b6855b0ab44c48eaf06b3428c0538e8c855321bc90f84e905510ab6156844103950ab62a8844d00da4a24429886f039606542c3835306960ab4179435388360aa62f2924d05510d2e1e6921f1ccd0d1e3e887f902350d161078a6c867b1f448ee41d583aa39d2183c0591c25072e1838e1280673a641db8e8a802b00cc00a81cb1c4608142f683379c6a0cce33b872126de4d7a17fd1e9264d00c617f8030865f47943d988512a050c0618c947085e31a2c77e429fa6be0a5e33b8e348457389402c8e3283af384c77b41cb8066005471841bd8bda082411540fb81f6108c9b041a98e5215449af885310de20ac599417582ea4d7a07dc1330182454c5ce404380ae1544813840b256644ac87091311f120514821924b1f550056040804301f606a40de801503962ae404681e7010215440eb820f0e5217b4115840908aa474442984711b522cba115c729009210fc98283e708e2159c4a194d083af01ac7528d3f0bda075c6f041e7980e04dc0588b6e8397015c45481cb157239d20e5c08100ae22a4696806b0bda075c88a8e70802b2ae400a4199a202472498f40b79d661cec33b8cd0802b3ac40e58e9b0e52))) (q (ReplayFast.packedGroup 6 0x9c08083671082036418381d7002a0f343e381f086cf036405a836b1d99036605a83070202075c013801506fa115c3378367125a1e9c26e8d6901b23b321bec02710a6214452e87b3125a040405a91e51cc102d61be802712c60e1422a854108ae19bc08087a7016a22e21c2c37d153e009a1bfc039154d0df600a830703ae29e401383cd03e2214ca33845483e304740f8806f1ce50dc6013892d1ca50dae0eb87c700290d9e0eb80151782397a1a9c22320c90406080889e833f01bc0cf427b9cc209ec731410190a6297408082ef92c6009a137cb571d8d040618393b503ae005401383cd14ba0404724806d03e329744968e5f1ac20474739819f09d63a8a0cfc0c1031a013c10a82b505de51a42c0928c823b1f4452e84e9243e01cc03b81f100060472080c0150432075c53c8f070b260634027802707da24b40cf81e50d06402c692810118ee17ec2fc85af167a09ba0cfca79031a067c16580591cc10c1e1838a5d10a6115ca1c8e95002a2f040eb4307804e258c0eb8027002a01cc01c8306833f3484724819f1c6d0c1e74a8593087a427472942ff842a079434080ab0511075e0eb836706a60bfc0eb8e8d0d06005420481e507fa1be42c3821924aa023401383070156039c6e8923d1cd60b2c6ac896e85ff075c7468015004e0bfc758884114ba24b403b8fff1cad0bfe0eb8e8d0bee19fc1b582ff08a90dae0eb802710a6214452e87b3226601dc83a844b03de234c756435383ae0d4c1b3ceaf004e0d8610585ed06ab0ccc759435383ae39041a9801500b205cc758435383ae3a321a5d3c9141e47b215fc2bf12c50c8e24083e48603494c33442ef999e2cf46e4419f9e0e12342429137087a164c0cf42e794862d3a0ebc6ff004d07562a18d6e833b161c51541958bf6075a068c43d050500662c2843d082a0f9c00e80191f82121c2fb80fd05f60a8205ac44b2231005600a86ff032a02d473e8081060e034420a819d1a660dac742915d0d0616147e0843d103a53bc0188e6520b60f9c0a18e8309ea0a8400d9152833b02d40ca8e7d01a2020471d836b1d0a016403986831d0e1eb484882e681a303440ea80810aa2039c6998e65033a39444b380c30ace16242bc86af199e302473d41d581a202040ce8d331c76394402c844d230e259c0618e87084a16242bc86af0d02092c1be419d80720b6474440d19d0617b410588d30f4e01da018c0570a1600c2067c719084d02d610180cf082a06340ea8057007601d43d387ad0f6642448fd81450aa243d433780b51f8220741b38471277e0bbc28484e10e320a84216898120b502d687a866f007601d43d387b3220245748fd814520ea08d452e88530f5e1e540ca8057011a0c1c1e680ab06020344225818121e202d41918e7309ea2c5c098831903f61794334819d14850c8e9e4917b1cee0c646c840d1807601d43d787950f4e03447634301807601d43d387b3220245748fd814500ae0c8c18091d71d990c061e694f9060239d2191cec729f23b22180c18121e213d48bd831922ad0bbe8eb835485cf10542c2843d07ce00641a98366854b150c271835881a306042f6929d0f1a204c18c80b509c204c457c40cf832a075415282e704061a0c02b808d00760c1c1e680750f5e1e9c3d6882510961ecc3ef909120ea47ec11a8145019e457488080ab1cd63ab427a844b21e2485c75980b50e7a034458b81311d3606761b082690515033e01d80750f4e1ecc8fd814500ae0f342a8915d2202053401d80750f4e051c3d787950fce475c0c090f11bf23e7c81180b509ea04c418c81fb083617cc2fa9309262e1af4231869311661e9444280cf03390b9e152805700760c1c1e6844300e615448ae915b1b661ebc7ce814502a21e5481084f5205235d414185e5030243c405a813119ea2c32152c05700760f34108926b0f5e1e9c52e87950f66214c8fd814522ba4f240c085ed253a43c44098319016a13841b841d5864610540ca818d00760a9402c81d50d063f0423880730f5a42442a8850906ce1c646b4905b054107560ca818d00760f3403985510f5e1e9c3d68a5d1b661e543ef88530cde080c0c081d5089e092c173837f1d9e0c044099309262e1794238877912d619a40be85a10b521d443a781071ac210540d1834b0df20bba180c41b09d207ec1808e7286ff0b642f6929d10260c6427494711ced0b9e01d807314ba214c20a837f06f1075602c803b079a0c5417385ed1d92204c22684e109d207521bfc07314ba214c3d690910fbe1e9c42385511b660b9c17e8ece83c311340f081e903450a960ca8323031a00ec1bf86830b0a3f0421e8d2108e2416c31780730aa21c64152437f8076392416c8e4c86ab39844c88ec8864706541918683031a00ec1bf8e411a8e3ac40398551089e092c5448db30f5e1e9c3d68a5d242e16a4412884b108e1f7c84888530e7a115420482031d660bf40688ead1d361d440d1821d03d24c2a068c551177e1c941db8dd90f0e05f41aa80f101a10bf6285904f2706138c238875f0ef2146c0be849105f90dfe01d805901c63d1a191ceaf24d62974191437d8e9e19a21bccec727923b2a0cac0150dfe06521bbc73d242d065600a81951d2e39e474694f90076037c74a843d1f821614238855100e634e46d987ad20b619bc84894fc86e71c644378500833b) (q (ReplayFast.packedGroup 6 0x183c18040ef807e005474f8307043219fc2c381e5248e49546e784eb0f4e1ecc15591fb20ea051411a827b026103169fb8508807f00fc05e40318a8e0544271805722ce1ee443e851f0e7a1ed4183867f079a17dc5cd8031083e1024077403f81fa0c1c2fb867f007e08740c68015018a041422592c91c8a092c5449471242e16a419382db03c20a1a082c015060e08744f4811b0f5a42443d388471c8a0c1c00a8ebf0cfe113c12592170e7a08740c681b903562a24271904f2706151c23887190a360bc43188d8f09222b7458485b70b6a40f402f92c1050d031600a83070bee19fc01f821d13d203f408d87a70f6606340468115089613d48fd9075028a08d40558b0905160a240e88667020a0ef4062906082374cfc94c8fc4822b015c183821d13d20054740803b022a1bc480c411580ae02341f681f081fb0c1c2fb867f007e08740c6801501fa045422592c91c8a092c54492170b521d440f0930b03450456183867f043a27a400a8e450496113c90b873d059a04547cc8fc52032151c99f814b27a9045639e8015007a01cc3d38847059a39bc8f58ebe81fb0c1c2fb867f007e087400a808d00ae0bbc01d80730f4e1eb43d9883f212247ec83a82350556051422586670b2e0fe424880ab051216dc31892550e3214dc2a092b11cdd00fe01f80bc803b19fc00e40d9a3f641d40a28240817b0054716403f807e0c1c0c6867f017a00762fb82a10b0a10f48c38fc1082a050c1f3801b003a454c07e84f92596416205ec01503ea00fc18380bd1c8a19fc125815d023502f600a8e9f040e00540fa803f060e19fc1bc87a7108e39142278a890b2e092c90b873d017a014456e8ebf028a036205ec01506f21eb484887a7107e0fb405e901905360fda05ec83f07f21b8c24a84931d023a7ca4288d3022a0f3401d8147203e0f34884938321e217cc2fa8727017907d601f8015060e19fc2fb81f517560a842c2843d00de461c20a837702860f9c3d6801b2122454c2158366848308d408d41f5802a00fc02b808d060e19fc1f68bab06f21e9c3d991fb20ea051411a811b06d200f40f8c5ad0de20a6a08dc44b09ea0b9c90b41018a9a374a01fc0151cde005474f83070cfe04fc0fa844b007e3bbc18e820102023b5412592171e3a29441db8b8d184e09dc629410180ae07c201fc3070cfe17dc0fa844b2592005474f813f007e0634301863b1756096408d824b1512485c2d0874f14a209042c2804d0201046e5d58e9f0cfe180c31d8f3900ee00ec4d287af0f4e08d43ca811a84b300545d5807c83eb04fc01f8307002a3a7c33f85f704b23bbc78c818109da0c7410085472866052c3eb87d50fa21e543dc887b03ea47ec28f82351daa1cf4227866884b3005474f83070cfe17dc301863b1756039c159806d0496113c90b8a51048210f42c282a1009a449c1f5829908cd090600a824106f100fe00a8e2d060e00fc2258141002a3a7c33f86030c762eac1bb87af0f4e1e543d9906f1b060964125811ba42e294408d42599a2e3cb201fc141060e19fc00a863b007e0964125844f242e1cf452882731e323b742a3838684e7005474f860317560ddc120c7af0f4e1e5408dd06f063a51cc08d8c61171a309c1cc867b04e622ac60b8801037609021bcd2d700f200ec7e2437780f200ec01c8e5085673ce47a6803b1fca50ca12cc0151d3e0acc01fc0151d3e0f3402b803f00ae00541e68bab04b23f4c7df8f8084b309644e3800321bd0ace76a8bab1daa3d3479684ed056500fe7778f191dba13b401f437197361f721b5c2970f42419218bc77d18d90ace18e92d8817f19f42fb844f259202fc17586f90222161c0db82b3034a0c5a1b4d16720310d9e15091270e3213846d18506865f11ec33e927520ca1c642b38a4c862b16a4a244307802a3a42178c44f028a02641bb851e85df00540738f8e859f05540f642ab80ae00548b38d831f4909ee521921683e305240f641d781624eea080cb3d07d5036627185470a3d026e155809a816b01bc0608034809f37b4333402780de15f4140401583ae00546a8804f01b2009c1e6827b0f5e1e9c52e891f10a60b3c01c82d9293e0c1a027c01503ae354406c82ef0cee00540eb80b50812163429e81010d0207942f184b1009e0f9c211841f03e2015c01384c31cc600e4178915b25723b2a177c2ef0f5e1e9c52e891f10a60c5426c42ef85de0362080c1d7002a35440804315804e03641e6830786d24cc20f8c01503ae35440f880d9004e0f34183827b0f5e1e9c52e891f10a60b3c01c82d91c9a07c402c8ed0859f0b3c730427b86fe09ea183c1f101b2009c1e6837114ba214c3d7891f0f4e3a5c167c67306d24c9a0f8c01503ae35440138015020203640eb80b503e20dfc52e885300721024556804f05e20b64726844f0496163457881e50d020f9c29e8abd084a19a40c690590e9e0de20f8c20b0bda0ccc73141019ca6009c01c832f01b300540eb80b508122ab4013858d12ce397c49687a70f66036476691e501b200540eb80b508122ab418a8e9481b300540eb80b508122ab4013858d12ce397c49687ad21221e9c53a847113223b1c01c804f07ce1094211841f1ac2020457890590e9e0364724805722b60b3c0a2856881b31d3c2388551248a1c7c73940b5804e036454f80d9016a115c9048d6a81b3) (ReplayFast.packedGroup 6 0x1e045e7432d865a0d663c1877d17a10d46020803d1c3d0d362a8850e862f0d3418b8ca30f0231aa18bc783062d0d3664a8c930efe31a21a4cd0d1a161d8c672433b979a2f843b68be6865f45ac8fc82ea865b2f8c4178bba8627290c09243078eba3432152c2a5060e1dfc3b68bf2860f2fac3b48bee86032fb45f58775179d0bee5e18bcd067e2f9212cc2590e220cb40e78b7685e300f498b42ef94864e1c1e442e7988e0b9c687877f19d10b9e3bc87770ee2339a159c75f0eee33aa074c48b01d10a965e78bd10eca2f52120c063048234c2092c1cf04a219a2070c12501c20cfc1a48bb6851f0ebc1d5866884f70a3c143824b015509ce33f82492216485a0e6cc950eca32620d6c4a50a7d06865dd8bad069a0d045f288831785051e0d08c110c6100660a38031039a37fc00c8441035a19ac1138f7f20ca1bac4f482e72062159c38c900f205a151454e41ad806207340a38ff3054a051c0e680310032110410f81ad04e609ec12e900f205a3dfc271832e854b051c0e680311bfe00641898ff284f707340a380311f463d2474f8fcb04020c7400c8441043e30ec13990ab205a059c0a88cae839b006422385a70cfa17dc4f092c9054a01ac2208ac5056609ec03181cc856701ac2208ac509ea0aca152c18d003909062578406828f00c40a38e7f003209041138081088201ac56282e7054909060a38031048239fa16dc71506610176238805c828f020400c8147044e0b6c173c4410bee01ac225828109e219f4964836a85b700640a382270cd6110401888b905b63adc72c84e313d241943758ea90ace1c6453042db856600620a3c2db04820064018814704e63a3a07ec47101f9051e01880191d1e3adc2a184e31c86110410f909b1876159c0d68ea9028e396412e816702a239b474e820121563692139c4410bee01ac2258281052e19fc10f827281fb03f45ab42db80620904040801906263a3a0e6c06b08822b1422385f7224619f40e642b380d6110456282a5888e17dc33e85a71bc5096652193870661090633e82a504b2090400c806b08822b1422385f7224607362d3827b039a013a155c40f25d10a9600c806b08822b1412c806304f7111c2d38c6f080e1c3c23542738c66457c6c742678162427a12cc67d04b1097602281331591096600c84470bee01ac2208ac509ea379a120c01900d6111c2fb867f0882087c5628d8f0532458202ec40f2609006602e80191d01017601880191d6a4e4433e84470bee169c4f0912304b2017400c8d7f0cfa111c2fb85a713c24b2400e405da722090400c805d0cfa111c2fb85a713c2448c12cc25100ce478202ecdef04b2102402e8eaa84b3063433e84470bee169c4f092c912624b148b5904d04da4ff2120c0191d22006474f820d0cfa111c2fb85a713c231bc9649123031a290c12084131262178437c916a848307a4133825d0e5652dc5d28ba706762ea2080c7251bb20edc0a294f106a103460a88100803300640188e7f1cf203446f78e7c81a3111c711803d01a2376c0ea8e3a81a34e847414065a1220a9202ecddb0b590066068801900ba38f422382410a86138c89185a7046a31bc39e91e1082601440328dde84834e8474941ab8a62101a0d1c4910a3503469c8801880cb02442488da080bb006422385f70cfe4b240408afd0b4e4784209805c803b4784032801c80bb0924962801da2d6413437c8d228033017400e801901a1066e2a78ebc81a300c474740198bee113c33f824b0cd206e4544803b010200c40688eb70ea21d3c2d481a305ae006437c9267081230642b387a12292030c72c40d18bee113c33f824b0cd21cf401d8603006218ec2a184e300e6499c3d387ad1b66102442387df2122147c28d904f11860bf49cf886680bb00c4715401d806238ac00e805d1cda390c658929880bb00c4715801d00ba020406880310cfe00660408eb700323aa2068cfe91fea19f400c405d806200ec736910f1c85007600e805d01a203ac93440d1807616b410185f705360a0c33f803100ea1eb452e909110a602ac2a880d11d3a08740628b87026a3962068c0d103562ebca5086270e4a2ed2068c62b0c5a5284392948917d101760188e8f006216b472182030062353401d854300ba01d43d387ad0f661f7c6d681510de205340cd401d806217dc120801d1fd203447fa401d806200747544241806200ec2fb82591fd2150c271867d048109660188ea909c6150c33f803b0bee090612088ef00ea10243d6909106b109060ff89e8803b02042fb900b043a007204fca0b013d07d62048b5683e305442a5851c83c300248ad41d580e6499c3d3840923e5074e8df8406833705ec049800b07b231cc0cd41d18aa20524a2941ab8ace4c1a062c47b018a45220a3cb2b10e6514208ec99905d5046e2a184e3142e4cba08acff513223db2082c11d10a503f6429886f03a903be1118cbc81b3424c0e940bd883e10ac8a9862e807f18c492a9228806300c4183818d007e0c4c00a8e44806300fc2208307043e30ec035867f21361b3c0c685f70aee0bec183803f043e00540188ebe807f02f4183803f01b20b2c6e881730155036606c803f060e00540b98e4481b303bc22580151d3e0c1c01f821914f219fc2fb85872632079407e84eb01ce1e9c7cc87b301b103f604685ad253210243d385e30f66))))) (q (q (q (ReplayFast.packedGroup 6 0x272c0b841a5878a00cc67241938a9206940c941b78a9206dc77b8ff108821cfc68680ef0dde089c01941b78a9206940db417187660ebc67186fb05ce05c465a41b79e1e029c5f041638a9206dc0b181a58e7e343407787590eb64f943a989cb07120ebc67186fb1a160b9c65a833f02e3052c0b88325002a300441084bf0996219468188c319f9058e74b85491672071410f8163034907162a4845910a21ecc429886f16723b640e68e0d02a2024c10e81ef199506de2a480811d621cfc68686e70eb21d6c9f2875313964e241d7870f19aa32d41b58c8d0ae606dc220821f0ddd06fe2ab814f003219d40df81c503aa3a5a0efc0151fed075633a81938a92064c7198441014e087c2d582b917590736a428f04832715240c941c58cea3ac20dfc6751d623a5c1e586750a92064c0d2c5491d4a38cc72583b70882087c271815106e205ea0c9c21d02c738cc220866b02c505ce22480630e7e152442881730ca6211c11a85971552148420340d1a09603420a7c5490032155c0c9873f0cea343407787590eb64f943a989cb27120b8c1708389075e338c35286a31a16335465a8295067e069455484ab0b5e0ee40a7814b1a06341c9c586e3037e207a0d2c5490cea1cfc68683af196a1c3c3738071010206942b981b727e20da20dbc6a30d2e0b4c0968d351b72030410e82c10651064e2a48019032606dc75841938a920064758803d00e6499c3d387ad0812064a0dbc03d1b6506960578be08347109c0ea87191021064e42387df21220bf20b9c44900c619d42a4873f10b2214432988a7108e165c32884070836068a0b1c4e31742398208ac0191ff903be68693e519c903662718ba08197138c0c085f1047e08045b940c799c60d0466f40bf807a1e6a05bc5870325026e0e6877d0ed632aa027c7251a1500c616d83c900de0a0200cc01906fa00c41c0804f02e602dc01983c50bee19f404d80cb049a4c9405f80b302862e3a05bc5f70cfa013c04d80cb06fa00c41c0844f259200640b9824d264a031c05b40cb889e093c18240c78166367a05bc58705d606dc077409b809e026c00c8173078a00642c3809b009e05cc33e85f7089e1ef40ef409b816e013c00c8173264a0e1c00c867d009e026c0b993250166032a04dc0b7009e113c0e2801906fa00c4036867d178205cc99286c70b7e03641bf860f0e6a026c14c80c70c5a3314663876d1981036605b804f089e07142e0837d00620e0433e85f7259200640b9824d15e24c942c3816304460a340d280ef0846373c51580d905d60a3c88840d9894611bc2388114816f0064027867d04ca05cc99280b3016d031e8188f17202e518481940b7869a155c05b409b8cae0e2c80387250135013e06c804f0032031c1e2867d0bee112c3de858703bf0c2c1e341cf9b1a51aa0d7c33f06b905be19c839682cb1de415941638b0e0d4a092c06f02c90386209826c81b3013c06380190cfa161c06c83c50bee088c39690b515ca0de206cc0c7009e006433e82650789031e02780190b0e08642b98d25248e0dbc139816281530ba4128404f809e2f0400c409ba01e3c2480880d900ed013e06381af00620df400c932504f602b422580a91d3204943a7867d01c20c0480a83810bee4b243a881b703be0dfc02785c302de18b40b584a7013613520b7cba917621dfc5d941258cfa31bc2e082a4815306bc22580c700324c9413d80ad00620df433e818f0bee02a43a8874f01c2290c75e830102d61cd488694830c5a026c12c832c81c31d3c33e85f708964b2400c8af100620df41c0860f1486038437b913e81c321e40708e9c81530064992827b015a19f405480cb854a3a62054c1af089619f490b85f7039e031c00c827b0b0e04940b780cb0c5e1b1c14f80a91d31032e2258423019612dc1b3425986ee0d645de425185ca09440dc41af84b20064992827b018e3a2c0d780ad0cfa3a6415289090e0a44345de83590aae0dda12cc019264a09ec0d780ad0cfa0c0474c41af80324c9413d80c70cfa06bc056860f1d32155c1a6833a835f1be400c932504f602b406385870cfa17dc317841f035e3a2c2ab834d05f506be18982ef05c60962063c67d0032088c578858700620df41c090b5051a17dc9649255264a09ec1c6849f06ce0e3c0d781b7018e458c2388ef91fd203ac40541af8cfa161c1118265035e373c2f1837b22c6130418b8e98871f17dc33e80190b0e088c85a827b071e077c2e0804e871f19f400c8587044642d4578803106fa0e04146838d04ca4c9413d80ad035e373c1bd9163098e2e440758fe8871b19f400c932504f602b41c68e990aae0d341bb438d8cfa00641328587044642d40e285c10719071633e85f703890e3633e80190b0e088c13281af06f6155c1a68b9484f7006499282190cfa079413d438b853652847158e9d040e36ba1c3d273075e0eb44a5438592120e943324381810237fa08acff3022a3be21bfce8b040e3be21bec37d274219f422385f70b4e07121bec67d0bee00642c38573088e169c9c8804f03be453a1bcc7bd02490dde5e68be30efe2f821a6c55306990dae1b48f4302923e6a1b4c15102963cc2194c72d06520e02183cd09060e342a146c5f7259218c4397828c86cf0a3c3a8853e86030c041b387790efe2fc21b3cbd10ee22f4a185c30b01dd0cb61968be117d6) (q (ReplayFast.packedGroup 6 0x19942038b570a623ab2052c0a51c523a6c1148eb10a7236fa114ce9b00323abc67982c30351088e2f3867312a507ce9a08eb2839f07941fe88791a4905861308974814b02940b08e29015615440e78e410be21aac7358dc9224204d48e741cf9d6200641b08eae82c302940e781611e1e02ec1658f0c839f02940e780bb05963aba0e7c551002a0ad40258ea91d62018c00c824b15ba3abc0a2820b00ee1e9c3d6906f0fbe42440bb8107224239ac92289a90f3102960528e2882c300549c88f08814b063405294431cad033e0718eb2814b029472b8eb1003208a2052ce57014a005410a80391d62092c75481611552073c0ae83bf055e3ab406782908277049c11140a5802a085409d8e57125a1e9c3d5906f1d620064227824b03e6051405241f3825239aa052c039155202948098f9700a2082c05c8b1112ea308c0f98790845300e4114902704164d048154229925a1e9c3d987af0f2a0bfc11a8e411d5e0244105945e844708542b986830b0e07941b141ef93aa03520b8c1711611078627a8d9883bf2c143d38aa681b7036c01a41cd881a327a0dfd38100060782074c2b701d101562a384e3263e015443685e71c3501560a884e3263e21b443b87b3108e386c3f09167029a024c28f85eb02f60154947839b0f7d06ee4928e9681e3152c87a8db305e6182c07841a5a64e235c935419789c6082c2a380dc8327082c0c8c4e30a8603720bec72905e5052e0a58e3882e342b49ee912082df052c920416b80a224c208ac4e307960b4207ec7b5012503c60038e0c81df4ba4a2b8aa881bb164454240bd8cce0a3c87540b38432065a03ac18d0b0a53bc20a86e90dca1762032c55700ea02f42a4804f0b0a1c640328be10166454497c840901f902f602782a100ea02040a782a10bca152459c8e0c80eb019402780190cea152403a8719002a3fdc7028bb91e0200dc21340758b0a020421e82a10c6217ec2fc8075017a077c21e8e0504f208a205ec1ff044e09947808c4b1f6d01d66ee90d280cb1524027801901ba1614077855700ea343439f8065022a18c203ac04f0aae006406e8549010201d433a80658b0a152421e90ed17823f0420a896702d603c40a1901507ce17ec38582990036019405e8c5b1e0a0c7477140758032013c0778585054218c40a7807482cb00ec071414f8b0a3f0420a84c320b61ba42ec411597c209dc1a440f182de34bc78240ef8b06272c150407580ea09dc5f3875f17c901d60b28d1119d101962c2843d07ce00dc03a80650f59037606e804f043a15242ab8b392016179470640dd809e006400a8675043a0204805905d082a10b41ff8e06809f03740278ff90aaa031c02780dd0032155c8008675034a03c480086750aaa11040d282270cd63e4c7f68f7109d22e82063c04f01ba3fe4027801901ba40047f693f11df9026e2aa81490e722dea027c0dd00320d342ab809b1d7e087c077825d1d9219d408a8ea1076e33940278ccb127e031c1ce870b22be50fa08ac67501e304dc64940ef843e11040788ec907962be407740f1a0463e6c33a84e9167203be5cd885316f5026e2ab834d01ba026c07790191e3200f494c87af0f5a20943ef909101e23a843928c67262e11ec2708f810182081c08040f1843a03140788f80818b4a6484980c481e3087409a82cb296a30c2077c09b0aae0d3406e80191d9219d408a8ea1076e3394077814f1b021c946498d0b02860b1c33a8c930e820edc672801516f62f84112885310b609f413584e110de1f8465d8cd51ab22efc6ec817d0c9606ec16b82ed061e0c3423880f11a0e0fec25c8d02829f2f8413b82071995045606e8e2f01ba0d342ab809b00323b2433a93f11e1654347bc81351925026e2ab834d01ba006408a8ea1027e0edc6498c6927ca026c64c830f07860e7c62186451d91045600c80dd0aae0d3410e8115203240ec78c83cb059a00f40b893e50322053c64c81bf1999064600c93e5043a332c649837506da18c41838cdf0b9a32ec09381911fa505c600c903b043a05c40c981cd0ef24c5a0e6c21d18d2330c0dfc127296905c60a78ce50ec64c5a0a7c75f0c7a268208acec91d5a4fc471740dd8a9a053c00c855701ba3a7c1db8115078a1c9467489cb19d61cfc7fe411582e2053c06e8557022a087c00c84410dde0f2c74f83b70a9a138ca42886d037e1cfc0778ceb102618fc66b826b17cd04560b8814f01ba3a7c08a83cb0e4a533a08ac54d00323c6c271872505e103762a6814f01ba3fac08a84410cd6089c06c8f6e822b053c06e8feb022a4f5c77d40dd8aae15340a78019043a03740c9873f037d064e0778d0d0762272c9c482e728220a1a06ec21d0a9a053c0b880dd088219ac0df873f0326029c9908137059a0f2c5d08b9b1eb621ec69d41938a9a1cfc2f883cb09c6100c20e886d10fa442428f81511e5903760b8854d029e00640c981bf039a4f5c06e84e3079617c420e887d0a3612440eac41325d107362a683cb0be2073476a84e302a21e5a0e6c3cb007a07343248f390806347a0e6c2650e32533a0e2d159012506fe00c8ec2836f05449ea92988327153439f875f1e36138c1784171829e3aaa05bc21f008e15cc0f28d25016e0c246084163a0fe126a0a7c14f0a9200642ab81bf02c606dc0c981a506723a5c39f8d0d01de1d643ad93e50ea6) (ReplayFast.packedGroup 6 0x214c43782bb040238e202ec05d0ce639247398e5f1d8e0cf484a405d95f222e422c885310de0174281417d825210fc702817d0aa20af43398ea31ce609e40e242bd849a09640e1845884b30ab46028e68849b39246028e72835f2c7c739417d825238140be855104b2116412688531c7e06bc72442598cea19cc767424d887e0934751840f262a341445280510aba09fa126c45910a620ac437825b262a262402881b31d09071613b8e8482fb071471f8e471c9219cc0be41c588224c1423881c50ce644e476341c591721164429886f038a52749df41c5823614243948ec681f3054407c826c8253063409482c0834b224415e412982520b34126807504b2154416981a50ce639cc74281490d5600ec31f81c4849b154412c8075049a0694165933108d23942126c3f305ae13d42228b09028a0b6c126819e85b7116442887b322aa069216bc1a5059719cc16542d39b661164003803b10a22d1474242cd825222e403a82cd11720b5c27182d3054a392216bce5d05be3b1a169c2d3125a297484a42d39cbe0b4633980f0859b01d41f982cc829705440a542cd859a069672481a51c750b3629682cb84523a12163c05122e50b060c681291c3a01d47188673029e38bc15dd35f10a21ecc11f80910567014498a42a183020a020a7d32f10a21ecc11f936b0d15050620890670d06073ca148471256904a615082c1028202ac15982bb0ce6053c1638e731c920524094414f85420acc16080ab059624b43d69091029d0b2e71b8e4f0be21aaa163ce5f04463952161c2771c450b0615080ab02860acc15d86750ce63b3c15080ab02860acc15d88eb058224b43d690910156053e207814e858319bc71b84111772073c7288021003606041408e5c85770aec16082232a1a3952160d50d1cbd0aee3418b9885670a84055814305662e6415cc6751c690ace71386831c621ca415d42a185660a8415991891d4653cc10390f48567389c8c482af82ea38c2152c673224a001c6d942a1844614b471f429f9b1a417214cc43d043a009c14c83e30cde11c482d8459224e18dc42984e106e50a6621e802729150a568df8d30804f10f42c7802680630cc4389803084ff180c31d8445094a07cc27a8d97028a1804386808f0a6a1ecc2a0869c84874c9c50794d0829f20747e0868304fe050c2388b9108a22e54284814f048509fe40e868304fd0a46207832284b3096498a426b8f6645cc0f942598b1a079410a8a2a84871c6415041538b0a1a0c8a8821f25f2102417c8630804f44dc01340758d0601d2042c4110109036e974849114ba214c3d690910f4e211c16c8551089236340c684e301e203bc2138259263e09cc28d86110486091c13582610c0e054c93f832f1026237c176834314310216698806300da10fc02484fb014e4c1404291bf01b6238a147c0a721d10a3686a899084fb1c8433b82f283eb13bc1f486690e9e2ad2077c5430f4e2974423885303ea03ba139c54309c6531a12cc5432339019675380651d41093620783fe81bb084c06e41f3888a07ca04ac24d15090076223840f07fe1a042d3809513c20072100c05d248907562079305114a10fc0358d05052e366a0e1c853035f21bc415825a82334e8412c40b7881e06f2052c3331d4d00a605281c30052029c02c8ea9016e093c0ea40b78052029c02c8ea9250208d403185f10aa2202475684e3016e3abc10f84412146022473e8137030204841008b730aae288a05bc4e30be219cc05b94cb024102de10d8137242209cc73e40299c8217c401484e9029245543da87d1243e004408c40299c8209f4757821f047e17c42a88e6b181600a474d80b71d5a138c0a890951c36236c43787f90fb6004c9c1817b067e07f205bce9b04fa3abc00a8ea9035e02dc73e93a3036506be11f935f035e214402888d8816f18ec05b41af802a3aa4222823f0be24d7c42c88a72856193a014ce6b04fa3abc220823f0be2154409b8d87005239f40c082811d5a138c0a890951c3621bc3fc87db10a24e0c9df81fd02f62dec35e81ae850308fc2f884f5162e04bc0a283191b2a455213ec23f0be21544339932702ea301442988511d3639ac3fc87b304da04dc04891551d5a002c0a2940f252109ee3418b9a84ef13a42f893c704021e5420b881484e70604102897516e5093e22480630952129404f413d843e11048e98089008a04f20bac67302e902de33780b6838702940c681c31d6239041398e6b049e39f400c8eaf0bda08141aa4273802a3aa400c8eaf02d744c4454840902d5093e00c8eaf0bda093c74d820906a9093e10b8015049e3aa2136c4e31c3509960c782a705b90966223825108260ffa128c6810b4e111c8f0801d004609241c289e10cca10d4981424f826e038622391e10826005c1ff808b01c2020a126c31d22ed038621280e08387029c758801915ea4dcc9a48eaf00a23aa41e681c31cfa0934756815d1cd648b4a018e5706423a6a126c0191d5e029c9a48ea90bda4f840f58e9a814b029471441f3a16e129427a80230a7e476c09841ab84021694444833f284d033e1258aa900c6113c34085a703561992052c0a51cfa033c72081f31d6208a601d8803083107ce73e803b00323abc10881f2819f00ec11480cf1d6108a600a8ea90892018c00c824b1d5e2aa49358a5d10a64cdc34085a70812))) (q (ReplayFast.packedGroup 6 0x64c73384f50162475444f8e5310a601149258133234a1fe40a2808306322fe40ff94408327005474780070796095c9d08e968313001c1e580191d2e062474985f1187e38320c4c0191d2e00547478029031210249879311002e014471e81d71d1602c485181b31cf106260148007031238f48ea91311ca6302c7334189802a477c7474029802a3a3c71281891d2e00649d080288313001c71293f11d3105f637486950d421b942ca85da82e71a0c063416f83ca37a20b2c0a70892018c6c6806b008a040c0b2809680cb05bc3418303069a155c0d0806482df1a0c9d2409f80c6238c127809f0802101c13a801e82cb11240318045026603043d880b5237e0902081c0630892238c04f810303a6007a0b0c551012b17b404a4153843207940ce90b6820b38ac2968e4281ff005475c40f19c3a00fc71940ad8d06013a03dd2e90812512c03d4007800e3a3405680f101fe041469c818d002a0754747410580323a54a1c8e930a861164429882b04ce07fc00a8e8f1d2a50e420788a50ace41ea078c00701e202b207fc63b002a06ec74740f19c4a006415f8e9480533a540148e92815b001c74680ad020a3a5c00a8e8f02a6399c0788e950bce19cc0b780fe82a70054747843f0aa203c474a8673264e214c437882b04b63a2c6c38e791b8e145a082ce971c7a054c73380f1020a3a520a9ce9704ce07fc0788e950ce6079c0d48e8a81e3012400a8bb91d1d02b60038e8d01e23a5405680151d1e03fc74b82d11c4903c60038e8d015a005474780f101ff484c74940f1802a3a3c8c480151d1e38941468e52815b389474b8e3d015a03c42968e9481e338f474b80f11d26054c7338149180a1aac07f863f01f9054e2a8843d002a3a3c71e8d970bca08fc8c48e5300722394468840904062ab473c40f1887a138c00a8e8f1c7a3a5c12a823f11fa4f4413c8e78812b13a41048094806b2dec33a8172806323540f94029a87203c2003c029006200d40038015034e086c09081ff051e3ae42f68551037a10240a08188800f005400341439c4e38846f58e3082772c7c73840079c56001c00c8eb9041617b4059c3331d79001e71580351d7602cc7368551000e19d475e412389d2048a059cebb1c5602cc05d8eb902763af40b28e7e81673aec05980f981763ae2059c43d1c563a7475d85510b0a1a0c05982071cfe01dc01d87af24ce1e5420485a507ce0f8c18c801b009a11c40a19219261100d60c6803501f2005472181531cda13a40b08e9d0552154472c81932261058600c8deb1d71054e72180191d7235346a48d4f03ce3a7402a91e71d6d015613e805481f3005407c80351d76390c73681531d7204163398c0481f300d400a855103ce3aec74e81531d7219cc0e1932680bb1ecc07c4035802a066c01a80191d72017408281418cee3af2082c0191d722a7c22c403580ba04a40828015006a390a094c0151d75041602e80151c86066c00a843d020a461c72c4105925a1ebc3ca801511ca1024556912f1cfd017600a8e2a806b14b475c4031805201740428029006a00c207fca5d0fa2505c0394035924a0172018c02900ba00c407f921315f200d40828e331cea39848db8ec8820b2be445c803f054a05f201ac075006903fe02e803501fe38cc909805d00ea3b24766841107e63a1c01d80db24d503fe90980fe800f36cc22c8007020903fe01a8075007e2be445c82a51d8e39cca7b803b07e63a1201fc0bb1c6100d6909803f006a38cc73a8ec9232e398201acaf91172018c03680bb0252103c69892e9155a46fc07f8035006e0504092ce210586389a01fc161231202ec57c812880630634014805d0062484c02e818d007e04947198ec91cc22644496803908e2103c06d8fc11d99049601f8125017605f672f94f51c61049645c84491b1a01b420792e909420a6201fc0631b1a067c09291bf08a500c601f8ea5006239849098e33125a297442987a7108e3b240be80ef04e6098414f40319c66018c060812502fe0584404815d29ca261418c803122f63b320b0cea5231205f201fc0bb242600fc0a181c51d8e397c7518e31007201cc103879b01de058447541c5917200fc0a184491b1a0fb421e840f25d2128401383e3096212cc2568c9517ee31c40e68c90807f484c05d88b900c604948c48ea31c623b1c10384e3261211c42089199052900c621e84491b1a1a44554824704c200c401f857d1b7104a67188ea31ce6048e2f88207063a105c6c5405d831a0174094801d0245064e0a4840925524c148378b7e8247392c0c98411260a11c42a881bd1d4a079c1548e751cc213a40a481232489064e7028ecc81672ab478382f7016504a60c6805d003a07140c981291c963b346b58200841b41c413642019ad254342868c051cc200ec73a819f1d0d064e09480ab03260714100801d042601dc3d690910e5215442088d7729a2159c238919907d23a1c026814304ca3982100c01d1d99071600e8e3283270074752417d9c663b340c98ec8825300647258075003238cc75281291d9205f473a9131029210240df8aad041a3a1a0bec0190aa23a94719843d09ea365c2f2820700ee1ebc52e879510a611542048aad1d0e06040fd918917720c640a19350825343546d6405d825205f40f382a91c0a01740e286731c9239cc72f82b32385071602e855108b2) (q (ReplayFast.packedGroup 6 0x397402e885080cb0054090806501463aec052c1751d71028e05385510796018c40480a3014a3b34a3f8ec90bda1ca494a40a591c605141e580a508124ba424885f102ea02fe8778ec6814b0f5c0ba835a8147029c03188090fca0592032c0a7002a087c12e91d30146005c0328ebb1cb23adc04bc403278901966c6844911c6025c294815700c9026e04a8029000e063404d8019017e035c7138ea30bda082c05240d7802a035c08c8e2a81af154400c85ad25321eb452e909110a6035c6b080ff027a094206bc20b01ad04f600c819c81af1ca41648d76817f005412580bf1c4e3a7494c806301de072c75040bf8496006400a8551017e38ac03181cb037a38ba05fc55104960f5c00c8443002a4a643d787ad14ba247c8488853017e091c20482570416064499b8eb6817f006400a815d05062aa42f28eb9040e1ca4164861a81370254003809b0286001c05f80d7055e088c49d8e48817f001c01483cb017e04f47198e1d004238ba0a5c8db212904f63018551002a001c1eb803d253214343d3866f0f66211c063819b1c963b2433c814d09c605440db81f11156024c1cd868c817f02ac09e80151c56387471980bf08124c3c02881530366388a05fc0151c5602fc719413d89ea16b494c84090f5e1eb441287df027a04a47258207261e054c011810103a904f69f88194813700a409e809b1d4a02ec751409b800e00a404680f1002a026c06b929901761e9c20191df1d8d04f6003813d0287389c75293f11d4d04f600a80950052001c1e58551027a050c7198e2b1c5e17c4a67840325161c643ed8795035615cc7114143800e4a643d68a5d2122214c0dd81431d9252147684143800e4a643d3803d0aa20f2c9f8850d02861e6c14d41438812211c00383cb25d21244765813f89c64aec591413d802a113427a815d03c2290c29f813d094a38aa09ec44d02ba13d429f813d094a04a209ec03d27e2499ca50844d02ba13d40d640f984ca392206bc5511c663b3494c82130e521eb452e8d772122214c16440cf9c3a0086010814e817f1a0c20982b917b1026e07c8128812b02fc0148007013622e406780d7003208bc204813d012a34ac6938e711c720154739413d8032168c12c40958032005404a831d1d8e392475c893100a20b3a06bc0cf11720f2c13380d71ce239d471c840300424b5206bc3cb01ae3a841568ea50042096206bc21f15f20f2c18e813d1d92035c2f28192827b0c742f88aa301ae213c0048e470f7645a204dc0bf0052001c00a80cf013618ec00c813b0fee05840e6413b8342044a04dc007005202fc0678015013639a473a8e391cda05d4739813b08124c3c0a980510366399209dce75002a39b411f855108aa2144092c7b32746024204dc007079600a405f80cf024a098404d9130824b13a40038029017e033c0928ea5044a3a9a092c015024a3aec725831d22620524204948703d9049610f84e90aa20f2c5518b1f04ee17c4004885110da487c9af85050f6a19bc38c91690c62161c71d40cf802a029c090813d019e4d3c2a88eb9012a39b2067c0cf1cea05d473940cf8aa2033c04a8ecc819f13a42a880150796449475c81af063a17c447187db10da097c0a2885502f502fe0148007027e033c0a580bf0496006457c825504b6095a05fc125079639a47388e21017e39d2092c3cb024a389c717823d1c65049694c87a720de049475294331d9104963f9813b1d41033e0148007019e02ac09f88e9002a0f5c092801908860a5c19a8b8d039a4e3c94c87ad21221e9c83787b30aa200649588681173221844e286071c910496055813f024a09040a14125802a04941008e691cea24ec71c41259c6604947154201a5321e9c52e87b320de214c4e282011c95033e003802904d6006400a827504e6095c01e82d904f2033c73642799bd63a9a13ad269028509ae00a826b043209cc6fa8c5684e710249888e2a84d709ac9348e2084d715447da92691c65099e04d822e84cb19cc0108ec684c338e472481d91c9508be08988b915f20984394822e84c339a489882ac8327006422088b915f2064c7388e751c7209ec84a419395f222e4220801904ca064c341826084cb110445c8af90d0618d45cd87190f6a214c43d850526be21b48378813138a18f4a1b8e4684c318d4436924c829702ac0b38b83029639c40a48e4684b7102400a88b9266e3a7406e8e2a84af102499b815a84ab091c2a88af9034d091e00a805b25323b1c0778eb8837722e422a409b813606ec73a8ed11c9619dc60241bb8aa2542433985e710a60964437882b0e5206ec284409b9d4639cc7668e4901363b3a112c675044a096204dc3b70135090639d8b9d04823a943928ed08483542c94c421988124c4475d420196f639320ebd1311c39075674482291da105ce0b98e4c83a7094475c41cda74239b20e2ce61274239620e1c6730796095c6aa8e4e837b138c0d441bb87b218520d4ce31079600548928e2b023238ca0d3ce3107964eaa0d0cecd033b4e840ad419b807a0f2c49d879b1c8d04960a98124832b24ec72641939c96271c76441898b5a388208ac1551fcd028e220806b089a06540ae8831110e46c40514029800e06247098e9500523a4ca1c8115000d00a671e80151d1e00a4204930f2742014474b867311524d7c733826b10a100a671e8029000e) (ReplayFast.packedGroup 6 0x4a400a80210796000401f8e43006a11040278e6d01ee04dc6c3801b1cfe17c40c0828102963ada027c0150042000401a866b1cb2089c22084e90476248201fc0010042005401a8441044e19ac72c8551009e00fc736404f89d208ec5d08853197d00d600a80211c5600f493393f1294100860008031009e04dc99080f7002e008400c866b1cc2089c01a8441016215448ea8409261e0154764404f8042006473a8021003200c4000866b1cc200d40e88e4a806b00640108001006200d473a803f826e4c840538028806b008400c8031000219ac73080b907da51fc8ea91b904323b22010c0310052000401a803f0cd6086c22083d7079622e4341804f00422e842718eca804339740108e36807f112403180a7264204dc127942e806b00c401a840926224c3c00b80510aa2000407b866b0052086c220803f0d062e842748e391cee08fc93b8b7a807f38dc7278d9316f6398a01ac0310002477c2a8845510a621443e887b30cd611048ea8e37138a393c07b81371b0e006c1508e50806300c40008029000e0f2c0c68035007e38c471788b909c601cc70e81a91c4205ac02e4073811a03c49b281a6807f001c0148001006200d401f85ad081200f41e592990a1a1e9c3d680cb212201cc223807f09c647cc40985ed1c9101fe76382d91d9501ce7668ec9041a392a01fc007005200040188035000e00f40188029079622e494c87a714ba214c03f840925d2124401f9391000e00a401e929914ba214c03f84091d9a036c764403f817614340398ec6806b0f2c00c803f1c6638bc0678e2f003238cc01a8e34807f00fc1eb8019007a087494c850d14ba19bc04c8ec90346392a04cc0c71d9642540b9403f807e10249748491007a087400c88b925321e9c3d688472122026c76484e3084e03bc9ab920522121a0c38c80991cea39846c78b0881374a643d392e9092200f41e593f10a1a3b2c039c847027d00fe94c88d7037500c60008029000e0f5c0c6803f0062110c9d0840926223414987805100e6019c6cb83510ac207cc0a2809b1c6238cc13f80f081374a648ad8a5d1c962654724407380e638c407888a91c4101ce1e5803d00e61e9c3d9826122d2143473a86731ce500c600c803f08124c449878051013600c47198e1d03e638d40a28f9516f500c62048067043a006401e855100e62974429803116f6398434180c480630064204930f00a24c440188e4c80cf4c3c0338017004611141ff81c9026a0c9c158832e8137006401f84092622026c7198e211c3a0ae4602409b80321024988803d00e61e9c3d9906f0136392c4e28e748137102498880e30146271473b403f81f64e849348e33007e227c06c809b01f2214c4bc81350e8a010a07dc0fb01f213d400c9335026a030458481450b5a38cc70e8bf900160a0207dd1df01b103e61a8926729fd03660c485ad03ad035e8478e7e8147038c726409b8b5a38cc2d69504812b392ca128e3a80ff016c1374065863a05241a387b522d2002c004811703f501767108e331c5e38c4276854b2249015627186831741000604d80950052001c1e5818d002a0174032807f1172000402a80a31caa527475085ed222d028e45c80150232035c75b405580320362000c01501f2028c00c801501f6000408c829b1a92353402a40018796000422a814502f2214a07dc0d71c8d03e600c801501b335840e940d789c61ca41e585ed04122c14921889510a2186c1ec8b5680ff001c1e58029012a026c00a805d00ca063403f80a3014a005408c85ed041202ca052c0191cbe04f48ea407f802a01fc051c1191d3901fe06084f50266454c225810d01461ca403f8b9c8147492c0a28019027a0002032c01902424d3c57a8eb902ba17b48e68eb680bb026c04a8029000e063403280a3014a01747668ea51ace358c76480551c9501761e580cb26be214406b82ad00ba3a8206bc11b00ba05d476340cb8ce603e2052c0a3031a001c01480950136019400a84f5014a3b3475d8ea51c961ca422280cb018204cc086915301f601fe104807f1871032e00a8ebb0aa23984a3f91d529a2102406c886c814b028c0c680070052025404d855100ca005405280cb055a3a74751932710a21ecc0f9814522a9032e065847b01ad032e0ba8e5e814b13d42a8924b234a05140af8331014a0ab45ed8ea2814b492c0af814502660304022801500021024052869f019611c406bc0ff01ae3b3a08dc1751c9103663d981f3058e4c3a06bc5510485032e3d894908003154444f885310b621bc3a287e102ee041c138847129a20f74724800117f1028e0c680070052025404d855100ca087c220825d01ae028c730947f1d92138c08d866f1741028e220821f0aa2028c204868301963954a4e8ba081970f2c34181cf0196010423d80d91742138c741826303660a9c3fd8009140d036606c8e46819738dc72e80cb1ca1035e0038029012a026c10f825d002a035c75d8e9d1cb2475423d80ff2941035e04a809b00520634003806501ae3a9472581f3216e05140288ed11bb245bc04740d7812a026c0038029031a019410f825d01ae102409282ad03e6051475382d522a90496092814308f603fc34181cf216e01440d98e88828742dc0a9805103663942092ce371c9a11ec07fcb7b141e2efa06bd1d5113e38dc428823f0249028e8ea81bb1c6e)))) (q (q (ReplayFast.packedGroup 6 0xfc2a9872105e902f6340804504360ac404582450179054e0c68015018204cc9258159028a112c295810f23f645bc3408015008a00fc6ec810504360ac4045824528e9053e2458dc90e76435a08cc01901f200dc1e58015011a03bc06585470232059c039941d020a04e42ab8e168233032c0a8818d079650c43da91fb023201520a6c557069a2e7a00ac0190029052e1ec91ec828f4e8439094a0802b031c0778015014224b43d69091029600fa00ac0f9006e005405083cb0bda051c039803f00aa02849e580cb08f6154c39091ed287a21b443884090f6620dc34091fb20ea2cac8fe8145046a159c012821703ca4bdc2f182871b9e09a443c414b88f647b20a3c4e90292535a00ac0a1006e063408780c701de4e8408e80cb002a01ca05ec42501790206040807d0171050e09b8221185905061a2807281c7444c03b407b829201ea03fc0e322ba01fa093c1e50d06161c6928573024e28ac6e78147127e5292034c1dd00d104fe0a2831903c104f609b8104827741b40494129847e3122092d21f0f6a45a2090c56f23fa083c850409f8892027a05ec1b90179040e0368102823b4e84128411ba83205a208bcd9501250196032807280f7054403d4001800228ba079c00101e5045600088048227000481f410f8002355a086c0011c2104160008e9e81ff000470040fb800237f207cc0011c5903c60008e1481df000476040e3800240ba070c0012071036e0008ffa81b300047f540d780023ff2067c0011bad032e0008ebe818f000475540c5800237c205fc001203502e6000900e8167000480c40a58002407a051c0011be502860008e5a813700047c2409980023dba04ac0012039023e0008ec281130004820408780023fe2040c0011f3101fe0008fa680f700047d24073800239ba031c0011f2101760008f7e80ab000475a404f80023fca021c001206100fe0008ec4806f0004748403580023f12018c0011f6500a60008fd8804b0004740402380023d9a010c0011c8900562768114801701dc46880052149001e20791f28003001c0148023002a102c01083cb0002002c75b85ed02823832005c031004600542048081004224c46ef8051092222a45a981191ce1000600080250052086c011801508161024010803100160f2c75d8ec902a2138c01a81370bda32dc58290ef0f6a21b4248808f221201447308401008a28ea01ac0310016008473a8d6b1809008e00a802300521a040008025081610240408021006a079455e93a1006e396423d834b294100de0f286810896086c61993390272493c2118425030e1264088917d021e131412280bd119500d600a8023081600849d08e7f0bda081405940238002009400a840b08120204010803100163aec9878051115239d409b8067004651fc3da886f23da3b4200ac0210062005445c845510a61d143fe910310a2000401283cb011a17b465b826d09c22be472e8e83026e05c200ac015006a0004012802904360084018800b2742227c89891d510a607340e28745026e08ac06b40358002009401480210016227c8ea88531cc21d143fe822b1d0d008600580211d9a00c400a8eb9088e357c01280290002086c01a8ec7006e10248f9886d01c2442409c8e5e806f0084018808d000200d401480151d72002c7668d611abe09440894035804200c404680151d72002c7668d611abe009409d80a509ea492c09b80c1215a01140ac84a505620472018c031005200040c68025006a22e40f58e47004239241e580151c8600dc20481191bbe38e424885ed284500de018802900020634012803503d6391c27180211c920f2c9d4889e806b00c401280010052002c01083cb1d923b3472580a7064239842f691f48063002c0148001004a0054018821b031a00d40438e42806b00a40058001004a00549d080319d76392c10c8063014e20c499983211cea05143e78e60804b00c401080151c563ae401e82d91d79002e01280350002013c09b803f0ce6179c1e5855126be4494429885109c21fe43d9823f22aa02440a2800b281e04b2011c02300a245cc58b4025806a00040278137007e19cc2f38037002a00a410d818d0c760f2c7218d2126be214c70687451c8e010c20481f3216e019c0af8017004a38dc8b5847b26c647f471d4043807e19cc01b935f10a61d1400080290c7602548ea80431c6d013e02a8409006e013c01f86730bce00541e58e0d03b215449af8e6d1ce2449442c8851261e111468284a509c2229c3d980510b2e023c8d3864c80ab00fc339845710a61d144289425000200a401a83cb283e070c1158e64809f18ec01083cb04c100fe01b80211c92358400a8eb9000200d4014821b031a18ec01f81370be2013c204805503e64c3c0af8023002e00948b5828126c60604742405580420f2c76380cb1c19013e2f880210796227c8ea885310a2397c46d87b301823b1c7d69154807f008401b94f3049900de00a8001006a00a410d80a7064200fc0278137106240140418089002e00dc20f80a1046a015420488b9264e216442888a71c32165c69884031d6d01563399425253611ec728404f806a00a40538001064200fc00a83cb009e0764736404f849e01ea01fc01500420f2c75c8e5f11c6018c2f891d5028a1024974930f092202fa01ac015004200a40188eb901760412010c0190042) (q (ReplayFast.packedGroup 6 0x1ca44f682090c3619c48f881f927ce159c002800f002605fc0c18185063e0c6c65b84e500520174151802e80bb0354069847b08fa042408580c5150100be02381b5042e00da00dc04f002e20ac11f87f9280e00c43a287c30bce13d4003801b03fe009409b8047070601740fe8319025e04b401780c903ee031c23d8b2b1882159c0e3405d808e0014007817f018e11ec0f78b2a8037013c09b8017105608fc3fc94070062179c27a91f1281607e40bf8319025e006c0648029044207dc0a1847b018d00c62f3843f114a159c02e861b0e5204146038d87006101760ff8209027a245200bc0ef006e001c047804f043e01740358007011a08fc2f880c7079601bc03984f504ba028423d805110de1fe43a28b2b2206159c2048071261e005c5cb80f7024e0414131802480e31a0c31887190a12154ca5040518be208fc3da88a301224794049805100aa051422284a5080e195403a406f8292487c07e405da1da013e00580f88097030409a82b104a5002e02780a1001634dc039400b831a043c03780c300ba0164038808d09ea02ac11f85f10452002c01281ff040e012c0828ccf026a44846e48b090afe2e24188811a80eb11140d6406f80b214b4077823f009e02840658151243a300c3da802514ba1f1c94c80c6809f001c037804f012a035c49687ad212211ec8a485670112319c2a991ed020a14240898719043a2ac2037c07500de24b43d387b3047e48740488051019637049874075925a1e9c3d991e500a901be063804f80ba2f04027805880c701d4082405d81de14b402cc007011d014e2409510809f4d0c012404381de02ec0474033811e016402a402da68a032a00ec18d082a1a0455a801d062a306200ec18d0d02413455a9134802b032c050820b108a00fa003c037003203bc0278007006601cc0168015031a0074021403381ce01ca016c4e90aa61c8451f931710da000c8379462800f00640778007006604140278071042601dc3d787ad104a1f7c02e80f1005a0634029402d803203bc0278071000e00cc082821300ee00b43d78145104a078418c94b1007d0176a58813f1bb100ce027800700e2006404680ab006603ba029c11d008500ce01993a100a900ce08780150066028449687ad2122014c2388057a3da00fa029c92d0f4e1ecc83a823500ae00e48ad8145002a54440c6844b082a1a04029801b03e9014e27a8131025609a41b2828a809f001c07c810f002a01360c691e680670304244804d09ea01bc0c681c9026a2c241d387b112ae03b40ac824522fa0d5c1af81c10509001e0658033000e006400a804f02a200640778073041606fa027c0c102a21224271854701de037408281351b92255c01281070422038a003c0cb0066006400a80a101de24b402787a7088e001a027c04f1b5a151c271815100ba03fc07d8039125a288423e8475262e1e9c00680530e3a211c591919f0bd2058a027c15100e2006402b802d144203ca019c0150066480c07c403583320152019c0150066111c20783ff01f20634065806b009210fc98288a5052211c4243904f13ca21b483784f7022900ce00c8015011a03e407780cb014201540cc810503ce36c40394015802a4e84019808d017a01c4055816700f60532019c0150826005401b844707fe063408e40158066005434080d8802b18ec00a80bd00660064340806300e2110c027803480c701c404680af069a155c0758bd70baa17442dd85c717462f8c5ef8bdd0d6a3082019c019006500d606d80eb010100ce01a80d900fa00d405e8071011a02bc00a8443009e018c11989ef078a00cc5d44063809e00f4038808d015e018c0a7807e80c70ce406180cd026a13d48568283058a3b9c11680a913b62ec40a986f7056e04445d98ba5078e162c3bf8ba8809f00f4061804f021a383c07a807e809f030c06f80cf009e03d4031407d806a02f400a80d9007a01f4027805701d6020437880e081032334018407d80e20234057818f00fa0ce415a834d0aae2eec41780eb17c62f5c26384d30b96175c96f407d9d32041403e80d101c101f610592c7164e021a01ac0a3017a005403e80bf006a02e4108926b00ae02043d787a70f5a030441287b30fbe459c8fd80b3028a13d458480a50202041203ec0bd011a16b403880a302b601f40828213015608c419b407d817a02342d6801500e2028c204811902b606340aa81e9088601f427a813516120a0c85681590bfa413483086952931055605e808d0b5a005403880a3081204640ad80c3031a05f4221807d09ea04d414990ad02a61bdc9e7917c80fb0154105807d00e5054e061813501d20a4a08cc1550179028e0c680bd00e200540ab80c302a602fc051820b023202020a9c15703ca02f400a808d0b5a102455e8153020a056c10992d70f5e1e9c3ca906f017a0054061818d00e2076c08c807282af02f40aa80bf016602e40a8820b0059055604685ad02b60a6c02a820b0725054e0f2818d00e20ad410a94952672159c0c380ab051209248be92f508e20f8208fc0cb00e6055408f412181de009439485ed024102f60638019017a00da0a7c04f00c7018c74c8d832392537a08cc44301eb053c14940bd823203e41e580ef017a01cc07a886d29be00fa07ac4e9160902f69d0818d017a054c02a40bd802a492c0ac80c102661a0422580f5017a) (ReplayFast.packedGroup 5 0x372a002c001000a008400480f9014e00da004c003000e0052002c003000e028400280f90072032c55387ad212226f401f40058002032c27180210092427c5b78005020a088409b8103022a17b402a87d9079a213a002c0cb263e032c43685ed11a601540008021010a00da001c007000200dc010800301de00648c48032800700040658037000a03e427180210c06010c0cb81050006249402a40038bda043c1e681df083a000c01d87d5232a00940cf8072800b000401080a7051e4f0c154800501de00940a08104800f00040108007242600cc01b4007806e000400380f9003203bc010810f0496082c004805328e2072c01f831900be01dc3d788252962041419583270039002603984e9000e03e400c80ef041617b401f85530e42537c59b887504720282003c10f0099001624482a917f9000600580f9000201640028009002d001600280728003001403d8001022a016411f813a800b001c0828005001a003c06380cb0a8e43b407780b70069003600080a0800b00040508017000a13d40038105001a180c063847b0241003602c823f002e00dc023821700a2082439485e710561fe430d91f10ace05ba002c059082a0012003c001000e0034050800f80b20f2c23d8d710195001e003800d806e301c06340078002028427a8059000a1024881874500a1000601b806b011a0114000800d020a04e410d808b08460044060812f249242b418c801302da01ac02280370272086c0458423084a004492480c1025e0c6400990ad031a0164003808d000a007c00780c3099e00ac15b801a803f011409c821b0116108c85680c1025e109403580e904e2039424183570982006e4be8ccf01821abc02581a5038202740c582870b8e1592009c14500b2007c0bf823f0be2045a008c0ef00b20024039400f818201640308004801b003c00980590bce00443948339008a06340358007011a0034060810f01962c5c27a815f02b2454c0d28128801b003402c4013800203ba007c00101de0164099800d841217c40324009802600340078012800300dc301866b043e041412e805900e600040a4801709d208fc08f800903d9004e27485e7024a14ec00487d928c5004698f826d10d9003e0089184800b001427a8050800b08fc00b85e7009e1fe4002940709ea0234022924b234a04cc0ac829d063207f40fc817f03fe082405a8083020a019c012933900d202c2002c04f002e08fc3fc94070bce13d40028023008e003c0ff8209020a026409b81e50026159c0d88dcf02fe503c09740139056496c04d400f802e0014415940b013500160278017105608fc3fc940700621f0c2f3801b020a))) (q (ReplayFast.packedGroup 3 0x1e000800501de008400180c71c2601b4087818d008a029c00385670ade00940f28237042e48440f18033145604cc903809e800f00040778021018e384c1a7810504121ca42f6861b113642446f5931f005a01ca002c001004200140658019006e477c0194005800600dc01f850b0159000e01b8001000a03bc00c808f00420a3c07c800300e6048c0314003800a03bc00180070196002401b80010032008401980010032023c2f890ed01f2008494088e3081e0aac11a8145155a1244012919f0302080ca4b887a801302840658037000210f400c84e3021e00840c680a7006603e4224840f0556151c25092b7004e) (q (ReplayFast.packedGroup 2 0x40108003018e001470980070142002c05380ef0ace15bc01282370002023c0108033012e477c065400b818e010423d80ef01f2082c03c87ad0013424402b40078002001407785ed0042000c0638e13000e03e402d803d04161024021933700f201543d787a70f5a234c48f90910196051c01f814b0c35) (ReplayFast.packedGroup 0 0x140778003018e001c050847b00022cac00488388003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39350 : (runProg 6 (evenMask 217) (s39350,get4 s39350 0) p39350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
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
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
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
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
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
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h21 h24 h38 h39 h46 h52 h68 h80 h85 h104 h108 h116 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7680 u24 24),(R u1 Z3 1)⟩,⟨(R u21 Z1100 21),Z4298,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1813,Z5038,Z1813,Z1813⟩,⟨(R Z2748 u85 85),(R Z6571 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨Z1246,Z4450,Z1246,Z1246⟩,⟨(R u108 Z2145 108),(R Z5161 u14 14),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u116 Z2892 116),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3998 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z4592,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5812,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u57 Z3112 57),(R Z6980 u24 24),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4142 u14 14),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,Z4732,Z1548,Z1548⟩,⟨Z2577,Z6081,Z2577,Z2577⟩,⟨Z3283,(R Z7267 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3593,Z7760,(R u65 Z24 65)⟩,⟨Z1138,Z4342,Z1138,Z1138⟩,⟨(R u101 Z1890 101),(R Z5086 u14 14),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2792,(R (R Z6715 u4 4) u68 68),Z2792,Z2792⟩⟩,⟨⟨Z349,Z3818,Z349,Z349⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4488,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),(R Z5186 u14 14),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2936 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,(R Z4034 u8 8),Z645,Z645⟩,⟨(R u21 Z1461 21),Z4636,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2407 u39 39),(R (R Z5960 u4 4) u68 68),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u46 Z3172 46),Z7029,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z918,(R Z4174 u14 14),Z918,Z918⟩,⟨(R u91 Z1585 91),(R Z4787 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2621 116),Z6194,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3341,(R Z7361 u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7817 u104 104) u128 128),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),Z4380,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1941 101),(R Z5106 u14 14),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2811,(R (R Z6738 u4 4) u68 68),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,Z4522,Z1357,Z1357⟩,⟨(R u108 Z2260 108),Z5454,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z722 u110 110),Z4068,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1505,Z4666,Z1505,Z1505⟩,⟨Z2435,(R (R Z5989 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3220,(R (R Z7117 u24 24) u128 128),Z3220,Z3220⟩⟩,⟨⟨(R u91 Z964 91),Z4210,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1654 u128 128),(R Z4838 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2682 116),(R Z6290 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3410,(R Z7521 u128 128),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1230,Z4418,Z1230,Z1230⟩,⟨(R u57 Z2070 57),(R Z5134 u14 14),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2850,(R (R Z6762 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z501,Z3888,Z501,Z501⟩,⟨(R u91 Z1387 91),Z4554,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z5671,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6927,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,⟨Z1532,Z4700,Z1532,Z1532⟩,⟨(R u121 Z2525 121),(R (R Z6020 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,(R Z7203 u24 24),Z3267,Z3267⟩⟩,⟨⟨(R u116 Z1022 116),Z4254,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1737 u38 38),(R Z4885 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2698 116),(R (R Z6491 u24 24) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3475,(R Z7566 u128 128),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z7694,(R u1 Z9 1)⟩,⟨(R u21 Z1104 21),Z4308,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1818,(R Z5066 u14 14),Z1818,Z1818⟩,⟨Z2760,(R Z6598 u128 128),Z2760,Z2760⟩⟩,⟨⟨Z297,Z3782,Z297,Z297⟩,⟨Z1250,Z4458,Z1250,Z1250⟩,⟨(R u108 Z2158 108),(R Z5168 u14 14),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2917 57),(R (R (R Z6805 u4 4) u68 68) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4006 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1424 91),Z4602,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z5847,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨(R u121 Z3137 121),Z6992,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4150 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,(R (R Z4754 u8 8) u14 14),Z1553,Z1553⟩,⟨(R u116 Z2581 116),Z6092,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3288,Z7290,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7767 u128 128),(R u65 Z28 65)⟩,⟨(R Z1142 u85 85),Z4348,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1894 101),(R Z5091 u14 14),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z6721 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3825,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1329,Z4498,Z1329,Z1329⟩,⟨(R u108 Z2205 108),(R Z5190 u14 14),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2942 121),(R (R Z6839 u4 4) u68 68),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z665,(R Z4042 u8 8),Z665,Z665⟩,⟨Z1477,Z4644,Z1477,Z1477⟩,⟨Z2416,(R (R Z5966 u4 4) u68 68),Z2416,Z2416⟩,⟨(R u46 Z3178 46),(R Z7036 u128 128),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z927,(R Z4182 u14 14),Z927,Z927⟩,⟨(R u91 Z1592 91),(R Z4802 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2627 116),Z6222,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3373,Z7389,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1183,Z4394,Z1183,Z1183⟩,⟨(R u101 Z1997 101),(R Z5113 u14 14),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2821,(R (R Z6745 u4 4) u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1367 27),Z4530,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2264 108),Z5484,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2974 121),(R (R Z6876 u4 4) u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4076,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1513,Z4676,Z1513,Z1513⟩,⟨Z2443,(R (R Z5993 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3234,(R Z7137 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z973 91),Z4220,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z4847 u8 8),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2686 116),(R Z6369 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3432,(R Z7530 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1234,Z4426,Z1234,Z1234⟩,⟨(R u121 Z2100 121),(R Z5141 u14 14),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2856,(R (R Z6768 u4 4) u68 68),Z2856,Z2856⟩⟩,⟨⟨Z508,(R (R Z3978 u8 8) u14 14),Z508,Z508⟩,⟨(R u91 Z1391 91),Z4562,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5736,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6948,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4120,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1536,Z4708,Z1536,Z1536⟩,⟨Z2547,(R (R Z6024 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3271,Z7212,Z3271,Z3271⟩⟩,⟨⟨(R u116 Z1033 116),Z4262,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1762,(R Z4892 u8 8),Z1762,Z1762⟩,⟨(R u37 Z2706 37),Z6525,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3496,(R Z7643 u24 24),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7736,(R u1 Z16 1)⟩,⟨Z1114,Z4316,Z1114,Z1114⟩,⟨(R u116 Z1847 116),(R Z5072 u14 14),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2768,(R Z6620 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3791,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1254,Z4466,Z1254,Z1254⟩,⟨Z2170,(R Z5172 u14 14),Z2170,Z2170⟩,⟨(R u57 Z2927 57),(R (R (R (R Z6821 u4 4) u24 24) u68 68) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4014 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z4610,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,Z5852,Z2388,Z2388⟩,⟨(R u121 Z3144 121),(R Z7000 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z894,(R Z4158 u14 14),Z894,Z894⟩,⟨(R u27 Z1560 27),(R (R Z4758 u8 8) u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z6125,Z2585,Z2585⟩,⟨Z3321,(R (R Z7335 u24 24) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7775 u104 104) u128 128),(R u65 Z32 65)⟩,⟨(R Z1146 u85 85),Z4360,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1898 101),(R Z5095 u14 14),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,(R (R Z6728 u4 4) u68 68),Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),Z3832,(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨Z1345,Z4506,Z1345,Z1345⟩,⟨(R u108 Z2252 108),Z5226,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2946,(R (R Z6846 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z670,(R Z4050 u14 14),Z670,Z670⟩,⟨(R Z1495 u85 85),Z4652,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,(R (R Z5974 u4 4) u68 68),Z2427,Z2427⟩,⟨(R (R Z3205 u110 110) u128 128),Z7058,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z932,Z4190,Z932,Z932⟩,⟨Z1606,(R Z4809 u8 8),Z1606,Z1606⟩,⟨(R u116 Z2674 116),Z6254,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3380,(R Z7503 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R Z1195 u85 85),Z4402,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,(R Z5120 u14 14),Z2028,Z2028⟩,⟨(R Z2830 u39 39),(R (R Z6750 u4 4) u68 68),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨(R u91 Z1378 91),Z4538,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),Z5504,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6883 u4 4) u68 68) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4088,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1524 u14 14),Z4684,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u46 (R u16 Z2450 16) 46),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨Z3257,(R Z7166 u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z982 91),Z4230,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4856 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2690 116),(R Z6457 u24 24),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3443,(R Z7538 u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z247,Z3745,Z247,Z247⟩,⟨Z1238,Z4434,Z1238,Z1238⟩,⟨Z2117,(R Z5150 u14 14),Z2117,Z2117⟩,⟨Z2861,(R (R Z6774 u4 4) u68 68),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z518 27),(R Z3984 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z4574,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),Z5772,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u52 52),Z6956,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4128 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1540,Z4716,Z1540,Z1540⟩,⟨(R Z2562 u52 52),(R (R (R Z6028 u4 4) u68 68) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3275,(R Z7233 u24 24),Z3275,Z3275⟩⟩,⟨⟨(R u21 Z1051 21),Z4272,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1774,(R Z4901 u8 8),Z1774,Z1774⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6539 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3512,(R Z7650 u24 24),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7743 u104 104),(R u65 Z20 65)⟩,⟨Z1134,Z4327,Z1134,Z1134⟩,⟨(R u37 Z1883 37),(R Z5078 u14 14),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2777 u38 38),Z6702,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4476,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),(R Z5177 u14 14),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2932 121),(R (R (R (R Z6828 u4 4) u24 24) u68 68) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z4024 u8 8),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1447,Z4620,Z1447,Z1447⟩,⟨Z2401,(R (R Z5955 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3158,(R Z7011 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z904,(R Z4166 u14 14),Z904,Z904⟩,⟨(R u27 Z1570 27),(R (R Z4764 u8 8) u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2615 u52 52),Z6170,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3331,(R Z7354 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R Z7809 u104 104),(R u1 Z40 1)⟩,⟨(R u21 Z1161 21),Z4368,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1903 101),(R Z5100 u14 14),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2805,(R (R Z6732 u4 4) u68 68),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z411 1),Z3841,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1353,Z4514,Z1353,Z1353⟩,⟨(R u108 Z2256 108),Z5381,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2950 57),(R (R Z6853 u4 4) u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z714,Z4060,Z714,Z714⟩,⟨Z1500,Z4659,Z1500,Z1500⟩,⟨Z2431,(R (R (R Z5984 u4 4) u24 24) u68 68),Z2431,Z2431⟩,⟨(R Z3209 u110 110),(R Z7087 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z936,Z4202,Z936,Z936⟩,⟨(R u16 Z1625 16),(R Z4827 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u116 Z2678 116),(R Z6261 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3386,Z7512,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z4410,Z1199,Z1199⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z5130 u14 14),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2837,(R (R Z6755 u4 4) u68 68),Z2837,Z2837⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨(R u91 Z1382 91),Z4546,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),Z5594,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2982 121),Z6899,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,Z4100,Z763,Z763⟩,⟨Z1528,Z4692,Z1528,Z1528⟩,⟨Z2488,(R (R Z6009 u4 4) u68 68),Z2488,Z2488⟩,⟨(R Z3262 u128 128),Z7178,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4244,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1726,(R Z4864 u8 8),Z1726,Z1726⟩,⟨(R u116 Z2694 116),(R Z6473 u24 24),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3449,(R (R Z7545 u104 104) u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3750,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1242,Z4442,Z1242,Z1242⟩,⟨(R u46 Z2134 46),(R Z5156 u14 14),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R (R Z6794 u4 4) u24 24) u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3992 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),Z4582,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z5785,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6973 u24 24),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R Z4134 u14 14),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1544,Z4724,Z1544,Z1544⟩,⟨(R u116 Z2570 116),Z6048,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3279,Z7252,Z3279,Z3279⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4288,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1791 u39 39),Z4962,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u101 Z2732 101),Z6563,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3519,(R (R Z7662 u24 24) u104 104),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R (R Z7681 u24 24) u128 128),(R u1 Z5 1)⟩,⟨(R u21 Z1101 21),Z4300,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1814,(R Z5058 u14 14),Z1814,Z1814⟩,⟨Z2753,Z6590,Z2753,Z2753⟩⟩,⟨⟨Z294,Z3763,Z294,Z294⟩,⟨Z1247,Z4452,Z1247,Z1247⟩,⟨(R u108 Z2147 108),(R Z5162 u14 14),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u116 Z2898 116),(R (R Z6801 u4 4) u68 68),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4000 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4596,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),Z5819,(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨(R u57 Z3118 57),Z6982,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4144 u14 14),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1550,(R (R Z4751 u8 8) u14 14),Z1550,Z1550⟩,⟨(R u116 Z2578 116),Z6082,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3284,(R Z7269 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3599,Z7761,(R u65 Z25 65)⟩,⟨Z1139,Z4343,Z1139,Z1139⟩,⟨(R u101 Z1891 101),(R Z5088 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,(R (R Z6717 u4 4) u68 68),Z2794,Z2794⟩⟩,⟨⟨Z350,Z3820,Z350,Z350⟩,⟨Z1307,Z4490,Z1307,Z1307⟩,⟨(R u108 Z2200 108),(R Z5187 u14 14),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2939 121),(R (R Z6836 u4 4) u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,(R Z4036 u8 8),Z647,Z647⟩,⟨(R u21 Z1467 21),Z4638,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2411,(R (R Z5962 u4 4) u68 68),Z2411,Z2411⟩,⟨Z3173,(R Z7030 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z920,(R Z4176 u14 14),Z920,Z920⟩,⟨(R u91 Z1586 91),(R Z4792 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2623 116),Z6198,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3343,(R Z7362 u104 104),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7846,(R u1 Z45 1)⟩,⟨Z1180,Z4382,Z1180,Z1180⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z5108 u14 14),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨Z2813,(R (R Z6739 u4 4) u68 68),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z4524,Z1358,Z1358⟩,⟨(R u108 Z2261 108),Z5457,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2955 57),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4070,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1507,Z4668,Z1507,Z1507⟩,⟨(R u46 Z2437 46),(R (R Z5990 u4 4) u68 68),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3221,Z7132,Z3221,Z3221⟩⟩,⟨⟨(R u91 Z967 91),Z4212,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4842 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2683 116),Z6357,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3413,Z7522,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1231,Z4420,Z1231,Z1231⟩,⟨(R u57 Z2074 57),(R Z5135 u14 14),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2853,(R (R (R Z6763 u4 4) u68 68) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z504,Z3891,Z504,Z504⟩,⟨(R u91 Z1388 91),Z4556,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5689,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6930,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z770,Z4114,Z770,Z770⟩,⟨Z1533,Z4702,Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R Z6021 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,Z7205,Z3268,Z3268⟩⟩,⟨⟨Z1026,Z4256,Z1026,Z1026⟩,⟨Z1759,(R Z4886 u8 8),Z1759,Z1759⟩,⟨(R u116 Z2699 116),Z6494,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3489,(R Z7633 u24 24),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R Z7696 u128 128),(R u1 Z10 1)⟩,⟨(R u21 Z1105 21),Z4310,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1819,(R Z5069 u14 14),Z1819,Z1819⟩,⟨Z2762,(R Z6600 u128 128),Z2762,Z2762⟩⟩,⟨⟨Z298,Z3784,Z298,Z298⟩,⟨Z1251,Z4460,Z1251,Z1251⟩,⟨(R u108 Z2159 108),(R Z5169 u14 14),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2918 57),(R (R (R Z6818 u4 4) u24 24) u68 68),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4008 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1425 91),Z4604,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z5848,Z2382,Z2382⟩,⟨(R u121 Z3138 121),Z6996,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z872 65),(R Z4152 u14 14),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1554 27),(R (R Z4755 u8 8) u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2582 116),(R Z6098 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3290,(R Z7291 u128 128),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7768 u128 128),(R u65 Z29 65)⟩,⟨(R Z1143 u85 85),Z4354,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),(R Z5092 u14 14),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2798,(R (R Z6722 u4 4) u68 68),Z2798,Z2798⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z3826,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1330,Z4500,Z1330,Z1330⟩,⟨Z2222,(R Z5191 u14 14),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,(R Z4044 u8 8),Z666,Z666⟩,⟨Z1483,Z4646,Z1483,Z1483⟩,⟨Z2418,(R (R Z5967 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3180,Z7039,Z3180,Z3180⟩⟩,⟨⟨Z929,(R Z4184 u14 14),Z929,Z929⟩,⟨(R u91 Z1596 91),(R Z4803 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2630 116),Z6224,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3375,Z7395,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,Z4396,Z1184,Z1184⟩,⟨(R u101 Z1998 101),(R Z5114 u14 14),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,(R (R Z6746 u4 4) u68 68),Z2824,Z2824⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u27 Z1368 27),Z4532,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2265 108),Z5490,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z6877 u4 4) u68 68) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4078,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1515,Z4678,Z1515,Z1515⟩,⟨(R u16 Z2444 16),(R (R Z5994 u4 4) u68 68),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3236,(R Z7144 u128 128),Z3236,Z3236⟩⟩,⟨⟨(R u91 Z977 91),Z4222,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4849 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2687 116),Z6382,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3433,(R Z7531 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3724,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1235,Z4428,Z1235,Z1235⟩,⟨(R u121 Z2102 121),(R Z5144 u14 14),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2857,(R (R Z6769 u4 4) u68 68),Z2857,Z2857⟩⟩,⟨⟨Z509,(R (R Z3979 u8 8) u14 14),Z509,Z509⟩,⟨(R u91 Z1393 91),Z4564,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z5737,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6949,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4122 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1537,Z4710,Z1537,Z1537⟩,⟨Z2551,(R (R (R Z6025 u4 4) u68 68) u128 128),Z2551,Z2551⟩,⟨Z3272,(R Z7214 u128 128),Z3272,Z3272⟩⟩,⟨⟨(R Z1036 u68 68),Z4264,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1763,(R Z4898 u8 8),Z1763,Z1763⟩,⟨(R u37 Z2708 37),Z6526,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3508,(R (R Z7644 u24 24) u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,Z7738,(R u1 Z17 1)⟩,⟨Z1115,Z4320,Z1115,Z1115⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5073 u14 14),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2771,(R Z6621 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3792,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4468,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2181,(R Z5174 u14 14),Z2181,Z2181⟩,⟨(R u57 Z2929 57),(R (R (R Z6824 u4 4) u24 24) u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4016 u8 8),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1429 91),Z4612,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z5869,Z2389,Z2389⟩,⟨(R u121 Z3149 121),(R Z7001 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z896,(R Z4160 u14 14),Z896,Z896⟩,⟨(R u27 Z1564 27),(R (R Z4759 u8 8) u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,(R Z6137 u104 104),Z2586,Z2586⟩,⟨Z3322,(R Z7338 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7790 u128 128),(R u65 Z33 65)⟩,⟨Z1147,Z4362,Z1147,Z1147⟩,⟨(R u101 Z1899 101),(R Z5096 u14 14),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,(R (R Z6729 u4 4) u68 68),Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z3833,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨Z1347,Z4508,Z1347,Z1347⟩,⟨(R u108 Z2253 108),Z5276,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z6847 u4 4) u68 68) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z702,(R Z4052 u14 14),Z702,Z702⟩,⟨Z1496,Z4654,Z1496,Z1496⟩,⟨Z2428,(R (R Z5976 u4 4) u68 68),Z2428,Z2428⟩,⟨(R Z3206 u128 128),(R Z7067 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z933,Z4192,Z933,Z933⟩,⟨(R u16 Z1616 16),(R Z4810 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u116 Z2675 116),Z6257,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3382,(R (R Z7504 u24 24) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u85 85),Z4404,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2032 u38 38) u39 39),(R Z5127 u14 14),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨(R Z2831 u39 39),(R (R (R Z6752 u4 4) u24 24) u68 68),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z480 u14 14),Z3875,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1379 91),Z4540,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),Z5550,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2979 121),Z6887,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4090,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R Z1525 u14 14),Z4686,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u46 (R u16 Z2451 16) 46),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨(R Z3258 u128 128),Z7170,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z985,Z4232,Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4857 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2691 116),(R (R Z6461 u24 24) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3445,(R Z7541 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3746,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1239,Z4436,Z1239,Z1239⟩,⟨(R u46 Z2122 46),(R Z5153 u14 14),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨Z2862,(R (R Z6776 u4 4) u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u27 Z522 27),(R Z3986 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z4576,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z5773,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6957,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4130 u14 14),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1541,Z4718,Z1541,Z1541⟩,⟨(R Z2563 u52 52),Z6030,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3276,(R Z7235 u24 24),Z3276,Z3276⟩⟩,⟨⟨(R u21 Z1053 21),Z4276,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z1786 u39 39),(R Z4902 u8 8),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6540 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3514,(R (R Z7652 u24 24) u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7745 u104 104),(R u65 Z21 65)⟩,⟨Z1135,Z4328,Z1135,Z1135⟩,⟨(R u37 Z1885 37),(R Z5079 u14 14),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),(R Z6706 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z335,Z3814,Z335,Z335⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4480,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),(R Z5181 u14 14),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z6829 u4 4) u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z4026 u8 8),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u21 Z1449 21),Z4624,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2403 u39 39),(R (R Z5956 u4 4) u68 68),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3160,(R Z7014 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z906,(R Z4168 u14 14),Z906,Z906⟩,⟨(R u27 Z1571 27),(R (R Z4765 u8 8) u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2616 u52 52),Z6178,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3335,Z7357,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7810 u104 104),(R u1 Z41 1)⟩,⟨(R u21 Z1162 21),Z4370,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1904 101),(R Z5101 u14 14),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2806,(R (R Z6734 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,Z4516,Z1354,Z1354⟩,⟨(R u108 Z2257 108),Z5399,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2951 57),(R (R Z6854 u4 4) u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4062,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1501,Z4660,Z1501,Z1501⟩,⟨Z2432,(R (R Z5985 u4 4) u68 68),Z2432,Z2432⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7094 u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u27 Z941 27),Z4204,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1628 u24 24),(R Z4831 u8 8),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2679 116),Z6282,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3390,Z7513,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1200 u85 85),Z4412,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5131 u14 14),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2839,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2839,Z2839⟩⟩,⟨⟨Z492,Z3883,Z492,Z492⟩,⟨(R u91 Z1383 91),Z4548,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),Z5595,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2998,(R Z6900 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z764,Z4102,Z764,Z764⟩,⟨Z1529,Z4694,Z1529,Z1529⟩,⟨(R u57 Z2490 57),(R (R Z6010 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,(R Z7180 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4246,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨(R Z1733 u38 38),(R Z4867 u8 8),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2695 116),(R Z6485 u24 24),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3469,(R Z7560 u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z285,Z3752,Z285,Z285⟩,⟨Z1243,Z4444,Z1243,Z1243⟩,⟨(R u46 Z2135 46),(R Z5157 u14 14),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6795 u4 4) u68 68),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3994 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z4584,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2325 u110 110),Z5788,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3105,(R (R Z6974 u24 24) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4136 u14 14),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1545,Z4726,Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z6064,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3280,Z7254,Z3280,Z3280⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4290,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1799,Z4979,Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6564,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3521,(R (R Z7664 u24 24) u104 104),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R (R Z7687 u24 24) u128 128),(R u1 Z6 1)⟩,⟨(R u21 Z1102 21),Z4304,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1815,(R Z5061 u14 14),Z1815,Z1815⟩,⟨Z2754,Z6594,Z2754,Z2754⟩⟩,⟨⟨Z295,Z3775,Z295,Z295⟩,⟨Z1248,Z4454,Z1248,Z1248⟩,⟨Z2152,(R Z5163 u14 14),Z2152,Z2152⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6803 u4 4) u68 68),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z560,(R Z4002 u8 8),Z560,Z560⟩,⟨(R u91 Z1422 91),Z4598,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),Z5829,(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨(R u121 Z3132 121),Z6990,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4146 u14 14),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,(R (R Z4752 u8 8) u14 14),Z1551,Z1551⟩,⟨(R u116 Z2579 116),Z6084,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3285,(R (R Z7271 u104 104) u128 128),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3603,(R Z7762 u128 128),(R u65 Z26 65)⟩,⟨Z1140,Z4344,Z1140,Z1140⟩,⟨(R u101 Z1892 101),(R Z5089 u14 14),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,(R (R (R Z6719 u4 4) u24 24) u68 68),Z2795,Z2795⟩⟩,⟨⟨Z352,Z3823,Z352,Z352⟩,⟨Z1321,Z4492,Z1321,Z1321⟩,⟨(R u108 Z2201 108),(R Z5188 u14 14),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2940 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,(R Z4038 u8 8),Z648,Z648⟩,⟨Z1470,Z4640,Z1470,Z1470⟩,⟨Z2414,(R (R Z5964 u4 4) u68 68),Z2414,Z2414⟩,⟨(R u46 Z3174 46),Z7034,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z922,(R Z4178 u14 14),Z922,Z922⟩,⟨(R u91 Z1590 91),(R Z4800 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2624 116),(R Z6204 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3347,(R Z7372 u104 104),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R Z7848 u128 128),(R u65 Z66 65)⟩,⟨Z1181,Z4384,Z1181,Z1181⟩,⟨(R u101 Z1995 101),(R Z5110 u14 14),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2815,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1362 27),Z4526,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2262 108),Z5469,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2956 57),(R (R (R (R Z6862 u4 4) u68 68) u104 104) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z724,Z4072,Z724,Z724⟩,⟨Z1509,Z4670,Z1509,Z1509⟩,⟨(R u46 Z2438 46),(R (R Z5991 u4 4) u68 68),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3232,Z7134,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z970 91),Z4214,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z4843 u8 8),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2684 116),Z6364,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3415,(R Z7523 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1232,Z4422,Z1232,Z1232⟩,⟨(R u121 Z2093 121),(R Z5136 u14 14),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,(R (R Z6765 u4 4) u68 68),Z2854,Z2854⟩⟩,⟨⟨Z506,(R Z3974 u8 8),Z506,Z506⟩,⟨(R u91 Z1389 91),Z4558,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5734,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6931 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4116,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1534,Z4704,Z1534,Z1534⟩,⟨Z2537,(R (R Z6022 u4 4) u68 68),Z2537,Z2537⟩,⟨Z3269,Z7206,Z3269,Z3269⟩⟩,⟨⟨(R u116 Z1028 116),Z4258,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1760,(R Z4887 u8 8),Z1760,Z1760⟩,⟨Z2700,Z6498,Z2700,Z2700⟩,⟨Z3491,(R Z7640 u24 24),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R Z7731 u128 128),(R u1 Z11 1)⟩,⟨Z1112,Z4312,Z1112,Z1112⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z5070 u14 14),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨Z2764,(R Z6609 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3786,Z300,Z300⟩,⟨Z1252,Z4462,Z1252,Z1252⟩,⟨Z2163,(R Z5170 u14 14),Z2163,Z2163⟩,⟨(R u57 Z2924 57),(R (R (R Z6819 u4 4) u24 24) u68 68),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4010 u8 8),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1426 91),Z4606,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2383,Z5849,Z2383,Z2383⟩,⟨(R u121 Z3142 121),Z6998,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4154 u14 14),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),(R (R Z4756 u8 8) u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2583 116),Z6113,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3317,Z7310,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7771 u104 104),(R u65 Z30 65)⟩,⟨(R Z1144 u85 85),Z4356,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),(R Z5093 u14 14),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2799,Z2799⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3829,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1331,Z4502,Z1331,Z1331⟩,⟨(R u108 Z2250 108),(R Z5192 u14 14),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2944 121),(R (R Z6843 u4 4) u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z668,(R Z4046 u8 8),Z668,Z668⟩,⟨Z1489,Z4648,Z1489,Z1489⟩,⟨Z2420,(R (R Z5968 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3193,(R Z7045 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z930,(R Z4186 u14 14),Z930,Z930⟩,⟨(R u91 Z1597 91),(R Z4806 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z6238,Z2639,Z2639⟩,⟨Z3376,(R Z7501 u24 24),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z4398,Z1193,Z1193⟩,⟨(R u101 Z1999 101),(R Z5115 u14 14),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2827 u39 39),(R (R (R Z6747 u4 4) u68 68) u128 128),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u27 Z1369 27),Z4534,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2266 108),Z5493,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2976 121),(R (R Z6881 u4 4) u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4080,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,Z4680,Z1518,Z1518⟩,⟨(R u16 Z2445 16),(R (R Z5995 u4 4) u68 68),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3237,(R Z7147 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z979 91),Z4224,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4852 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2688 116),Z6393,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3437,Z7536,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3742,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1236,Z4430,Z1236,Z1236⟩,⟨(R u121 Z2106 121),(R Z5145 u14 14),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R Z6770 u4 4) u68 68),Z2858,Z2858⟩⟩,⟨⟨Z510,(R (R Z3980 u8 8) u14 14),Z510,Z510⟩,⟨Z1394,Z4568,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z5760,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,Z6950,Z3052,Z3052⟩⟩,⟨⟨(R Z775 u80 80),(R Z4124 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1538,Z4712,Z1538,Z1538⟩,⟨Z2558,(R (R (R Z6026 u4 4) u68 68) u128 128),Z2558,Z2558⟩,⟨Z3273,(R Z7229 u24 24),Z3273,Z3273⟩⟩,⟨⟨(R u21 Z1044 21),Z4266,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1765,(R Z4899 u8 8),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6534,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3509,(R Z7647 u24 24),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,Z7739,(R (R u1 Z18 1) u5 5)⟩,⟨Z1132,Z4324,Z1132,Z1132⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5074 u14 14),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2774 u38 38),(R (R Z6628 u104 104) u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4470,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2188,(R Z5175 u14 14),Z2188,Z2188⟩,⟨(R u121 Z2930 121),(R (R (R Z6826 u4 4) u24 24) u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,(R Z4018 u8 8),Z618,Z618⟩,⟨(R u91 Z1430 91),Z4616,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,(R (R Z5953 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7006,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z898,(R Z4162 u14 14),Z898,Z898⟩,⟨(R u27 Z1565 27),(R (R Z4761 u8 8) u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,Z6162,Z2592,Z2592⟩,⟨Z3326,(R (R Z7342 u24 24) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7795 u128 128),(R u65 Z34 65)⟩,⟨Z1148,Z4364,Z1148,Z1148⟩,⟨(R u101 Z1901 101),(R Z5098 u14 14),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,(R (R (R Z6730 u4 4) u68 68) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨Z1350,Z4510,Z1350,Z1350⟩,⟨(R u108 Z2254 108),Z5294,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z703,Z4054,Z703,Z703⟩,⟨(R Z1498 u85 85),Z4656,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2429,(R (R (R Z5981 u4 4) u24 24) u68 68),Z2429,Z2429⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7083 u24 24),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z934,Z4196,Z934,Z934⟩,⟨(R u16 Z1618 16),(R Z4811 u8 8),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u116 Z2676 116),Z6258,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3384,(R Z7509 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u85 85),Z4406,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R Z5128 u14 14),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R Z2832 u39 39),(R (R Z6753 u4 4) u68 68),(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R Z484 u14 14),Z3876,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1380 91),Z4542,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),Z5568,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2980 121),(R Z6893 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4096,Z739,Z739⟩,⟨(R Z1526 u14 14),Z4688,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u16 Z2455 16),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3259 u128 128),(R Z7171 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z989,Z4238,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4858 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2692 116),(R (R Z6462 u24 24) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3446,(R Z7543 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3747,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1240,Z4438,Z1240,Z1240⟩,⟨(R u46 Z2124 46),(R Z5154 u14 14),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨Z2867,(R (R Z6777 u4 4) u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u27 Z528 27),(R Z3988 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1398 27),Z4578,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z5778,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6958 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4131 u14 14),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1542,Z4720,Z1542,Z1542⟩,⟨(R Z2565 u52 52),Z6036,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3277,(R Z7236 u24 24),Z3277,Z3277⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4280,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1787 u39 39),(R Z4909 u14 14),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6550,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3515,(R Z7655 u24 24),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7746 u104 104),(R u65 Z22 65)⟩,⟨Z1136,Z4332,Z1136,Z1136⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z5081 u14 14),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R Z2779 u38 38),(R (R Z6713 u4 4) u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z347,Z3816,Z347,Z347⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4482,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),(R Z5183 u14 14),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2934 121),(R (R Z6830 u4 4) u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4028 u8 8),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u21 Z1455 21),Z4628,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2404 u39 39),(R (R Z5957 u4 4) u68 68),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R u46 Z3166 46),(R (R Z7015 u104 104) u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z908,(R Z4170 u14 14),Z908,Z908⟩,⟨(R u91 Z1580 91),(R (R Z4766 u8 8) u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2618 u52 52),Z6180,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3337,Z7359,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R Z7811 u104 104) u128 128),(R u1 Z42 1)⟩,⟨(R u21 Z1163 21),Z4372,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1937 101),(R Z5103 u14 14),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2808,(R (R (R Z6736 u4 4) u24 24) u68 68),Z2808,Z2808⟩⟩,⟨⟨Z429,Z3858,Z429,Z429⟩,⟨Z1355,Z4518,Z1355,Z1355⟩,⟨(R u108 Z2258 108),Z5431,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z6855 u4 4) u68 68) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4064,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1502,Z4662,Z1502,Z1502⟩,⟨Z2433,(R (R Z5986 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3211,(R Z7108 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z945 27),Z4206,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,(R Z4834 u8 8),Z1634,Z1634⟩,⟨(R u116 Z2680 116),Z6286,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3403,Z7519,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3708,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1228,Z4414,Z1228,Z1228⟩,⟨Z2064,(R Z5132 u14 14),Z2064,Z2064⟩,⟨Z2840,(R (R Z6759 u4 4) u68 68),Z2840,Z2840⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨(R u91 Z1384 91),Z4550,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z5616,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6909 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z4106,Z765,Z765⟩,⟨Z1530,Z4696,Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R (R Z6012 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7185,Z3265,Z3265⟩⟩,⟨⟨Z1016,Z4248,Z1016,Z1016⟩,⟨(R Z1734 u38 38),(R Z4883 u8 8),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2696 116),(R Z6488 u24 24),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3470,Z7564,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z287,Z3754,Z287,Z287⟩,⟨Z1244,Z4446,Z1244,Z1244⟩,⟨(R u46 Z2136 46),(R Z5159 u14 14),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u116 Z2886 116),(R (R Z6796 u4 4) u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3995 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z4586,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2332 46),Z5798,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z3106 57),(R Z6977 u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4138 u14 14),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1546,Z4728,Z1546,Z1546⟩,⟨Z2573,Z6066,Z2573,Z2573⟩,⟨Z3281,Z7255,Z3281,Z3281⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4292,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1811,Z4988,Z1811,Z1811⟩,⟨(R u101 Z2738 101),(R Z6569 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3524,(R (R Z7665 u24 24) u104 104),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z7688,(R u1 Z7 1)⟩,⟨(R u21 Z1103 21),Z4306,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1817,(R Z5065 u14 14),Z1817,Z1817⟩,⟨Z2755,Z6596,Z2755,Z2755⟩⟩,⟨⟨Z296,Z3776,Z296,Z296⟩,⟨Z1249,Z4456,Z1249,Z1249⟩,⟨(R u108 Z2157 108),(R Z5165 u14 14),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2916 57),(R (R Z6804 u4 4) u68 68),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z565,(R Z4004 u8 8),Z565,Z565⟩,⟨(R u91 Z1423 91),Z4600,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),Z5843,(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨(R u121 Z3136 121),(R Z6991 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4148 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,(R (R Z4753 u8 8) u14 14),Z1552,Z1552⟩,⟨(R u116 Z2580 116),Z6090,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3287,Z7284,Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7766,(R u65 Z27 65)⟩,⟨Z1141,Z4346,Z1141,Z1141⟩,⟨(R u101 Z1893 101),(R Z5090 u14 14),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2796,(R (R Z6720 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨Z382,Z3824,Z382,Z382⟩,⟨Z1324,Z4494,Z1324,Z1324⟩,⟨(R u108 Z2203 108),(R Z5189 u14 14),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2941 121),(R (R (R Z6838 u4 4) u68 68) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z656,(R Z4040 u8 8),Z656,Z656⟩,⟨Z1476,Z4642,Z1476,Z1476⟩,⟨Z2415,(R (R Z5965 u4 4) u68 68),Z2415,Z2415⟩,⟨(R u46 Z3177 46),(R Z7035 u128 128),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z924,(R Z4180 u14 14),Z924,Z924⟩,⟨(R u91 Z1591 91),(R Z4801 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2626 116),Z6214,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3372,(R Z7374 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R Z7852 u128 128),(R u65 Z67 65)⟩,⟨Z1182,Z4388,Z1182,Z1182⟩,⟨(R u101 Z1996 101),(R Z5112 u14 14),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2819,(R (R Z6743 u4 4) u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1365 27),Z4528,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),Z5472,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2973 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4074,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1511,Z4672,Z1511,Z1511⟩,⟨(R u46 (R u16 Z2439 16) 46),(R (R Z5992 u4 4) u68 68),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3233,(R Z7136 u128 128),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z971 91),Z4218,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z4845 u8 8),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2685 116),Z6366,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3417,Z7528,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1233,Z4424,Z1233,Z1233⟩,⟨(R u121 Z2096 121),(R Z5137 u14 14),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,(R (R (R Z6767 u4 4) u24 24) u68 68),Z2855,Z2855⟩⟩,⟨⟨Z507,(R Z3976 u8 8),Z507,Z507⟩,⟨(R u91 Z1390 91),Z4560,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5735,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6947 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4118,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1535,Z4706,Z1535,Z1535⟩,⟨Z2541,(R (R Z6023 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3270,(R Z7207 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u116 Z1030 116),Z4260,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1761,(R Z4888 u8 8),Z1761,Z1761⟩,⟨(R u37 Z2703 37),Z6514,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3495,(R (R Z7642 u24 24) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R Z7733 u104 104),(R u1 Z15 1)⟩,⟨Z1113,Z4314,Z1113,Z1113⟩,⟨(R u108 Z1846 108),(R Z5071 u14 14),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2766,(R Z6618 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3789,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1253,Z4464,Z1253,Z1253⟩,⟨(R Z2168 u110 110),(R Z5171 u14 14),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z2926 57),(R (R (R Z6820 u4 4) u24 24) u68 68),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4012 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1427 91),Z4608,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2385,Z5850,Z2385,Z2385⟩,⟨(R u121 Z3143 121),Z6999,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z883,(R Z4156 u14 14),Z883,Z883⟩,⟨(R u27 Z1559 27),(R (R Z4757 u8 8) u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R Z6121 u24 24),Z2584,Z2584⟩,⟨Z3319,(R Z7312 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7773 u104 104),(R u65 Z31 65)⟩,⟨(R Z1145 u85 85),Z4358,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),(R Z5094 u14 14),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,(R (R Z6726 u4 4) u68 68),Z2800,Z2800⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3830,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1344,Z4504,Z1344,Z1344⟩,⟨(R u108 Z2251 108),Z5210,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2945 121),(R (R Z6845 u4 4) u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,(R Z4048 u8 8),Z669,Z669⟩,⟨(R Z1494 u85 85),Z4650,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2424,(R (R Z5973 u4 4) u68 68),Z2424,Z2424⟩,⟨Z3202,(R Z7052 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z931,(R Z4188 u14 14),Z931,Z931⟩,⟨(R u91 Z1598 91),(R Z4807 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R Z6245 u24 24),Z2646,Z2646⟩,⟨Z3378,(R Z7502 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z4400,Z1194,Z1194⟩,⟨(R u101 Z2000 101),(R Z5116 u14 14),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2829 u39 39),(R (R Z6748 u4 4) u68 68),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,⟨(R u27 Z1377 27),Z4536,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),Z5503,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z6882 u4 4) u68 68) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4084,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1522,Z4682,Z1522,Z1522⟩,⟨(R u46 Z2449 46),(R (R Z5996 u4 4) u68 68),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3251,Z7164,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z980 91),Z4228,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4855 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2689 116),(R Z6449 u24 24),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3441,Z7537,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3743,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1237,Z4432,Z1237,Z1237⟩,⟨Z2112,(R Z5148 u14 14),Z2112,Z2112⟩,⟨Z2859,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z511,(R Z3982 u8 8),Z511,Z511⟩,⟨(R u27 Z1395 27),Z4572,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),Z5767,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6951 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z776,(R Z4126 u14 14),Z776,Z776⟩,⟨Z1539,Z4714,Z1539,Z1539⟩,⟨Z2560,(R (R (R Z6027 u4 4) u68 68) u128 128),Z2560,Z2560⟩,⟨Z3274,(R (R Z7230 u24 24) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u21 Z1046 21),Z4270,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1773,(R Z4900 u8 8),Z1773,Z1773⟩,⟨(R u37 Z2714 37),(R Z6538 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3510,(R Z7649 u24 24),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7740 u128 128),(R u65 Z19 65)⟩,⟨Z1133,Z4326,Z1133,Z1133⟩,⟨(R u37 Z1882 37),(R Z5076 u14 14),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2776 u38 38),Z6678,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z332,Z3811,Z332,Z332⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4472,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2191 u44 44),(R Z5176 u14 14),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2931 121),(R (R (R Z6827 u4 4) u24 24) u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z4022 u8 8),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1446,Z4618,Z1446,Z1446⟩,⟨Z2395,(R (R Z5954 u4 4) u68 68),Z2395,Z2395⟩,⟨Z3155,(R Z7008 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z901,(R Z4164 u14 14),Z901,Z901⟩,⟨(R u27 Z1566 27),(R (R Z4762 u8 8) u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z6166 u128 128),Z2594,Z2594⟩,⟨Z3327,Z7353,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7796 u128 128),Z35⟩,⟨(R u21 Z1160 21),Z4366,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1902 101),(R Z5099 u14 14),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,(R (R Z6731 u4 4) u68 68),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z408 1),Z3840,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,Z4512,Z1352,Z1352⟩,⟨(R u108 Z2255 108),Z5341,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2949 57),(R (R Z6851 u4 4) u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4058,Z705,Z705⟩,⟨(R Z1499 u85 85),Z4658,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2430,(R (R (R Z5982 u4 4) u24 24) u68 68),Z2430,Z2430⟩,⟨(R (R Z3208 u110 110) u128 128),Z7085,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z935,Z4198,Z935,Z935⟩,⟨(R u16 Z1622 16),(R Z4826 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u116 Z2677 116),Z6260,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3385,(R Z7510 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3692,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z4408,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R Z5129 u14 14),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨Z2834,(R (R Z6754 u4 4) u68 68),Z2834,Z2834⟩⟩,⟨⟨(R Z485 u14 14),Z3880,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1381 91),Z4544,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),Z5571,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2981 121),Z6898,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z4098,Z761,Z761⟩,⟨Z1527,Z4690,Z1527,Z1527⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R Z6000 u4 4) u68 68) u104 104),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,⟨(R Z3260 u128 128),Z7174,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4240,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1712,(R Z4861 u8 8),Z1712,Z1712⟩,⟨(R u116 Z2693 116),(R (R Z6464 u24 24) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3447,(R Z7544 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3749,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1241,Z4440,Z1241,Z1241⟩,⟨Z2126,(R Z5155 u14 14),Z2126,Z2126⟩,⟨Z2873,(R (R (R Z6778 u4 4) u68 68) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u27 Z531 27),(R Z3990 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z4580,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),Z5782,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6972 u24 24),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4132 u14 14),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1543,Z4722,Z1543,Z1543⟩,⟨(R u116 Z2568 116),Z6038,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3278,Z7248,Z3278,Z3278⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4286,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1788 u39 39),(R Z4914 u14 14),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u101 Z2729 101),Z6552,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3517,(R Z7658 u24 24),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7747 u104 104) u128 128),(R u65 Z23 65)⟩,⟨Z1137,Z4336,Z1137,Z1137⟩,⟨(R u101 Z1889 101),(R Z5084 u14 14),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,(R (R Z6714 u4 4) u68 68),Z2790,Z2790⟩⟩,⟨⟨Z348,Z3817,Z348,Z348⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4486,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),(R Z5185 u14 14),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4030 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1456 21),Z4634,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2406 u39 39),(R (R Z5958 u4 4) u68 68),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3169,Z7028,Z3169,Z3169⟩⟩,⟨⟨Z914,(R Z4172 u14 14),Z914,Z914⟩,⟨(R u91 Z1584 91),(R Z4777 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2619 u52 52),(R Z6185 u24 24),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3339,Z7360,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7815 u104 104),(R u1 Z43 1)⟩,⟨(R u21 Z1164 21),Z4378,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1938 101),(R Z5105 u14 14),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2810,(R (R Z6737 u4 4) u68 68),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z4520,Z1356,Z1356⟩,⟨(R u108 Z2259 108),Z5437,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2953 57),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4066,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1504,Z4664,Z1504,Z1504⟩,⟨Z2434,(R (R Z5988 u4 4) u68 68),Z2434,Z2434⟩,⟨Z3219,(R Z7115 u24 24),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z954 27),Z4208,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z4836 u8 8),Z1643,Z1643⟩,⟨(R u116 Z2681 116),Z6288,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3408,Z7520,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,Z4416,Z1229,Z1229⟩,⟨(R u57 Z2067 57),(R Z5133 u14 14),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2841,(R (R Z6761 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨Z499,Z3886,Z499,Z499⟩,⟨(R u91 Z1385 91),Z4552,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),Z5634,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6918,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z766,Z4108,Z766,Z766⟩,⟨Z1531,Z4698,Z1531,Z1531⟩,⟨(R u121 Z2519 121),(R (R Z6018 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,(R Z7187 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u116 Z1019 116),Z4252,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1735 u38 38),(R Z4884 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2697 116),(R (R Z6489 u24 24) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3472,(R Z7565 u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1245,Z4448,Z1245,Z1245⟩,⟨(R Z2141 u44 44),(R Z5160 u14 14),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2889,(R (R Z6797 u4 4) u68 68),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),(R Z3996 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z4588,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2341 46),Z5800,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z3111 57),(R Z6979 u24 24),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z830,(R Z4140 u14 14),Z830,Z830⟩,⟨Z1547,Z4730,Z1547,Z1547⟩,⟨Z2574,(R Z6070 u104 104),Z2574,Z2574⟩,⟨Z3282,(R Z7257 u104 104),Z3282,Z3282⟩⟩,⟨⟨Z1095,Z4296,Z1095,Z1095⟩,⟨Z1812,Z5020,Z1812,Z1812⟩,⟨(R u101 Z2740 101),(R Z6570 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3525,(R (R (R Z7666 u24 24) u104 104) u128 128),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39350 ok39350)
