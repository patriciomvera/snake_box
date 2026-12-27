import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20132 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9372081006510169096264) (lf 155655) (lf 155655)) (node (lf 138001528627387) (lf 9445732855025110859812) (lf 138001528627387) (lf 138001528627387)) (lf 1108016365720846502) (lf 1116999920441557020)) (node (node (lf 117108525703317) (lf 1153006175592538138) (lf 117108525703317) (lf 117108525703317)) (node (lf 1035945575462789314) (lf 8707863122861712195676) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2023603) (lf 1026922978950807610)) (node (node (lf 121508719730843) (lf 1153002877997809684) (lf 121508719730843) (lf 121508719730843)) (lf 1744981) (lf 114852675792889672658288700) (lf 1144052856904466556)) (node (node (lf 130304812884133) (lf 8117450179329202356244) (lf 130304812884133) (lf 130304812884133)) (lf 558497487125119004) (lf 3490077) (lf 1026930677478359112))) (node (node (node (lf 1597579) (lf 81373390331924) (lf 1597579) (lf 1597579)) (node (lf 558479892791328796) (lf 1071971073140588604) (lf 558479892791328796) (lf 558479892791328796)) (lf 1126030764565946594) (lf 116561320149076)) (node (node (lf 10268893331) (lf 999902479355985980) (lf 10268893331) (lf 10268893331)) (lf 14027399367) (lf 7852433461) (lf 1144024265844047944)) (node (node (lf 14966579343) (lf 882808890587643964) (lf 14966579343) (lf 14966579343)) (lf 134705007206549) (lf 9445872513900345131196) (lf 1035920283741765660)) (node (node (lf 93091568025198314593337380) (lf 8707863083279293595668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699579551) (lf 3547567) (lf 136355549347960))) (node (node (node (lf 13356032135) (lf 114361222938704) (lf 13356032135) (lf 13356032135)) (node (lf 12819325087) (lf 1071971073677459524) (lf 12819325087) (lf 12819325087)) (lf 130307497500845) (lf 102266125246522)) (node (node (lf 1253525) (lf 1112510067527876678) (lf 1253525) (lf 1253525)) (lf 1925259) (lf 2040055) (lf 126453166162016)) (node (node (lf 95119098552483) (lf 990900779202871366) (lf 95119098552483) (lf 95119098552483)) (lf 16711852233) (lf 140203773386943) (lf 9297969746852769595420)) (node (node (lf 417815) (lf 8191237158922709663770) (lf 417815) (lf 417815)) (lf 15504023779) (lf 3424633) (lf 131954818515016))) (node (node (node (lf 14161191059) (lf 936847138716516372) (lf 14161191059) (lf 14161191059)) (node (lf 450406147057819714) (lf 9445723866517553774662) (lf 450406147057819714) (lf 450406147057819714)) (lf 132507192107217) (lf 837768496066019380)) (node (node (lf 1286173) (lf 999920069864292403) (lf 1286173) (lf 1286173)) (lf 5436457032) (lf 16980598971) (lf 1135032463510175844)) (node (node (lf 8412490009117514285188) (lf 130857722560620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16846135515) (lf 8658034785) (lf 9372062967922403770396)) (node (node (lf 3825639449) (lf 7674692301558441803812) (lf 3825639449) (lf 3825639449)) (lf 134706081079493) (lf 900827138058944536) (lf 9371846808334429126708)))) (node (node (node (node (lf 36286165565446) (lf 1135043453861691488) (lf 36286165565446) (lf 36286165565446)) (node (lf 9224227824150620029082) (lf 8191237177614407335996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6913040457) (lf 94568604327966)) (node (node (lf 117110136348821) (lf 1112503468176310308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1646665) (lf 1153052361389768798) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 1135009370007896122)) (node (node (lf 121508719730837) (lf 936833394418515994) (lf 121508719730837) (lf 121508719730837)) (lf 14295916741) (lf 139105067180221) (lf 9371846792941266337816)) (node (node (lf 129754989961380) (lf 8191246162823429537812) (lf 129754989961380) (lf 129754989961380)) (lf 139103053717661) (lf 3391797) (lf 1135017068535447624))) (node (node (node (lf 7158066364012550996100) (lf 135800021958682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 139100906021037) (lf 8707863105269526151228) (lf 139100906021037) (lf 139100906021037)) (lf 8322392164) (lf 125355600994404)) (node (node (lf 10671546515) (lf 936856486645727300) (lf 10671546515) (lf 10671546515)) (lf 745551) (lf 16712114357) (lf 1026937272601968724)) (node (node (lf 1302685) (lf 999902480899489852) (lf 1302685) (lf 1302685)) (lf 12618104422856248573974) (lf 9445872510601273245884) (lf 1144006674798854172)) (node (node (lf 103916265447573) (lf 7305649328194964455450) (lf 103916265447573) (lf 103916265447573)) (lf 139652943757470) (lf 3490135) (lf 837768498280611892))) (node (node (node (lf 589848) (lf 129754385727596) (lf 589848) (lf 589848)) (node (lf 499769) (lf 9445723865418042146884) (lf 499769) (lf 499769)) (lf 8855504637150434525356) (lf 13087637600)) (node (node (lf 261225272941174802) (lf 130855172726854) (lf 261225272941174802) (lf 261225272941174802)) (lf 15906513101) (lf 2039929) (lf 136348770959456)) (node (node (lf 99517413531813) (lf 1153030365788504134) (lf 99517413531813) (lf 99517413531813)) (lf 136353804878024) (lf 9445881518900173848766) (lf 1080973872201269276)) (node (node (lf 1515687) (lf 8707755000186771390490) (lf 1515687) (lf 1515687)) (lf 8634112179769926238370) (lf 3375485) (lf 1117009267364134996))) (node (node (node (lf 1220629) (lf 738675004706947098) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 1071986466974695494) (lf 125907840344261) (lf 125907840344261)) (lf 132507124990160) (lf 107214464090164)) (node (node (lf 4093878299) (lf 1062971569863491678) (lf 4093878299) (lf 4093878299)) (lf 16174948557) (lf 16846250171) (lf 1117019164512288870)) (node (node (lf 11342766243) (lf 7231817312605183361044) (lf 11342766243) (lf 11342766243)) (lf 14967070875) (lf 141304224751857) (lf 1144008873956327454)) (node (node (lf 8120639513) (lf 8191237164420267802660) (lf 8120639513) (lf 8120639513)) (lf 1099008066820260036) (lf 131954482806808) (lf 9371900862525073948744)))) (node (node (node (node (lf 1335429) (lf 1117024664285020260) (lf 1335429) (lf 1335429)) (node (lf 4094124085) (lf 7674737350748855124028) (lf 4094124085) (lf 4094124085)) (lf 8053899336) (lf 1116979578335592478)) (node (node (lf 7822230220957885309074) (lf 891816092325429308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 5436416071) (lf 8389599349) (lf 109964249792584)) (node (node (lf 157236471259158) (lf 1153006176532693018) (lf 157236471259158) (lf 157236471259158)) (lf 14832804037) (lf 141304224653533) (lf 9371657643955939688476)) (node (node (lf 417827) (lf 8117504222524730900500) (lf 417827) (lf 417827)) (lf 1135028616763637916) (lf 3408183) (lf 16107503712))) (node (node (node (lf 107763146588293) (lf 107761669537843) (lf 107763146588293) (lf 107763146588293)) (node (lf 139100905971869) (lf 8117459212916736180292) (lf 139100905971869) (lf 139100905971869)) (lf 139104396091621) (lf 16107503755)) (node (node (lf 14429642887) (lf 999906881429028932) (lf 14429642887) (lf 14429642887)) (lf 1679555) (lf 16443547861) (lf 1135023667417153620)) (node (node (lf 303139) (lf 891820487888912452) (lf 303139) (lf 303139)) (lf 14430036119) (lf 1720445434923499614) (lf 94568469757980)) (node (node (lf 134702859460773) (lf 7305757414586021543962) (lf 134702859460773) (lf 134702859460773)) (lf 70925010329681) (lf 3490145) (lf 1135006073687605300))) (node (node (node (lf 86871016292486) (lf 16577839246) (lf 86871016292486) (lf 86871016292486)) (node (lf 565315) (lf 8117504250012521594950) (lf 565315) (lf 565315)) (lf 140203907735787) (lf 16107724972)) (node (node (lf 405355854314037266) (lf 990906279244038224) (lf 405355854314037266) (lf 405355854314037266)) (lf 1062970472298815684) (lf 17249018041) (lf 139647305891936)) (node (node (lf 125906229469349) (lf 130855843512400) (lf 125906229469349) (lf 125906229469349)) (lf 136353804779672) (lf 70927023841377) (lf 9371909845535072895004)) (node (node (lf 1466535) (lf 8191291202118238208026) (lf 1466535) (lf 1466535)) (lf 7852630117) (lf 3359103) (lf 136350985551968))) (node (node (node (lf 46732801187861) (lf 882803943590625306) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 8707854109065387671632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 958515) (lf 131954483036212)) (node (node (lf 6241361941) (lf 1153043562411065438) (lf 6241361941) (lf 6241361941)) (lf 3320801289020732096530) (lf 68727732019293) (lf 136355549110392)) (node (node (lf 15503515783) (lf 7231862348601457147924) (lf 15503515783) (lf 15503515783)) (lf 1810525) (lf 141304291852528) (lf 11544100960)) (node (node (lf 12416524441) (lf 9445624768634053771300) (lf 12416524441) (lf 12416524441)) (lf 9003074083391570215076) (lf 94568470110236) (lf 1144024264971386952)))) (node (node (node (node (lf 1335431) (lf 1144052859924365436) (lf 1335431) (lf 1335431)) (node (lf 68723570860085) (lf 9445624781828193304636) (lf 68723570860085) (lf 68723570860085)) (lf 15906726115) (lf 102265856811066)) (node (node (lf 2080579607) (lf 1112503469786923068) (lf 2080579607) (lf 2080579607)) (lf 598085) (lf 8389566549) (lf 1117002668079775816)) (node (node (lf 14966579355) (lf 990882087505199140) (lf 14966579355) (lf 14966579355)) (lf 14295802005) (lf 139104664527037) (lf 900812294920405020)) (node (node (lf 1466531) (lf 9445669795834234535956) (lf 1466531) (lf 1466531)) (lf 69825498701911) (lf 3375425) (lf 131956697530468))) (node (node (node (lf 10134610055) (lf 108861181182003) (lf 10134610055) (lf 10134610055)) (node (lf 1135011022429913244) (lf 9445624786226239815748) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 139104396091565) (lf 138549740527740)) (node (node (lf 1261038683667218452) (lf 936857586157355078) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 1794243) (lf 991351) (lf 1117010364661170262)) (node (node (lf 3489964066) (lf 1062957273729302596) (lf 3489964066) (lf 3489964066)) (lf 14430150809) (lf 141304358887615) (lf 1144008873822109724)) (node (node (lf 9002857885867424759956) (lf 8707709964190497603610) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1585337444088922192) (lf 3539303) (lf 1135009372222488634))) (node (node (node (lf 1812111379) (lf 846758097833058324) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 9445669823322025230406) (lf 1728707) (lf 1728707)) (lf 139654084813034) (lf 138550008963196)) (node (node (lf 8043492070650799079562) (lf 130855843815504) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1712209) (lf 8523833403) (lf 131956697751652)) (node (node (lf 125905692565637) (lf 1153042460416409692) (lf 125905692565637) (lf 125905692565637)) (lf 6241869851) (lf 8658083937) (lf 1144000075715575836)) (node (node (lf 2023591) (lf 8191345245313766752282) (lf 2023591) (lf 2023591)) (lf 107598678076771388835266596) (lf 92369178419224) (lf 1135043457082949752))) (node (node (node (lf 99516339626131) (lf 936847139119169562) (lf 99516339626131) (lf 99516339626131)) (node (lf 8412670172895966150788) (lf 1071978771064275024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007267) (lf 1135014320561684532)) (node (node (lf 12684861595) (lf 990873291412176916) (lf 12684861595) (lf 12684861595)) (lf 14698602707) (lf 68727329366109) (lf 1135043454868357240)) (node (node (lf 11342758052) (lf 8117414150532183326740) (lf 11342758052) (lf 11342758052)) (lf 68725718556701) (lf 3383707) (lf 138550009200764)) (node (node (lf 1531963) (lf 1071971071529975844) (lf 1531963) (lf 1531963)) (lf 131407143526599) (lf 1026906486276390940) (lf 1117024662405972040))))) (node (node (node (node (node (lf 286727) (lf 136355548954720) (lf 286727) (lf 286727)) (node (lf 138001394393243) (lf 7305793462074738245692) (lf 138001394393243) (lf 138001394393243)) (lf 1108012517094375590) (lf 1135014318951071772)) (node (node (lf 99516071190661) (lf 1112497970618089508) (lf 99516071190661) (lf 99516071190661)) (node (lf 963880284776317062) (lf 1071978771869581404) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056419) (lf 131953878720570)) (node (node (lf 12684861589) (lf 846761401870942234) (lf 12684861589) (lf 12684861589)) (lf 51132995625029) (lf 141304224768237) (lf 774704908015468568)) (node (node (lf 12617883812) (lf 8191237155624174780436) (lf 12617883812) (lf 12617883812)) (lf 139103053766869) (lf 3359007) (lf 1035937876733116488))) (node (node (node (lf 1335443) (lf 98416223961108) (lf 1335443) (lf 1335443)) (node (lf 103916399665325) (lf 9445669817824467091516) (lf 103916399665325) (lf 103916399665325)) (lf 1941613) (lf 117659019599958)) (node (node (lf 10671562903) (lf 1112511166368432188) (lf 10671562903) (lf 10671562903)) (lf 14027399365) (lf 16980582645) (lf 1144024269602144328)) (node (node (lf 14966841503) (lf 891816089842401340) (lf 14966841503) (lf 14966841503)) (lf 9003002017000365523092) (lf 9445872513900345000124) (lf 131952670900252)) (node (node (lf 93091568025198314593337364) (lf 1071978767037743124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 139652943790294) (lf 3359063) (lf 138554572603516))) (node (node (node (lf 196614) (lf 120955809267763) (lf 196614) (lf 196614)) (node (lf 17114325179) (lf 9445669822222513602628) (lf 17114325179) (lf 17114325179)) (lf 139104127393965) (lf 109964250415176)) (node (node (lf 1515673) (lf 999907980940656710) (lf 1515673) (lf 1515673)) (lf 1053962173263921290) (lf 2089207) (lf 126456924258400)) (node (node (lf 99517413499043) (lf 999907978457628742) (lf 99517413499043) (lf 99517413499043)) (lf 14295834777) (lf 9445881521099734106334) (lf 1080966175619760156)) (node (node (lf 1396180759429398550) (lf 7674737332057157451802) (lf 1396180759429398550) (lf 1396180759429398550)) (lf 15772459235) (lf 3449251) (lf 1117002670294368328))) (node (node (node (lf 14161207443) (lf 1112503467102568468) (lf 14161207443) (lf 14161207443)) (node (lf 46184320770114) (lf 8707863110767084290118) (lf 46184320770114) (lf 46184320770114)) (lf 141303419363537) (lf 900818890849321012)) (node (node (lf 1946378261) (lf 999920075568562268) (lf 1946378261) (lf 1946378261)) (lf 6443114574) (lf 17114816747) (lf 1144039659006836836)) (node (node (lf 8412526037914533249156) (lf 1153051256509431916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832853147) (lf 141304359002361) (lf 94569275572254)) (node (node (lf 8120639541) (lf 8191201135623248773156) (lf 8120639541) (lf 8120639541)) (lf 134706081079461) (lf 954846693215076376) (lf 1080973874214535226)))) (node (node (node (node (lf 1106053) (lf 1144050653250650208) (lf 1106053) (lf 1106053)) (node (lf 1126003273486450842) (lf 8707746011679214305340) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8121016393) (lf 900827138461597726)) (node (node (lf 117110136283269) (lf 990882084149420068) (lf 117110136283269) (lf 117110136283269)) (lf 44535120453701) (lf 1859763) (lf 954873085252239432)) (node (node (lf 990895282651873428) (lf 990876589947060250) (lf 990895282651873428) (lf 990895282651873428)) (lf 14295916693) (lf 139105067049149) (lf 774706007795548188)) (node (node (lf 1466419) (lf 8707754996888236507156) (lf 1466419) (lf 1466419)) (lf 1135028616763703500) (lf 3506485) (lf 1144024267790205000))) (node (node (node (lf 11074183301) (lf 90169483354148) (lf 11074183301) (lf 11074183301)) (node (lf 139100906021021) (lf 1071978769722097724) (lf 139100906021021) (lf 139100906021021)) (lf 132507057873125) (lf 125357413171300)) (node (node (lf 14429642899) (lf 1112503470323793988) (lf 14429642899) (lf 14429642899)) (lf 876623) (lf 16980549861) (lf 131955624009812)) (node (node (lf 1302681) (lf 1062952875682791484) (lf 1302681) (lf 1302681)) (lf 14967038163) (lf 2089087) (lf 810742501396086812)) (node (node (lf 101716973625493) (lf 7674584209669826576410) (lf 101716973625493) (lf 101716973625493)) (lf 1144036915530088606) (lf 3375457) (lf 900818893063913524))) (node (node (node (lf 1171595) (lf 15973072947) (lf 1171595) (lf 1171595)) (node (lf 1056829) (lf 8707863109667572662340) (lf 1056829) (lf 1056829)) (lf 9298240007368015970476) (lf 125355869429860)) (node (node (lf 405340461017030674) (lf 130855172235334) (lf 405340461017030674) (lf 405340461017030674)) (lf 14832738501) (lf 13872528070710259515448) (lf 136352529055840)) (node (node (lf 95119098552453) (lf 990906276761010256) (lf 95119098552453) (lf 95119098552453)) (lf 117661972889752) (lf 9408965512754617893054) (lf 9371846795140289593372)) (node (node (lf 1515671) (lf 1071965573300666394) (lf 1515671) (lf 1515671)) (lf 1876069) (lf 3391869) (lf 117659287683158))) (node (node (node (lf 29139004497941) (lf 846761396367941658) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377247941) (lf 9445795924111591833670) (lf 125908377247941) (lf 125908377247941)) (lf 140753663541456) (lf 1026919680415924276)) (node (node (lf 6241361947) (lf 1062971565836959838) (lf 6241361947) (lf 6241361947)) (lf 16174948553) (lf 16846119099) (lf 1135033559263707238)) (node (node (lf 11342766215) (lf 7674539170375017906196) (lf 11342766215) (lf 11342766215)) (lf 14698569883) (lf 1157564759124410608) (lf 98967590600756)) (node (node (lf 12416622761) (lf 7674737337554715590692) (lf 12416622761) (lf 12416622761)) (lf 1099008066820260004) (lf 1116976279800709144) (lf 131954817892424)))) (node (node (node (node (lf 1597573) (lf 1117024664419237990) (lf 1597573) (lf 1597573)) (node (lf 4094124061) (lf 8191246184813662093372) (lf 4094124061) (lf 4094124061)) (lf 1925227) (lf 13087637672)) (node (node (lf 7822230218758660702340) (lf 936852081955274803) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 598087) (lf 8121131109) (lf 1026930679290298440)) (node (node (lf 10671579287) (lf 882795696448110628) (lf 10671579287) (lf 10671579287)) (lf 16443482325) (lf 141304224653501) (lf 94569275555868)) (node (node (lf 417811) (lf 8191291198819703324692) (lf 417811) (lf 417811)) (lf 9298154428528259072156) (lf 3424567) (lf 138549740404832))) (node (node (node (lf 1105927) (lf 107764153172036) (lf 1105927) (lf 1105927)) (node (lf 139100905906333) (lf 8191246189211708604484) (lf 139100905906333) (lf 139100905906333)) (lf 132507057823949) (lf 16107724968)) (node (node (lf 7895918115861830975622) (lf 999906877402497092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1794253) (lf 16443547829) (lf 117660831187030)) (node (node (lf 11208532131) (lf 936856484162699332) (lf 11208532131) (lf 11208532131)) (lf 9076798001593970114710) (lf 141304358985967) (lf 131952939335708)) (node (node (lf 134702322458773) (lf 7674692296060883664922) (lf 134702322458773) (lf 134702322458773)) (lf 70925010313297) (lf 3514795) (lf 1144013272942362676))) (node (node (node (lf 1712271) (lf 140747018862643) (lf 1712271) (lf 1712271)) (node (lf 581699) (lf 8191291226307494019142) (lf 581699) (lf 581699)) (lf 140203907735783) (lf 136350985707640)) (node (node (lf 102815008792731) (lf 999913478498795600) (lf 102815008792731) (lf 102815008792731)) (lf 5436465223) (lf 1153058410315284664) (lf 139651063988320)) (node (node (lf 125905424130181) (lf 999920073085534300) (lf 125905424130181) (lf 125905424130181)) (lf 136353670561944) (lf 8658083965) (lf 131951865102364)) (node (node (lf 1564839) (lf 8707800036183045177370) (lf 1564839) (lf 1564839)) (lf 7315693637) (lf 3383707) (lf 138550008840288))) (node (node (node (lf 378317763472695314) (lf 891811142845382682) (lf 378317763472695314) (lf 378317763472695314)) (node (lf 7822338331541218279556) (lf 1071977671552630864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007667) (lf 1116991672963498036)) (node (node (lf 6241624093) (lf 882786900355088404) (lf 6241624093) (lf 6241624093)) (lf 14430150867) (lf 70926889492573) (lf 136355549569144)) (node (node (lf 1035920284480454790) (lf 7674584206371291693076) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 68725987057749) (lf 141304157634800) (lf 125355869667428)) (node (node (lf 16711622825) (lf 8117504231320823922724) (lf 16711622825) (lf 16711622825)) (lf 1099008066820014244) (lf 900805696709787676) (lf 1080989268317077576)))) (node (node (node (node (lf 1597575) (lf 16577052723) (lf 1597575) (lf 1597575)) (node (lf 4094074909) (lf 8117504244514963456060) (lf 4094074909) (lf 4094074909)) (lf 16846266603) (lf 109962438205512)) (node (node (lf 1677910023) (lf 990895278289027123) (lf 1677910023) (lf 1677910023)) (lf 663625) (lf 8389566517) (lf 1117002671837872200)) (node (node (lf 10671546511) (lf 1062939681543258148) (lf 10671546511) (lf 10671546511)) (lf 16443416725) (lf 139104664395965) (lf 954855490448949276)) (node (node (lf 1466515) (lf 8191345242015231868948) (lf 1466515) (lf 1466515)) (lf 53332690001951) (lf 3408193) (lf 1117018063188721764))) (node (node (node (lf 11208351879) (lf 108863664799814) (lf 11208351879) (lf 11208351879)) (node (lf 1135011022429847708) (lf 8117504248913009967172) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 132507057627309) (lf 138551552704636)) (node (node (lf 10268893333) (lf 1112503470458011718) (lf 10268893333) (lf 10268893333)) (lf 1925315) (lf 1040503) (lf 1135024766928781398)) (node (node (lf 6711189538) (lf 130855038206020) (lf 6711189538) (lf 6711189538)) (lf 16711868617) (lf 141304358756543) (lf 6862999529118679597084)) (node (node (lf 9002839869819446395028) (lf 1071960075742445594) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585337444088905808) (lf 3391859) (lf 109962706288712))) (node (node (node (lf 1812127763) (lf 882803943187972116) (lf 1812127763) (lf 1812127763)) (node (lf 1859779) (lf 8191345269503022563398) (lf 1859779) (lf 1859779)) (lf 139654084813030) (lf 138551552737404)) (node (node (lf 8043618172539944263818) (lf 135805659643984) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 53331750412361) (lf 17114833147) (lf 1117018061242564708)) (node (node (lf 125906229436549) (lf 1062971567380463710) (lf 125906229436549) (lf 125906229436549)) (lf 6376087579) (lf 70926889590881) (lf 1117024659453181980)) (node (node (lf 9076653869361316282518) (lf 9445723842328297963546) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 130307497681093) (lf 107213659242520) (lf 1144050656337707128))) (node (node (node (lf 117108525670547) (lf 1112503467505221658) (lf 117108525670547) (lf 117108525670547)) (node (lf 56630687899719) (lf 9445732879214366670928) (lf 56630687899719) (lf 56630687899719)) (lf 2007251) (lf 900827140340645946)) (node (node (lf 14832345243) (lf 999880490666934292) (lf 14832345243) (lf 14832345243)) (lf 14430134419) (lf 68726792364093) (lf 1135043458626453624)) (node (node (lf 12349415590) (lf 8191201126827155750932) (lf 12349415590) (lf 12349415590)) (lf 558499136593936468) (lf 3375385) (lf 900818892795478068)) (node (node (lf 4094124059) (lf 9445669804630327558180) (lf 4094124059) (lf 4094124059)) (lf 131407143526567) (lf 1026927927893983260) (lf 1135039060915486792))))) (node (node (node (node (node (lf 286739) (lf 138554572243040) (lf 286739) (lf 286739)) (node (lf 855787295844221082) (lf 7674728343549600366652) (lf 855787295844221082) (lf 855787295844221082)) (lf 1108016365720617126) (lf 1144021518205829148)) (node (node (lf 117110136316053) (lf 936838887815667748) (lf 117110136316053) (lf 117110136316053)) (node (lf 1035937878814244998) (lf 9445732885811436437596) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056403) (lf 131954483085370)) (node (node (lf 14832345237) (lf 882790198889971738) (lf 14832345237) (lf 14832345237)) (lf 51132995510293) (lf 141304224768189) (lf 94569275523096)) (node (node (lf 15839109284) (lf 8707745989688981749780) (lf 15839109284) (lf 15839109284)) (lf 121510733455517) (lf 3408159) (lf 131954818482248))) (node (node (node (lf 1597587) (lf 84671925215258) (lf 1597587) (lf 1597587)) (node (lf 139100906021045) (lf 8191345264005464424508) (lf 139100906021045) (lf 139100906021045)) (lf 7315734628) (lf 11275427936)) (node (node (lf 10268893319) (lf 891820490371940420) (lf 10268893319) (lf 10268893319)) (lf 114362699792580) (lf 16712114405) (lf 116557561462868)) (node (node (lf 122606218076303) (lf 936852086116188220) (lf 122606218076303) (lf 122606218076303)) (lf 1761367) (lf 9445872513899808129212) (lf 1116985077034582044)) (node (node (lf 93091568007182266614972436) (lf 9445732846229017837588) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 122610177982622) (lf 3408215) (lf 139654084231294))) (node (node (node (lf 4832034822) (lf 120958292705372) (lf 4832034822) (lf 4832034822)) (node (lf 17114325151) (lf 8191345268403510935620) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167116) (lf 117659288035414)) (node (node (lf 1269787) (lf 1112511167039520838) (lf 1269787) (lf 1269787)) (lf 14027432133) (lf 2023655) (lf 16107266144)) (node (node (lf 125905692565667) (lf 1062958373240930374) (lf 125905692565667) (lf 125905692565667)) (lf 16711852185) (lf 9445881521099734106302) (lf 9297996768450533867548)) (node (node (lf 1515699) (lf 8117459189826991996954) (lf 1515699) (lf 1515699)) (lf 15772475619) (lf 3506553) (lf 1135017068803883080))) (node (node (node (lf 14161240211) (lf 990873288056397844) (lf 14161240211) (lf 14161240211)) (node (lf 54980413792322) (lf 1071978770393186374) (lf 54980413792322) (lf 54980413792322)) (lf 141303419347153) (lf 900827139937992756)) (node (node (lf 33537051025429) (lf 999920071542030428) (lf 33537051025429) (lf 33537051025429)) (lf 6443114568) (lf 17114816731) (lf 1144039662764933220)) (node (node (lf 8412526040113556504708) (lf 140753461428352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14967070931) (lf 141304359002353) (lf 963864888861179934)) (node (node (lf 466969) (lf 7305793448880598712356) (lf 466969) (lf 466969)) (lf 130307497435301) (lf 107212585041944) (lf 9371846811632964010042)))) (node (node (node (node (lf 1138821) (lf 1144052852273938528) (lf 1138821) (lf 1138821)) (node (lf 1126004372998078618) (lf 1071964476070723644) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8121000009) (lf 107212987695134)) (node (node (lf 6641530511650192507012) (lf 999897534573559844) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4899528773) (lf 9224480056518695862450) (lf 963880284506996808)) (node (node (lf 1302559) (lf 1062934183985119258) (lf 1302559) (lf 1302559)) (lf 121510330785989) (lf 141304224719085) (lf 7895918118056491204636)) (node (node (lf 434227) (lf 1071965572898013204) (lf 434227) (lf 434227)) (lf 995415378645057692) (lf 3522869) (lf 116559507619924))) (node (node (node (lf 13221666949) (lf 98417297702948) (lf 13221666949) (lf 13221666949)) (node (lf 103915996946589) (lf 9445732868219250393148) (lf 103915996946589) (lf 103915996946589)) (lf 139104396091627) (lf 126455112622182)) (node (node (lf 10671546503) (lf 990899682174271556) (lf 10671546503) (lf 10671546503)) (lf 876635) (lf 16980549845) (lf 1117009265149542484)) (node (node (lf 1286297) (lf 130854501335100) (lf 1286297) (lf 1286297)) (lf 14430134471) (lf 1720445434923532406) (lf 837764099160358940)) (node (node (lf 134702591025317) (lf 8191093043734633545754) (lf 134702591025317) (lf 134702591025317)) (lf 53332690051153) (lf 3408225) (lf 131953476337716))) (node (node (node (lf 1269899) (lf 15973376142) (lf 1269899) (lf 1269899)) (node (lf 1056825) (lf 1071978770258968644) (lf 1056825) (lf 1056825)) (lf 9298226494919463764140) (lf 125357413204068)) (node (node (lf 405355854314045467) (lf 135805659562054) (lf 405355854314045467) (lf 405355854314045467)) (lf 15906480325) (lf 17249018101) (lf 138547794247776)) (node (node (lf 125905692598437) (lf 999913476015767632) (lf 125905692598437) (lf 125905692598437)) (lf 136353804877976) (lf 2105473) (lf 1080980469271134236)) (node (node (lf 2023609) (lf 9445624763136495632410) (lf 2023609) (lf 2023609)) (lf 6778806341) (lf 3416479) (lf 1144031964640034902))) (node (node (node (lf 46731190542357) (lf 846775146571595802) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111747289221) (lf 1153052359779156038) (lf 117111747289221) (lf 117111747289221)) (lf 140753663525072) (lf 1026927929504596020)) (node (node (lf 51131384569883) (lf 130856783339614) (lf 51131384569883) (lf 51131384569883)) (lf 131955422757064) (lf 9372081034554964132026) (lf 1135033563021803622)) (node (node (lf 15503532199) (lf 8117261028144852451348) (lf 15503532199) (lf 15503532199)) (lf 16846119067) (lf 141304291885304) (lf 102266125484090)) (node (node (lf 12416622745) (lf 8117459195324550135844) (lf 12416622745) (lf 12416622745)) (lf 1062975421309026468) (lf 1135014318682636312) (lf 1117002666804510792)))) (node (node (node (node (lf 1138823) (lf 1135043461646352504) (lf 1138823) (lf 1138823)) (node (lf 8389107771) (lf 8707755018878469062716) (lf 8389107771) (lf 8389107771)) (lf 893035) (lf 98967321927732)) (node (node (lf 7822230220957683957892) (lf 936852088599216188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5436416069) (lf 8121131093) (lf 1035937878545055816)) (node (node (lf 10671579279) (lf 891802895702868004) (lf 10671579279) (lf 10671579279)) (lf 14832803989) (lf 141304224522429) (lf 810740302372831260)) (node (node (lf 1482931) (lf 8707800032884510294036) (lf 1482931) (lf 1482931)) (lf 1135028616360984732) (lf 3506487) (lf 139649252048992))) (node (node (node (lf 188423) (lf 107761669955652) (lf 188423) (lf 188423)) (node (lf 851282596235411612) (lf 8707755023276515573828) (lf 851282596235411612) (lf 851282596235411612)) (lf 132507057823917) (lf 136350717272184)) (node (node (lf 1253401) (lf 1112511166905303108) (lf 1253401) (lf 1253401)) (lf 1925325) (lf 16443416757) (lf 1026938372113596502)) (node (node (lf 15235063971) (lf 990899679691243588) (lf 15235063971) (lf 15235063971)) (lf 14430150857) (lf 141304358985951) (lf 1116987276057837596)) (node (node (lf 6936804533563976614036) (lf 8117414153830718210074) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1585320401457348688) (lf 3539297) (lf 900822191598796858))) (node (node (node (lf 1704078) (lf 140747018862711) (lf 1704078) (lf 1704078)) (node (lf 1614019) (lf 8707800060372300988486) (lf 1614019) (lf 1614019)) (lf 1144046262788374758) (lf 136350985551939)) (node (node (lf 120409073901723) (lf 1062963873282097232) (lf 120409073901723) (lf 120409073901723)) (lf 6376005711) (lf 8523849851) (lf 1035953271707844708)) (node (node (lf 99517413499013) (lf 1062970467868835932) (lf 99517413499013) (lf 99517413499013)) (lf 1794139) (lf 70927023808609) (lf 1116978477548699676)) (node (node (lf 1564823) (lf 1071971070858887194) (lf 1564823) (lf 1564823)) (lf 7315693605) (lf 3408255) (lf 139649520484448))) (node (node (node (lf 378330957880664082) (lf 1112497969947000858) (lf 378330957880664082) (lf 378330957880664082)) (node (lf 8412634141899923931268) (lf 9445723872015111913552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 111830139851395718072385586) (lf 1116999922052169780)) (node (node (lf 10478164998020038606868) (lf 891794099609845780) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14698586323) (lf 70926889492541) (lf 138554572824700)) (node (node (lf 101166412513444) (lf 7231970434992514236436) (lf 101166412513444) (lf 101166412513444)) (lf 53332555767837) (lf 3514795) (lf 16107536552)) (node (node (lf 16711622809) (lf 8191291207615796346916) (lf 16711622809) (lf 16711622809)) (lf 1892455) (lf 900827138327379996) (lf 9371972920119112007752)))) (node (node (node (node (lf 1204363) (lf 98417297514532) (lf 1204363) (lf 1204363)) (node (lf 8389107765) (lf 8191291220809935880252) (lf 8389107765) (lf 8389107765)) (lf 16040943843) (lf 109964250382408)) (node (node (lf 5838675991) (lf 999902477677985843) (lf 5838675991) (lf 5838675991)) (lf 114912455614661) (lf 7852564565) (lf 1135017066589290568)) (node (node (lf 14966579351) (lf 130852890722340) (lf 14966579351) (lf 14966579351)) (lf 134705007206597) (lf 139104127525053) (lf 92369446502428)) (node (node (lf 1482805) (lf 1071977667526098964) (lf 1482805) (lf 1482805)) (lf 69825498701855) (lf 3440961) (lf 131956831748198))) (node (node (node (lf 13355835527) (lf 108861181583430) (lf 13355835527) (lf 13355835527)) (node (lf 9298010295745849426076) (lf 8191291225207982391364) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139104127590605) (lf 139649252155518)) (node (node (lf 1253527) (lf 990900775847247923) (lf 1253527) (lf 1253527)) (lf 1925339) (lf 974951) (lf 125353654517856)) (node (node (lf 54979071352866) (lf 1153029266276876356) (lf 54979071352866) (lf 54979071352866)) (lf 14430052505) (lf 140204578824415) (lf 1080962877084827676)) (node (node (lf 9002857884217955877012) (lf 7305793443383040573466) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1859683) (lf 3375481) (lf 1026930677746794568))) (node (node (node (lf 10134659219) (lf 891811142442729492) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 8707854103567829532742) (lf 1613893) (lf 1613893)) (lf 139654017663206) (lf 139649520590974)) (node (node (lf 8043618171440365453450) (lf 1153035865829670992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 52781994590280) (lf 16980599019) (lf 1117018065000661092)) (node (node (lf 6641602578041397330052) (lf 130856783036510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14967087323) (lf 8658067577) (lf 1135039057962696732)) (node (node (lf 1515577) (lf 8707863086577828479002) (lf 1515577) (lf 1515577)) (lf 130307497681061) (lf 94568201674776) (lf 1144052855360962684))) (node (node (node (lf 117110136283283) (lf 990876586591281178) (lf 117110136283283) (lf 117110136283283)) (node (lf 3173191301036161646598) (lf 9445795929609149972560) (lf 3173191301036161646598) (lf 3173191301036161646598)) (lf 2007219) (lf 954865384912748602)) (node (node (lf 103914386186389) (lf 1062930885450235924) (lf 103914386186389) (lf 103914386186389)) (lf 14698569875) (lf 114852675792889672658419804) (lf 1144050654123114616)) (node (node (lf 12349415588) (lf 8707709960891962720276) (lf 12349415588) (lf 12349415588)) (lf 432396697558745116) (lf 3424537) (lf 131953476304948)) (node (node (lf 8254873627) (lf 8191345250811324891172) (lf 8254873627) (lf 8254873627)) (lf 131407143297191) (lf 131954482839580) (lf 1144046260170244168))))) (node (node (node (node (node (lf 548883) (lf 139654083887200) (lf 548883) (lf 548883)) (node (lf 1126004373065261234) (lf 8117450201319434911804) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8121016421) (lf 92369581072414)) (node (node (lf 117108525670533) (lf 936847139790258212) (lf 117108525670533) (lf 117108525670533)) (node (lf 1035945575395639430) (lf 1071986468585308254) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056371) (lf 1116994971498381370)) (node (node (lf 14832607389) (lf 891797398144729114) (lf 14832607389) (lf 14832607389)) (lf 14832804051) (lf 139105067180253) (lf 1144008873553674264)) (node (node (lf 15839232173) (lf 7674737328758622568468) (lf 15839232173) (lf 15839232173)) (lf 139103053766813) (lf 3375413) (lf 1117002670025932872))) (node (node (node (lf 1597603) (lf 98416626614298) (lf 1597603) (lf 1597603)) (node (lf 103916399599773) (lf 8707854098070271393852) (lf 103916399599773) (lf 103916399599773)) (lf 8322392170) (lf 13087604832)) (node (node (lf 14429659287) (lf 1112497972765573188) (lf 14429659287) (lf 14429659287)) (lf 647235) (lf 16712114389) (lf 116561319559252)) (node (node (lf 8191210140077751713934) (lf 990895281644732476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12618104422856248672278) (lf 9335178535360133824700) (lf 1134999475544096796)) (node (node (lf 103916265447589) (lf 6936714446720102334490) (lf 103916265447589) (lf 103916265447589)) (lf 139652943790238) (lf 3424599) (lf 1144052855092527228))) (node (node (node (lf 589830) (lf 135804451143772) (lf 589830) (lf 589830)) (node (lf 139650796044446) (lf 8707854102468317904964) (lf 139650796044446) (lf 139650796044446)) (lf 9298240007368016167084) (lf 11543863392)) (node (node (lf 32437673631771) (lf 130855171833907) (lf 32437673631771) (lf 32437673631771)) (lf 14832771277) (lf 2023639) (lf 16107724896)) (node (node (lf 125906229436579) (lf 130855172423750) (lf 125906229436579) (lf 125906229436579)) (lf 16711753881) (lf 9445881521099733975230) (lf 7822320292945868685340)) (node (node (lf 1564857) (lf 8191246166121964421146) (lf 1564857) (lf 1564857)) (lf 15504007331) (lf 3539321) (lf 1144024268058640456))) (node (node (node (lf 7748434236364146507923) (lf 999897533499818004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 54981219098690) (lf 9445732873716808532038) (lf 54981219098690) (lf 54981219098690)) (lf 140753663541484) (lf 954862086377865268)) (node (node (lf 51129237069845) (lf 1062971565098647603) (lf 51129237069845) (lf 51129237069845)) (lf 14027432137) (lf 17114816699) (lf 131956831969382)) (node (node (lf 8412526040113757855876) (lf 6936669407425293664276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16846151899) (lf 141304358969585) (lf 94568603975710)) (node (node (lf 991289) (lf 7674728330355460833316) (lf 991289) (lf 991289)) (lf 134705543946405) (lf 1026904287253135384) (lf 1080980472223924296)))) (node (node (node (node (lf 1204357) (lf 1080990369707769956) (lf 1204357) (lf 1204357)) (node (lf 1548349) (lf 9445615774628938547260) (lf 1548349) (lf 1548349)) (lf 8053899364) (lf 1026907585788018718)) (node (node (lf 7822122132367603810436) (lf 882808893070671932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4899528773) (lf 2007157) (lf 109960491696200)) (node (node (lf 52228882915351) (lf 130852219633690) (lf 52228882915351) (lf 52228882915351)) (lf 121510330785941) (lf 141304224719037) (lf 711654509474201628)) (node (node (lf 483379) (lf 9445624759837960749076) (lf 483379) (lf 483379)) (lf 1135028616763703452) (lf 3359031) (lf 1135023665605214292))) (node (node (node (lf 13221798021) (lf 103363622961203) (lf 13221798021) (lf 13221798021)) (node (lf 139100905971885) (lf 7674737355146901635140) (lf 139100905971885) (lf 139100905971885)) (lf 139104127639781) (lf 126456924799078)) (node (node (lf 14429708439) (lf 999906875724562483) (lf 14429708439) (lf 14429708439)) (lf 58280156708930) (lf 16980549813) (lf 1117009268907638868)) (node (node (lf 10604478616) (lf 1153024868230365244) (lf 10604478616) (lf 10604478616)) (lf 14967038151) (lf 14093889002893577470046) (lf 900814493943660572)) (node (node (lf 103915996881045) (lf 7231970438291049119770) (lf 103915996881045) (lf 103915996881045)) (lf 70925010329693) (lf 3440993) (lf 1116991675178090548))) (node (node (node (lf 10671480967) (lf 15973073015) (lf 10671480967) (lf 10671480967)) (node (lf 175930450870328) (lf 9445732872617296904260) (lf 175930450870328) (lf 175930450870328)) (lf 9298240007367613317292) (lf 126456924831846)) (node (node (lf 405355854179819538) (lf 990906273405468723) (lf 405355854179819538) (lf 405355854179819538)) (lf 15906611405) (lf 16712114361) (lf 138551552344160)) (node (node (lf 99517145063557) (lf 1062963870799069264) (lf 99517145063557) (lf 99517145063557)) (lf 1117010369560772760) (lf 70927023841401) (lf 963856088607408156)) (node (node (lf 1564851) (lf 8117504225823265783834) (lf 1564851) (lf 1564851)) (lf 6778806309) (lf 3539325) (lf 16107536480))) (node (node (node (lf 46732801155093) (lf 1112492472388780058) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377182341) (lf 8191345275000580702288) (lf 125908377182341) (lf 125908377182341)) (lf 958547) (lf 1035935128759353396)) (node (node (lf 4093878293) (lf 130856782848094) (lf 4093878293) (lf 4093878293)) (lf 5839167571) (lf 2072701) (lf 1144040762276560998)) (node (node (lf 15503515811) (lf 1071941383641841684) (lf 15503515811) (lf 15503515811)) (lf 9224371956933029675162) (lf 141304291885296) (lf 109962706878536)) (node (node (lf 16711622837) (lf 8191246171619522560036) (lf 16711622837) (lf 16711622837)) (lf 1099004218327990436) (lf 92369446854684) (lf 1135017065582428232)))) (node (node (node (node (lf 1204359) (lf 1144050660901109880) (lf 1204359) (lf 1204359)) (node (lf 33539064504349) (lf 1071965575582367804) (lf 33539064504349) (lf 33539064504349)) (lf 16040960235) (lf 107214464679988)) (node (node (lf 7822230220957885309060) (lf 936852084572684348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 5436416069) (lf 8121131061) (lf 131954818703432)) (node (node (lf 12819095707) (lf 936838891976654884) (lf 12819095707) (lf 12819095707)) (lf 16443416773) (lf 139104664527069) (lf 837761900137103388)) (node (node (lf 1532083) (lf 1071971070456234004) (lf 1532083) (lf 1532083)) (lf 1826911) (lf 3522871) (lf 1035953269895905380))) (node (node (node (lf 581639) (lf 135802840531012) (lf 581639) (lf 581639)) (node (lf 1135011022429913260) (lf 1071965576119238724) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 139104396091597) (lf 136352529449080)) (node (node (lf 1677910037) (lf 1062957276212330564) (lf 1677910037) (lf 1677910037)) (lf 1679499) (lf 9298276040562678857908) (lf 131955758227542)) (node (node (lf 1351717) (lf 999906878946000964) (lf 1351717) (lf 1351717)) (lf 16711868629) (lf 141304358887647) (lf 1135001674567352348)) (node (node (lf 9002857885867424759972) (lf 8191201130125690634266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1585337444088922204) (lf 3539301) (lf 131953878990906))) (node (node (node (lf 1204243) (lf 693635709898276884) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 1071971073811677254) (lf 1630403) (lf 1630403)) (lf 131957436268774) (lf 136352529481848)) (node (node (lf 6862900449933387776138) (lf 1112518864292118608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 6375989319) (lf 8389615675) (lf 131956697292900)) (node (node (lf 125906229502117) (lf 130856648818780) (lf 125906229502117) (lf 125906229502117)) (lf 6376104027) (lf 8658083961) (lf 1134992876326617116)) (node (node (lf 1368215) (lf 9445669799132769419290) (lf 1368215) (lf 1368215)) (lf 6778560549) (lf 3539327) (lf 138554572636284))) (node (node (node (lf 99516071190675) (lf 936833390257528858) (lf 99516071190675) (lf 99516071190675)) (node (lf 8412670170696942895236) (lf 8707863116264642429008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056437) (lf 1135006071473012788)) (node (node (lf 10537361557) (lf 936830095883632660) (lf 10537361557) (lf 10537361557)) (lf 14295916691) (lf 70926889361469) (lf 139654084452478)) (node (node (lf 101166412513444) (lf 7674692292762348781588) (lf 101166412513444) (lf 101166412513444)) (lf 68725987057693) (lf 3547567) (lf 136350985945208)) (node (node (lf 1116994424494424216) (lf 8707800041680603316260) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1612353544697692230) (lf 107212853477404) (lf 1080990367828721736)))) (node (node (node (node (lf 1335435) (lf 135803645329459) (lf 1335435) (lf 1335435)) (node (lf 8389107741) (lf 8707800054874742849596) (lf 8389107741) (lf 8389107741)) (lf 16846282987) (lf 116559507972180)) (node (node (lf 5838725143) (lf 999902483382517820) (lf 5838725143) (lf 5838725143)) (lf 13490512069) (lf 7852564533) (lf 1135017070347386952)) (node (node (lf 12819095695) (lf 1153011674090831908) (lf 12819095695) (lf 12819095695)) (lf 121510330671253) (lf 9445872513900345131228) (lf 1026913084487008284)) (node (node (lf 33538661720085) (lf 9445723839029763080212) (lf 33538661720085) (lf 33538661720085)) (lf 69825364418591) (lf 3522881) (lf 1117019162700349542))) (node (node (node (lf 13355901063) (lf 114358739402803) (lf 13355901063) (lf 13355901063)) (node (lf 1135011022027194524) (lf 8707800059272789360708) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 139104127590573) (lf 139651064332414)) (node (node (lf 12416393365) (lf 990900781685899334) (lf 12416393365) (lf 12416393365)) (lf 1794187) (lf 974935) (lf 125357412614240)) (node (node (lf 6711312421) (lf 936857583674327110) (lf 6711312421) (lf 6711312421)) (lf 16711868569) (lf 140204578824383) (lf 9150395794262824747036)) (node (node (lf 466967) (lf 7674728324857902694426) (lf 466967) (lf 466967)) (lf 6913040483) (lf 3408249) (lf 1035937877001551944))) (node (node (node (lf 10403094675) (lf 936830091722645524) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 1071977670881542214) (lf 55531042054213) (lf 55531042054213)) (lf 141303419363565) (lf 139651064365182)) (node (node (lf 8043618172539877081226) (lf 1153057308252569680) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 52781994590280) (lf 16980599003) (lf 1135032459752079460)) (node (node (lf 8412526040113757855906) (lf 1153043559928037470) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832853203) (lf 8658067553) (lf 1144046257217454108)) (node (node (lf 466997) (lf 9445732849527552720922) (lf 466997) (lf 466997)) (lf 125909316706469) (lf 900803497686532120) (lf 1080973873811882036))) (node (node (node (lf 99516339658901) (lf 130852218888218) (lf 99516339658901) (lf 99516339658901)) (node (lf 127008023060679) (lf 1153052360450244688) (lf 127008023060679) (lf 127008023060679)) (lf 2023635) (lf 102263910301754)) (node (node (lf 121506572230805) (lf 130851816980500) (lf 121506572230805) (lf 121506572230805)) (lf 8043744303020015894674) (lf 114852675792889672658419772) (lf 1144050657881211000)) (node (node (lf 7114014754) (lf 7674728321559367811092) (lf 7114014754) (lf 7114014754)) (lf 558499136593936412) (lf 3490073) (lf 109962437853256)) (node (node (lf 105016045559963) (lf 1071978768111484964) (lf 105016045559963) (lf 105016045559963)) (lf 1108016365720846534) (lf 1116978478823964700) (lf 9372062992111659581512))))))
set_option maxRecDepth 524288 in
private def p20132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5415982b7126e293452283410cfe038407880eb1306270402f811501b119fe22f82a9070213bc2b9467d866a19de16682b3074a0e8c29b8121127519ce197866782420e92331c02d05960c7c13946618236047c0ed4659805e09da329c2bd074915d626182430ae9151e26185468c7307cc0bd4635832a01fc0f681b88c4b0134102c19704091866060812e8c2304c409d46078d9a2b2436445ef8396071c0934205848208120dbc54d036d178e2b383508bbf129c57f45d98ba617422e0c05901950b0618a838c818f0b040ee86390b1a031a2cfc2d900a9031e0258619031e08542e086070bbe031c2f7812d0bb20794127859d0b86164c42a859f0385177e026804b1221170615f82b7009604a41c885ef0c4a0ddc4ac459f8132031c2ec812d0bdd134e2cf85a10b9d0b0631a8ac70b82130c0f984d3094e12943088021056e003413c8477091e18b42c682bf003e005400e82d9071605e40bd813702ca074c0b685470a8a0a141cb8ad708c2024c0c3820f0bbe1a9433e85e30cce0ee40c781e50581177e32c86610d1e1a742ef86530cc5198612f82931471196635e86df0bce19ac329c37300de267a308c5c1158e0bac26181f309a612940bd816d0c221a3c36084090d7918462af869d0dbe102437545ff80de068a2e0c5c10df22b7c025896508a60154010801500960bac34c8285052625222e0c1e7097216343668ac705d617fc344869d0c22093c2ce85c30b82132c206849702f21b7c0a886768c23083c10886770b5a19622ffc1e70972124426585c10b861674127820f042a087433086410b5b05240c145a581d625a22c7c16d080506de0ee81b70de21b122bcc4c115b50b060d085890b5906de2bc81dd0de206dc0be82c103a60914571858f09860afc22985a515ea17ae19783a485830774378817d09b6130c2bc81b705820afc15b804b0042007c2a284530b1e12bc11885eb0cfe2bc22c7c6f102fa163426d85ff046a10e40c2814d0b1d17fe08386110b1d17ae26d84c3032a12bc2f5848d08620f222f5c4db098606542578231091a147c1e4838d062205441f6458f8ac21af420386c08b0f0c1c246457983ba1bc40db8acb03ba1bc40be84db036e083c339818d03be25e42ff863d048a1ae457984bf046a10e40c28137029a1b6c24f81a10b0e15e42c781c3013a04ac2f54611895610c428f45ff8c2219cc0be84c30d92077415f82b7009a17fc343812f03e205ec0e881d3041a151c32983a506720e3457786ac8d0f00740068af88cff0afc15b8307071906de368862d03ba1b440ca81eb095e06e415f82b7036e136c57e85228ca71a1c2b0867e836f1b440ee819503d612bc0db81490cba194c2aa864695fb0c5457bc10507191b460ee86d10de313040f98ada8da31b44362c6c50ac21bc2368c1dd0da22b860e981c702f51b460ee817d09b62bdc15f82b7003e0034368838d0a461494255843902ca05e2368c17d09b6130c2a2854715ee04b41a9834d065e2b84574417d8da205f257bc4ad03ba2bdc58084db0a422bf437884390ca52bf62618afc960307740be8aff89822bf60f984d295f713042694af98182023257bc4ad0da2136c29085610d8a10e432341dd8c4a15840ee46d18aae1b422c6c24315e515de2bb858c834706340d14af58986136c2a145a9898a16a2579c04d032e139c1064af18a3e118402a4aef80e20dd4063896c8da315843684aed8b3a2bae2e185c0837b06540de4ae985d611b2573c4db0a412b9621c818695c708bc2b086468d9b15842ae86cc95c30adc010800d0862118413c82a492f308cc329463d848a18f24b3c96701d625e256fc55f0d912b76257852295ab15dc2cf4acb845e194a54ac3c107d115f62e1857c8c7b013402580af15a918d602582eb00a918c626084a50b520724269462d898212a40f784d28c4701bc05c461f8af602e230ac1c9038e151424184008b530f0420145a588a610122c4c5cd0b1115d6273854684f715e42c781c283bb18d426086310c4a2b2c2ac84a30c7a134c26d81c703ba07d40f785470a8a176430a839708a6063431684bd04f6188c19b83a10c3e181c037809901720ca60e18a950af509ee25e809d038616542ba85a915220ca430f827b0682186a177c2ef0b4a2a4256dc4a309a52b6626d848c95af0afc095833f074915fe2ba857e95ab0e840934a8d832e2a32569c1970986139c2464ad18466042a567c195036d06ee0ca81ba959b0cdc1d24acb8c72157c3124a8d89ce2a32564c55f0df12b1e0258054958b105421345a38ba6168a561c4db0a8905ce09981728a530d8c06c41b5832a06d2292c52908ee1492560c19709c2082a55fc48307d52af60cb8204957712b42934ab983862a542cc43f3898a05bc1e3840087db0fb423c83f2956f254c0798928956b038407880eb11ea241c08c805f01b12ace2ab87d4956307c40bd4aaf865e0a0a37ec257050905f637e85590d9105e60bc81c902f92ab61498a9c955709441e9826495530f4c2124aa785ea1232552c41705852a8e1b2848c9543118420b8448953f0da41614a9d806e011a2d2c4750b4a2a6e2e685ba953310542124a978386161c54ac5d30b1d2a4e1b984990a0116c62d985b095230bbc1934a8f898a05b40ed4a8d848608323fcc4090ff1029e19980a706a52a2e0a0814b0051) (ReplayFast.packedGroup 6 0xb2c155872f14aa2aa45174845945e1f9e1558aa88e5f1cbc4a28a6902421a241258a6a8e5f0acc16d84ef09ea1cbc4a389490ba214dc09483a3071e0cdc2b6472f8556048416d84f505960adc02880330fce1a2439747e7859628dc14b80468f8b295c3a3c2d514c91cbe5548a388df315041d346d194c614c452d42db85b61b42375c4630d391b4617f89448d9b138410346ad84b61232347c3af06fd170618f808e8b770aa42e042db85b616ea339c0e9138d16ee02982ab084e2952278c30107010b6e15582db084e2512022c0b500890ef6188838c85b70b6c16a812109e10b6e16a867305b6251c4a289431292248c3448941055614c216dc2db05fe285216dc2d50ce61a3c02582ff14ba16ec16d83bc8d1f1a3c356868909e11ab617f8a6a8d1f0bfc534468986ba174233fc35d074d19de02f85288ce70aac213824b142916ee154853581e60dfa278c2ab084e298a17fc2ab084d0bc626384c307450b460e8848b080109b626184d10c29047606580b78002011a04dc09b023a0b2c13680b705b60acc15882f10d5a2114423832f053e0b441d283a30502010401f81230d9a114c0ed80c302520d2c3a4831901c623e2178c09b023a02dc01e82d18562143a04dc11d059609b405b809b0cee0b5416d82d905620adc4a988e3007a13c208ec26d016e026c33b82d505560aa416c82b705e204743448937007a01445258115138204341598129084e13bc1c7831509f2260a08ec2b3023a0b4401e8939065e0e940868119120a0acc21384ef09ea248436884f911e5047616882b305620cbc1d283a3050e0474090812309861ab449c88330a7a0fe41fe81db018614d41f4848d060e0bfc1a6800f004618b40f981630cfa244a29ac313099e0d3227cc0e30b810bc605b809b05aa24f41788a4e84db02dc04d867705aa0b6c16c8371076609b4347868884db13e4136450f853e2aba27cc03d05620adc17888f109e30a7c141832d066211b43e0878502f2053402886591516045418c806685e30acc339426d85660ac44b2895f065e0a7c1d283a305020464229891101d604a43a440b781360b4c16a82db016e0bc41d98a670242080413642f1816e0b4c16a82db056e0bc45198121077b080402842f1813619dc16982ab05962974530855f084d0a9e27a8426816f026c169893112920b2c1d98940813719dc16982ab0136143c37582cb016e0a9c17889450a622502178c2cb016e0a9c16982b305e21ae452f42f185a60aac1598121074e14dc2988a68854f0b4c1598a170d72248a05bc2d305aa0b6c15582a9054e0b6437c82b3056e02dc1bb82f10a6e0e9c0908ab485e3109c53440b785661cbc4638a69128e233446488cb02420e9c1d28535064a0cac21384ef06e613c427c867f0e8e0ce418c8317025e263424680f9077a272c02c80cb05e201cc23a80b70b7604442e685848cff0cec33f47478fce1d1c2b3812d06a51cbe1598537074e048402a46f985960b4c1598a5f0d722502375c50f01360b4c15989310d7228da368c31502120e3a366c1210232242a364c5370d830cbc1d146b98242174629b83a68a1f026c33b85d10d711416282850f09191ae6159832f074a0e8c29b81210d5b24ec16589568ba30b6415982b106e20b44197829f07460a0414184c30a6e14ec0b8803d007e21340ed80c301cb13441a8409b8cee0b4c16a82db05560aa416c809b04020392142c0c10632023a100c033008d039616580e514c6250c52d82850a620804509453189f6109a142c0e101e203ac4c489c701820c6402f802d011d080621283d504da27bc0868115005e271c10080ca84db0adc028420180ae01644c480c10632040c04740e585960ac414f8283050a131c196833104020c04136833706320c5c35683f90a621234299856d09de14140728ab70702254a072c533056e014408a812901c914c615882b7090f066c0cc802881cb13bc2a682b1056e121c282806700521ae447283b7133628944ec85ab01ca174c3a585d10a611ae621389a101e21c64397814102f11ab654189a301e20e04277867f88d215ca100c2b1053e0a0c2638285059608044ae8a83150e19fc0b684690f0919fe47682b70cfe0d4c26886988cff03044d180f1025a1d1c1b9842684030ac414f828306620cb4263828505960adc1fc83fd0402066c0cc88e9005200bc446867d87aa1092100c2b70cfe1ab426884cd0cfa076c2468953040215bc28281870f8108064ad82b5056615a427682011252061c27d87c48d5b0d4c06180550d331984028467f8a6614e424681db099a030c1a9467d856a0adc26881db0a72014422c82b5056615a426884cd03b6123412084ec81370b5433e83710a9a0b6c45788b3076e16bc2e18593008e01240f2809b038519f633b82d905a119de16982d505b60adc16682cf0d3219f433b8937149a2914519803d08be014408a8129138203ac3a446778d320b3415a86770cfe1a9622f869d8a6e116234cc2cf059a0b4c16a82b30d121a3c49a867314611a3e16982b3076624f43398a388d13293c1d98a448cfb0b3416982d5056a0adc33e8689126e293451988b5116200f422f805108ae1164122811b025609fc1fe81db09a20d32344c2cd05a60ad415986770cfe117c29b83a708aa09fc09089308cff0b4c1978a368cfb19f418082cf059a)) (q (ReplayFast.packedGroup 6 0x1c1678b15112a226414c8a05077a0c441ca836106be09c428b8afc943b008c0b049b387ca25e204bc19d0123025c0078090924b2bbc1448b35140a098e59482511442286c13189770182249401e8b1500561734180808f00be01444d9810d143a2ce6075811c94432884594cb0313c1288644c8895162a001c5948a21166f0c042e64a21800e0b3c58a889511320e341ca82bd06c20d7c28b848d026a0f241fc8a2096530b3c1f183dd16512cd614f8aee966704540284b3182622c32597c36b09192cb616784451317145c28387c51316123233bc1150ced2cae01581610046023a594c7c507220e342838586964f043427c4263860a098a142c02d05092c9601783e5146d2c8e288844496430f5c1324b1f860a173258ec1eb096a06e258dc02f07ca09e258cc5730ae2136c2a44b178486139c2a44b15955a28444928b13807a2c460948050961f0f042004b0d879604ea585c31904f12c2620d8419160f0c2418b848c960b0d640674b0387ae2c0614c826495fb0f6c2464af3895a148a50fc05901ce032a104c4eb041102b605480ad005128761ac83571366046450e4897822e03742d98390912712c419144f589ea09d23a3c33905051c0e1978280851f0a3c2e6467781ee1a62003c6771436287c492800705520aac3a38115136603ac21384f3022a26cc08680cb00b6061c4498897025204ac38181e515b52bc62ce824e8e8f1d1c003c92515e2043408a89b30cee286c0758a1f082a001a578c92500a2249401e8aef955a2842571c13300512ad607b8ab495bf0f7c1f3848c95b72ae41274ad7860a099a561c4a507820faa530c02b14c1001e1ac80cb000e0aba554c35911691a6602f80d88cef1a641558a1f1586249408a89b30cee25dc21283cb15522b2e165802d063e09e2561c7470d312aa65548a04908b0d6c27c40bf817602fc0ed46999586249408a89b30cee25dc0908a1d06b61a6450f8415055e109c12884ef140a0b2c4224ac3924a1a645618529002e0142561c9b3143e0144019803d1422094c5618a1d06b62b2620a82ae95870d741d2832504fa0a3c1de8a04956f134c2804ab580be023a548c4e70486081a3fcc02301191d1e02289250d9b00f40284699820a25dc07d89b3124a2ab4508803d00a219de086812109f20d6c50e461580961a62053c4c7014d0a4616982908ba7130c30a43f7897a0fda2e6c25104c5099e128826684c30944130426584a20992193c4bf064d132e25f8a90897312e4265452f897614ba296c4bb0a59172e20387f8834306340d041a5831a069213ec25304f9170e07b86768b67065c36645a18b420b4c3a345938b86164a2c0c5b30b0116562e685ca8b07174c2c141c38b2a070a2c9c593038516462c881c28b1f13142c74a9b89862b0a32cc2550cb114a6026852881b7013406d40d7809a035a06ec04d01b9037e02680de8a970a64555428784ae0a1a140c2570501014602580508a87130c2a1420d832e0832105c19704151526261854a8a8b130c2a240d9809a0362139c25504e51206261854880cf066c03341b9832a06e2201c4c508050ffe26283fe880313142004405898a1012141c25705050f2612d83c884e30954138427984aa09e213bc25504ed09d612a82748667131c199431d84aa0c72168c48105a129ae2b486f083bb15340ee4a6986020e32530c1db017e06ac046431d805e0b2c18e83e704f11f161b087c48cc7095c14f8662877b0b2c1de4a5d86ba17aa33bc04b0ced28de1658255062209e2503c3cb153127361ea842893930d741d2428b85160b82148c29105c12686255852088eb09541658311005e09ca0b3c1c308ea2a6c2c8415f82ce00440af47c586be12322d0c7c505ae29e22cbc1c30b42165a4cdc255058a09ca4c7c14d02f1262e12c82c293070c041a9497984aa00bc13a48f9940e13cc50748f186ba0e32476c0e901e6276233bc1150ced23a627285468faf061c3eb48e38a721162104c19704820822466c289008d232e0cb8208808b2ab40224855820a04ba3f3c0cf000a05fa339c1fb13ad16ee00c816089eb0f2c212404589ea0114029892289eb011450882d514261cbc49142db859619ca022c2db008a21542dd4045808a0b6c42a894509ea1f9c4a382c71292232623188c68fcf1f9c498467384aa19cc1c548c785460bb2339c31d061a19ca45ac059019d169e2e185a690ab014c0224207832e081a423c35d072119ce16185d1883e1074246404585b601142e882d50b7619cc397c12100960144368c0330d130a6c023467385561b422e8ca5509f629422ddc94509f62502022c2db0e5e17443398a55127e13bc155868906c61f9c4e18a2f01d210941e58045021a16ec4c38105108b0c7c1ca40458572012c028800b006609e413a838505120114097468989de0aa41c8838b01c2041407d83010d1119ce27782d5108a0d8c33989c7108e262408283150729211e154805903f6033a422c4ef05520e441c580e1020a03ec1808989108a271a2e8c4ef06ba0e441c580e1020a03ec18085d08d13261c42289c28ba30d743448945128e241c47a84f51292174408685ba8d130aa434484f5131621144e4468982420aa44238689131e21144e64847855226344e5884580b2033c10c80748e5f0b2c3978847108a2952423c2ab05aa298c5548a328e5f) (ReplayFast.packedGroup 6 0x127e2ba823a83db135c28041bf893e068a042c4b5010a07b2063c64b037e1b7c063820f0c31031e063854d0b361a042d685990bb2172437184d90a5917260df86df018e159436b45ad837e1b7c063854d049e079c36d85690dad166e0df86df1582192a0dfc1bf018e166c2b386d68b3706fc2c68681042a2de436d41bf8c5206fc2d6864a837f031c277856d0d7a1b8c26a854d0b3606fc0f285e7068a0cfc35486b515262e642d185c88b37166c3c186e28b37031c277856d0d7a1b8c2cc859b0bb21aa4607833707321ad22d6c20f043a16b4335459b8dc61354063854d0b32166c2ec8595181e2a4c1ce820f042a183c3128680818f17e40db86df018e1b8c2a886bc818f17e40db80c70dad17e615f804d009617e4107891103f61a042c686250dc6183c35e83a7073a257a30ccae50dad17e660b804d0096244430c8c110bf2041c0818959143e2402608c04b009a2444006801d01c2304407580c1011e0c544ac4619821a1af460c80e10c32304260cc04b182e192c15b800d0bf208cc08381030dbe25644808b7906e62b5c36d86a9127a0d0413a4c17809624ba27fc3450119134e0f38491042a135c12784d309fd30562578ace9813041c6044c138ac2078e24b81e298230134025891101c62402607c55315e3135429745938b26157c5784ac1809a08a45604c0d8b12166c1274b7989222de2605c5050ad9302628a83908b83003400e85c0980f136429744b383d612cc0a881ba980b0f2c1324c0380b201d2600c1ef03712ffe0f784a9159d2ff607481fb04412fe615f82b707192e1e28e844a8a7714ec09183a6946b129457f46c997f228fc364829114691b265c38bf9147e2ff414d82e105aa292c1ae86c908d92ff65fc846897f7146c2464bf980a624e25fbc12100a12e1e523893900a62e1c51f8be314962fd609086cc80b7016c04c80ca97e700d413d457f8afe02e25f8c03d00512fbe19883fd03b52fb614d82e097870cbc5e140ed86b203b22ddc00b0b752fae00c83f30df903b60fd80ed019d2fa60d7815c97cf040c11f4be587c60f742464be3875a2f8616a82e297bf0b8404d82e497bb0b545264b6785662d9a5edc13314c12f6601e83f90df925e6162897897af033c0028b1497ab0a5c2e64bd3858a0a741384bd1858e0bb25e7c7c507152f3623c832297972a5c24c4bc9858a0a741394bc788ce0bb2287c2570a1d2f1601e8aaf84ae2aba5acc35d153f0b3c5ac462383c2188a265c09f0995078e0f184b8807f00fc54f41d783ae05ea092c12501bd2f0e1ae83a29783029c1a44bbf804600440494bbd84ae0b0a5ddc03d05052ee614f827095fb002c57e4bb7830e1caa5dac2cb04f12ece01580931763008c0b14baf852a0b825d6c00302712eae14c804897530b2c1384ba78212024224ac49509711ee63dc891307a6246a3dcc3d707aa24e23d8cadf0f5300bc13c472b8f521ec4108872a8f63084c3d4c72d04361ea2052c0a50f6208443dc40a5842a08743d440a1814a02840144ba589f221825cac29b17292e8e0838ba18a2a0e3a0cfc2d505c104fe0cf813e973f117c5bb4b9d815600a25cdc4c5098611725ccc39909952e5e2ec85aa972b0a641498a2e97132e243c24b93857a0acc22f844497230b4c1704b8f857a115626284c308a92e36015808c971701740464b898f4210343cc4b87955a28d25c2c33304fe0d4a5c1c46305d92e06081812e96ff03ac1ac80ca86fb03c41be4b7d866e0a0a1cac5cd06020e3e1c782b3072914a607d8528943f0d6450f4897912e03625bdc1a901192c5620a817e84fb00dc13e444f8c5a0572223c447056a113a26ec4dd09be0b0a3c3c02d053e2c522ffc00b0032059224cc49903ca08742ff47838aa6093a31ac2310c691e063c38783080e1e025bcc55d03ce12e4576caed049d2dde20b844a96eb136c2a34b7385920bb2347c3570d1d2dc61ae82c296df1f14283838a96db0aac21242dd875a0b725b5c2450a91194e32983a3048a15125b4c41708892d365a6869896cf0af42244b6581f60d8c1c64b63857a0e325b0c3070626278205ec0c3017a076a5afc0eb06b20df25aec0f702321a62186c30d09192d6e20a867c96b314441c54b5782420e9a5aac41708b12d3e2598b4e96a704ec0018046919713844654b5186ce0d945a34b4f82ae2b3a5a1c3191685139e1c8838d095a1374246424389ce090c2a24b4d848203725a5c04108020a025a4c36d06d62d1e1ed83e109192d161888b43853e09ca0f6c1ed03712d0618789e0967f0b0c06e84e9040d2cf61ae838a9677051c0144b358662076a594c0390076076a58ac2cd161b0c641394afd8032058a577c25715492a7e02081da86430b3c28b83210725286e20b837b809a2a7a0fec3af06f5059e0fe81669423023425a808e940b0fd414349e188361064246497782ba05841f181b8812f025c09c49258f8a145c1898394912b145c3e242638f8a123420d82c2800f0154492889514362ab45088007140a0a641314007800e2ab4508803d05062c54166889913c205e45778b3104ea09c4016833712ee03c438fc71f081a1c92577c007113227841668b150e32011c078800312ee2c34510c02d04e926ce12a82cd058522564928895155a28444d98a21140926ce4928895000e22640bc81830edd226616689b2912b))) (q (q (ReplayFast.packedGroup 6 0x37a3fcc0c10ff12a1e1c585878626161a534cb370715112e0d7844a918308844604a23858e2cf204bc003012d28760848ba08af7152c2bd43ab81f60eaa44dc0f9025d15ee2bd889b05322c0c4fb85cd0602012405a8a1d132a00ac55a89d3007a1b345fb8b11021a29dc048835b035e04740748006943b2fd453b803d0d9a2ccc086884513a5286618a838e90ab030442a485381820c544294a0f89e6109a467c35b161522f64e7884514dd226e2a5889a82030b5c080489b8af6222e5568a54910b096c09a802891030d8c06f457b852a15ea43fc4ab07e114be2978b97076d21f633086cc8af72aac2bd4877820e0e3a2bdc87705c20aa416a803d008e01240f2803517ee1b3447588e7021a045413d89dd0af613e405c4877852221ae17082d514c621660908859008d0d3e191834e90d30b54543486589920d4a169c2d3175d217e26384c30751215e27d842890a704140474843818220fe081882f835e0242294c1150a5120ae2608350904b30540484471862a11c2410cbbf02b9207e1fe8286903708bc048477d826a0f223a1c3f50df909861e582608dc7008c0b246df832a06640b146d7882a189235ec14903d608b40da45858a6e15c228dc195033211f424583e902c503f607e80dc88e7008c0ae4471835e2e9a225c05f01fa2e321d5c36301b50e56157838d0a361f12157c391071e0c4c3e2428b82b62cea131c00f143909461ac80eb06fd089626184c702420eaa110c4c5098e00f414341c1822a036a0c9c2d515050646262828682af0b3c131413d859e111415e838a82030d6c15740cf86b20d5c4e840a9832a065c11e40a38336065c06e40378152028c5c640098012033c4178101107e0b2401b818f031a2e1c571882b1096118409e822109de11140ab814d0ef904f616480e101e603a442188250b0a0a2a067c009006e0604571882a8013014c004813d059e064c0c78101000e089443b80e9019d040653482ab175d002609e81070a3a064c0c88251001200cc53482ad02020e540c9818f10ee014408680d08203040428e82cf051504f609e82510322064c0048033031e07045078c0d170e11c4435824b110221fc22f88e316222af43a141c184a206440c980090066063c53482ad00a2043408a80d110f904f601b8181181a21a201bc4730382112c42182c9006e20bc40d818b170e161422683cb027a099c415830107c60f745e745858a22092c429444b88e60b240e08037105e063c0c680f30496088442984ef08ca2e1c22544738382015201bc1c1006e210c167851d020e0e441c782bd060211341e58266806f07040c9819104a2283c36f88251042013407b805f0d7a002440d818b006e1b5c41c86e31055070602981c088e311c450780f310d511c644d80e910f90a2e1b183908383062c0e083cb051611c440f8007027a22141f183dd0b0a2b944678267044a1f14180847307150a2e0e083cb031611c440f813d110a0f8c1ee858515ca233c28e81070f8a0a2c1c94585903e062c50786df10ee217c33b84fd86da2cba238c295180a0702145c30104cd08962e1885f144603bc50c41c185160704167822508e211cc5c3844c88e7063c0c684ef0a220884074824b110111c60c9819104a221ac004803300a2064c0c7810d024203441ad889c844b07041b1811501f6036401282cf044a012c1c8842d0585033e06782ad14d1070614582250382283c606886b17d213dc440845f10fd07060e0819308e611c40c7818d0846226c606887d01d20324067822106b6092c08884fd0b2a1612145c28b059e1474083844d057a0e42145c1930322094414588cf141e2e6443b428b911630341458a0f0dbe215a145c193031e21f443280e30192033c08682a906aa0d6c14588e10bd622f2445c103181a21a401581af02ca008c0608b8c90d3222c50786d710d1222e36b888a981b064c0c88251173304540048859806601423d6c2b3057a1132112cb67088e13bc1128b990f5a283c36f8be910b219dc4354be9831e063407982209733063c0c882cf0892104c0bf47ad831e063444d822101de03a4432867710f90896223818f031a1eb411287b6970f104c5344b7b865a12325b7c1a702bd2d7623b848307dd2d1626380af03b52d0e2898b7496370b3c28e8107108d2c362a88c0c893f2bd424f44d38aba134a585c0e311692aa60168b4281cf039c5544635895e18d2572c2c9059e233a571c3d702792b061678b8694d3063c0c8817e872b0a541ca4a2d86c603ec1c84a2381f60d8c5344a198326063403a46e380561b8a08bc0f7022e04ba507c0eb0326063c582492f817e2dea36fc193031a0c1436f490180562fa2371c1af09ae02fc5c6413d8322063409e46df81e201d236dc02d16191b5e0c8818d02711af607c81ff022e035a35ac11906d203e406c468197e61664127464b8c96283c14c86b50d02288a03bc07700511ad635a819f14591ad6023892f0d5b00cc5fb42dd85aa0b72354c2590d59192e325868180a624ba335c2d517d9192e003829b155a286417082d5125e28b4314c03d0a1d1896129835705ae0aba30cc3cb04e1183e0168b0a8bf30da45ae45e786c603ec1de45c986ae0e022d6cb6f168d166e1668b1a84130b2c5a240d581aa0822296c32f0695140602f80d689af095c0208ae284d709ac1f482cf0645) (ReplayFast.packedGroup 6 0x259c07889b489970ad460b439f873e132a2b5c4c1098615aa3c0c25507d11c863d0878508161e72387c71908161c822e5c5cb0e1e1fda3a8c0ef12cd1d3e3c0874f081210343cf474f8f2e102c3cd47118fe6203c20588108e1f1034409470d92fa1e82041c0830e1a1d3c1cf87588e1b0e741cd875081071c3c38683990e2101de041807682d305ac0b44a2b883e0b0a514c4f30d1d289e1b18bbc8f9705243e5416982d200a2512c4e30a85286659b8b58942b11945f44a1388c22dca505c04b15492826288838e93c70ad45b149b988ee2afa4dbc48909060dba4bec799080e1e724bdc2990b9924ae20b89b2925318b41a947d586d22e9a3bdc5d10ef51f361898b3c8f9707ac60a4769832a07ac0ed476782922ffa3b2c7650f961d9c1cf87d48ecb1f343b283990ed11f361cd839d0f992236167888c91ab00bc62348bf83ca093a080c253020116461ee85908943017c5a641a589420692451c1051431228601888d4913f013459f44e7857a139a44ec4e3058522561518474837f24ac0df8053000d0c0e14c8b1e837f225451381bf17c6059a0dfc303037e282c14f8bc51255225618181bf141622542c08166912b06fc50582cb060624ac554831112fa2d944dc835b09f20f3608686cc86070a4450a41bf85b215ec4954167917e001c14d81bf13c62df45148a9d1426059c5908a0882cf24a454e8a13008e00cc0df89e300962df451488a3113e1734132830107960c0c51584170b22059c5128b2d08722c441c74167837e278c13285cd093a0c0402480b5008e00d4000889d1142059a181c2650796173424e8301009202d454e8a13008e00d400081bf13c624a40258b7d1452228c44e889f114228ac2c88895144a059e58f830312f600ac55a89b7079a03ac58281e502cd225620b82cf187e22542264591826a0fe441141bf92522e7c01a8033000622fc003889d11420124170813b02720aa40f280511666164408689b70b1213e40df4b9f917e1a240034b7d917e001c44e88a105360b94170804700920bfc01a859383ca164a590c29f11312be614d8006918712241f54891805a224245fc05312510c16182837c916f138410648ad81e20dfa146c28d163d2246151831913350f1602083c4911f0d8c07f838c911b14441c8488187821bf21e1c3c307d521ce22e84570a6e11b2438c57b00a9162e0058041161e09d22c0c50f001608221e3c0c10a5907862898b9e834705bc1e3840281eb068c07a85810b1506960f0806f0349216e01581af02c9208e20c83c88fcf0d045be477b84aa0b2c5b8465987ca00bc0b0423d859e14445cf40ab85f602ac033417586021962076c67d05560b8206fc03d0df901b608280c1104500c614d806d116e05d441980df10b601a40188bf1153a229206fc85b01be30f443880e3047a223c0fd87e705c1037e42d88ad05ba22c406f887100b203b444781811886002c4198bf50ef5219e05b80ec90bb06540cd8af890b7216c42e88ad05ba22c454e883317ea229242ec105032a012405a8823862a024206fc369032e066c06f42198a3a21da036c8b702ea086403647df8332065401581628433167c0e881c502f60a5416c8199032e0654411802b02ba058c5f88181086a10fc15287df0fc61fec10c8b911121208e14a8715033e011c356888c8e2b0a54590406d916e0a540e881c502f6217403688230d9a04840cf886680db217416c8055032a1b3409480490b9a01b40378714847b060411e485d85c22e4416a883b10ba230c58f8121117e2204614887297e3012c0cc819b04ae2fc261ec0fb1879312620b82cf16e121ce448887301d2307245bc175116e0b642bd8848988f07440e2817b188d1b46201845682eb167c0ba82550332066c02586d10051311e0cc819507ca058a621c1d1038a0664621417582ea167a06fc11901bd08f60cb81950a3a041c11e417582ea00b40058bf70cd6219a0bac00b053605d43bdc29105c20b545fb88c282eb0a7c14d81c503a200bc0ba800b032a01243bd806b16221c62622c181046d310601781811881310e0ca817b02b90ab615683809103065c0cd8880815304240544c41833206541f28164815314740544c3f859e2bba61ec363014530ee0178208878b0f142004c39848a1b3261bc3e5059a183a51bc02f146d30d6195865296c31444167813d16c2111207ec05f01f930ce25781bc986327846064c2f821a2112616c4850a4126d607189b49857131c1a6496d870e11324b3c96701d203cc4b64c29859e0d7428e8a68953f0c5454f4bfb81be036407c82068a17142c5fd47578eae154c3ac4c27820606bc11a430f861e01840474af7859e2bda064c1030a3a2862002c0c9019a0014156817e984b08b40494c2385422aba50ec3151439308616383630581307e150852c983b07ec3f34c1b80be03dc06e47e785520aac3f34c1981e613dc3474c17857a0e4a608c05f01ee0232606c51d059e1132032c0dd00ca12325f7c2a117a12fa615082ec979f03cc07489ce94c303dc5304bbf85421bf25d3c1190bd52e8631681629733041c11c4b97890a147a484c2c7072123de48480e311ed004601180110129267e07780f3133d20960608105062a209450c4a6180be29825c3c4c1098615c259dc5730ade134429c803f165f0a0c5f786fc95cb00fc5574ae389fa)) (q (ReplayFast.packedGroup 6 0x10d416987e98cb6195c2ad86488f171e2c31d444f84aa28321f7c25b04aa009c009844f094a0fba3f2c4070d351f8615d82b10af22bec252844488fb071423e8afa8f97195c205864e8f17157431b400583f60012169c7cb04ae1e2c3f082d312911f863e5801b04ae1f845d782d517ee299a3f0c2d30f951e2e3c58257155a29623c5c7cb00a60a6412b878a8f97095412b8aad14711e2e54e89488e9712ac1f4474580960d9c5154155828605540144709842208743a246bd85960c445dc46a1809a0d8c61f45bf88f630b22d3ca35089d169614b82648b1326641d78992898b01a42d28980864f1314193452785361e12259c00b065a0a0a24bc36517c912461b38be4873713041a4432789821c82117c031160222a2115c7510e45078e0e986d082a710fc21881530ee9024e0498aa517fd069626d84a30ac614820d0c4e10a4d05de25283e882d3026413d408b8922156c25c407f83421f840b487c7011605dc400821f0e9601fc35e878a82ef08bc3c5416982d21e2a045c7f10ffe06843f0808b0b8e2b542b0881082d306843f0816902921f1a0b4c1a10fc207ac3f887ff0116171c56a856103ce093c1078acf096a0d4a045c7f10ac2079c35186a1092a1fa425c84930fea1e2c25981eb02a201f4045816902ed06863ff87f1034a125c2b081e703c616fc2c481a1026e05e43c541a58ac2083c10d821d04221f1c3a588010fca13840f185bf0b121ff421c8189026e04b438481a50fd20e2455d40d381a60904115422f845e1f2a0f7c22703dd027e04f839b0ac220440f3859d15d6169c193446f86220e3a193c32708de12e2492c03f050d007600e800d0119242e1d783ad13ad240e59480508ff70b341f284488fc71fec10a87e28fbb03fc61042c1858e0b022ecc5d90b551f663ec87dc8bbf0d2c2ef83509057131c41548f78a2606bc0c08be690f70604223486d85122aaa190c51d064120a60c08c308ebb0d8426e839286432b04190875c904f04840974011835e0044550480d9006157440243c1862221da1dec5490ad9038e229856c80d3038c07780e110da01a41de805312050ef616383bd00a620a4413890d072a2ab42a58907120a0824150831100160f045d443bd8a3a21dc180831100a625ec482406990da203407180ef00d2038447b8007077a147443b8301062225ec4df43bd93a621ec43c857b137e0b2c1de831106be0d8443b87b109de27344d54395855e0e54183850a87830f045df486f898e1314140486d81e2038c40689cf00a6242a406c29b101a038c0788b9105c2271416a890b17ea2762406c0e301de03844068925037e21b42a589ae90db21b443782cb077a0c441af83610f62269c14d80ec924b038407780e3101a21b443782cf124a26bc1de831106be0d845a38271053e0a444d84925859e038c077880d10da21bc07082911606240c4d889a7009626ec2c8892515dd2036071880d062221dc28e84ef01c20ef41ae829b05c20b5417f89dc901b0a6c071880d163626f40cf89c0937b147459b8876901b038c16c805505b215ec5c882e1137a0b545fa89c09017202c2ae880c885f10bc21e82c28fb3155c2a987d88fbb1f742ae87da955314743ae4aa5984a023a495cb5112552a860c0885a936b140c28686a8931f142428c86a883fb0d5c27981fc92fb12bc0dc49678a3a23b6602844491bb0b14138461986021862465c2e9058522c61b282c28ec3071c0e9817b0b751d6615188988eab1d643b085590ea91d662ab85610eb10c8615e8321168122961648aa090831f044c78784905b01041fe86fc903f0a54555481d882a14c2409c3b305c914be1b985510a5d20460f3824e8f370ddc55b87828f1b126c10e81a08dbf0d9c1d1451b84622b72278c4a9180107be0698204837712a40f781ba816302c45ce422b8456232a243c4ef09e10496092835711a50fae0e881c502f6146a0c5c3eb00a6062c4264273867209ca1f5c18b07d600c4211846887d723640c5c48703160fac018884087d7121c0c58841031607140e8817b05360b841f58b6c8d0313cc562448788c2062c42481c503a205ec54c83eb87960f541e9882d106600bc36f418b8316108c230845f006223741f5803d155a22e21f5c4230062105c02583eb04aa26cc2438355005a2184028810d022a13e443c43eb884600c40cb819511522c0c443824b00a2001c09481810469062e3cd805308da1534025848b08fa062c1f483eb04aa00bc5f8848700662ab434488b8831707140e8817b0af6062c36f802f11520a6c3c682e105aa2fd4458418b838a07440bd818b032e06540c2876d0ee61dac1ea8887103a0a6c02381df04221a023cdc05311411e3e20586dc824b065c0cd835506b2049443c478d91520a4445243a1874209140578547090a0cca215c7530f361d6a1e1c42b07851d762658ac08e9b1d343a983730eb91c6e3c7878d06ee0dcc38d478f8f1e1e4c1ba87268f1b1e3438e42bf857e0ae4014480f8156019c17b83488fef0ac415d844c8bf70adc15881688a5f13541ce852e8beb0e7457840c78bf6031c01445f38be617d401445d98bb2301a38fc71f0e311c3e38787248e23100c3a745cb8b961c423c6c78d06f21e4a3f9c2b3074d1e8647681668f3f192c0b383b1000d1e76020881e8f37156c3ae479785620ae41c647518ea2) (q (ReplayFast.packedGroup 6 0x4de21a814d07d9037616980dd0a561f8206ec6dd026e063406e86f4831b0b4c3fb81370e02204437684bd0c5a19e40c681df03fe1a7c1a086b106760d1c35d85ed013a0ca431141ff8dc2008412f86b1094e2bfc31d41378dba04dc169855f0042095c3f083a10d6612fc3138a350c5a2bfc35f8669094e06340ef86a704be1a441a385e5013a2f2a09bc6dd05a6157c30681ff0c4d037606e813683ff0b4c2af802104b6095c51a862d15fe163c35f8669094e1b0c0c681df0d4e12f412f8691068e179424c8099152d04de51a83ee81bb10d40bb409384aa095c5ca402185a600843f08229004204dc260809301c20b4c15c825b04aa096401284a303fe0de4354850b09c203741ba4379831619221bac06912ea03a44b441ff84aa04dc251822904b20c8c01082d303fe1924535862683ff08a4169855903fd08a61ec813701260384009802509fe0252010c021026e128c035c47d0b6d008609b809301c2008415c82b104aa004c01283d900d60d141c9809506ea08a43648a4706f21aaa1bac09301c2004c1ec8025026e01ac1a2809505620ae41c982550cf21ac4038898106ea1b3a035c3f1012603841ec8013004a02341c8802104aa08a436489850ce201ac2f442298126087c12a822911f10fc604980e107b2004c012808d056209542f6867900d6086c4ba82390aea1ad442385f687b318b409bc2d3026e024c1f883d905a50fc636e83f1012603840098025098a0b4c0ca84af0b6e1812262c095062a024c0708013004a0254256802105a6147c26d860487e30b4c12d825504b215842ab81ff095a0c8c30286c70986136c0c5858683ff0fc40ff42298126038415c80250bee037435a857483ff024c12a84c50042149404980e10572009406e81ff04521ad45ba865e8bef095426243f1812603843cb43d981c20ae415882550026009430286cb0986136c32b818b0d5212b4257838d012a1abc33a837500e22602049c02104aa0b4c04983d904b60fa4255813687b30fc41ec8027002605942fb80210c0608cc0c3460381261b721f8c0930bee008416983f10f16008416980930bee0fc41ec81490fd1024e1ec8021004e004c0498ba102ef096c12a817681270b4c049865b07b21fd4328409381260ae41588a6b0c050fc61698231095e2b9c30243d987e20f6436ec13705a50f661f882d307b21b4e36386578ac21bca1ecc2d307e2024c30284c307b2008412d82590316142c36985610312195a369c6cb0c4e096c12b858f080e1b0a302c6050da6155c36546058ac2156437f43f180420b4c1f884a30c0a069457f863f8c4e156431f465b8de218ca324c6f70ab21b1a302c4c10126096c12c847d0a150fc61ec83f10c76181434f825b04ae163c3c0460581260ae4158834107150fc6169855f0126189c15c82b10c050f66049802105a6181432483f107b1192612a83ed0dc2157436e460584b60954302887f0d7e158436e460584b6096426083f10d7e156436c89710dc9180e57f84a70715024e16980930abe1b1c2fb825505a60084049801b0d9213cc5888934812717dc04986030042149411982d30cae1584324460381261bec16940938bee180c3028651012608b45ff40938ca219e431d8aff00420fc437082550026009425386b10ffe17b432d809300de0f544c247ff84b6095c1a3858f0d3e1e0620486ec8cb717b412a8013004a1ac404987fe87e3096c12a83f08ca3008412d825502ee009c009862d02c6096c12b86f50b1e1bb40108ae90f1d1816301865a87e312941f846038bee008429282330ca2180653586128bfb096c3c045f780420b4c2fe898b0c0217dc2af85590c0618144c7c4a309b6147a4c5c98b05a517f616985fd0c02262e2b085f68bfb0e4401082d304b6096426085f70ab217f430289718316142c0d2439185720ac41c845558aaa1bca408c25b04ae269a3f2c00703f626fa3f0c7e50e0215643674137826e1bee37d85610d9d18861228a9a8bb700c445441378aba157c36540218bb618843f084390cae176c3f084310872062c09b82bb0562096c01380130042095c40884c309b6262c4c78add02ca25c44d3c45307fd25c60bc862e90230b4c2ab825b04ae1bbc2c7863e8fc318842ed813705a61f8437486ed0ab61b0a3f0c25b04ae1f841ff480184b6095c36a858f0c551f8612d82570b1e114c31b863b0a9e18fa310c5db04b6095c31083ff0b1e100c22981c90af21f8416947e58abe154c36947e18c76154c31f46218bb604dc31084390c9d188609b86ed05a6157c36145db826e096c12b86e7080607243f085da826f04dc3f286210c651fde37a87f58abe1b1a3f2c1370bb7176c379462183e61f822edc2d30ac21b1a2dbc4c309b61aa209bc7f50bb604dc3fb86f10c2e15de17587fc826f1fd43f281370ffa185a09bc4390fea0b4c09b83d98dc2157c35f41378bb62bfc24787e50c42052421c81370fea108c20483bf07b216dc2bb87fd0f1e19943c6c1df0f191f96310818105a61184125844e8f1f1b84204869e8c4305e42ed46178c2e1e3c349461788121f922edc7f50c2610e401380130c561024203861d0c6e0d0431681630c2e188431d82b9056209540098025068e0e2c31380930bb60dcc03789808feb10d43fa86128fff01bc4b847cb8f96190a3fec25504ae0a923faca350862) (ReplayFast.packedGroup 6 0xa043d8447d882e06043fd426181820982227c1af02062e32217c107025d103628e887a881706046064409960e14f436f4347859e117c1a3430d863a00bc5da877d06190ffe29e8b5684c30c6441f4203835e040c5c6809100460c041308aa081b703e410180da87e3003c5d8437588360dd21f7c4190ef90fa60b281d70ed10f665a38270877f091402843bb968e183a1dbc1070729065e20b8196873f13ec15685308737105c3524279960e09e21ccc41d0b0d0e3620b896d04b10e262e881e6836b071c0da437b90aa17bc412437586ce079a1b9c367083e079a1a3c41716450bbe199834a85a714442b58b60858710640ab42bb8a2e1f32109c05f0942084a15ccb8f05e10ac622a8aa303cd0556111836e8027004c0aa429580261d12145c013085d0a06009875c84b7004c46540ad802602b2058c0130161028600980a080ef004c03b42598026282a12bc013143509560098c488487004c14541578026055a111c01309b9086e0098b708427004c44f41ef80260dea0f3c013058506960098a8a8053004c014416f8026113426e816e832f060c224418f89d6082a0c6c215162905de23d836e82df05840af8135096a12320b4c0f70a0105360b685a8826f0a5440940dd8026090c6248574818f004c0b781710051027e00988e9113a151a045c1e502d2187a042c29b05c902065c485a90e4101ae16288c8804f038c2b94025858a0a74141858b050100861508bba8027095412b8013054a014c009825504ae0a94175802100d60aec22b893a80430634319401b812a0d0c046401380d6008412d825504ae065c042846307fe004c04f83d9026e1f2a009c197010a01ac010808b010211940bb80130036009c20480250c56083c3b3864c804f01ac01081970ad20aec15c808b03161304009801b09521aa4276808504b6095c23183ff0c5e193c1118766804b01ac01081970ad20aec15c808b0316130425486a909da0214040846502ee118c204844f04461932009c19700d6008401284c10316087400984cd0d5100960cb806b0042021423281770ad2096c12b846307fe1e3c376401b832e0214035802101160204232817704b6095c23183ff0cda1024337401383be126c0cb806b0042022c12d8257010a118c1ff808108ca05dc0d284d50ad20aec15c84ed0a9a009c009801b004a0374204844f0d7e079c06382270c9903760cb806b0042022c12d8257010a118c1ff808108ca05dc0d282550d921b0c36a8b0d07aa1e3204fc61d029a18da049c4c7073501ae04f8197013e01ac06e85730ffa0d0419d81ef04b615bc12c84cd15a60b641a3854d01261aac1b985e903ca0eec35b86850b6a12fc04e818f0b2d07be04f86c683cf087c3cd41a58dca1024377409f8aee027a0cbc2b105da0212049c09f0aee1bd4035c06b03ce027c1758093032e096c12b83f10b1e18ca0cbc25b04aa1d2a035c06b032e0b4c324819705a629ac31f4197832e130412d82590ad214140e881ee832f065c251809303ce0ac40d282130ad20bb42fe834106760d1c37b840b09761b1c34286d90d5617a435b86e7031e136424e83bf013a0e64177421381260b4c0d2864914d6061c3094093812601ac10982d303ce027c17586d28427024c2618565081a086a049c1e7012611942068213043726d40f7c1c503dd084e0e681ef82f618ca049c1e705a607bc04f82eb012507be16981e703de2dcc21c860083df0bac3244197832e138426084a30d5107a6018888683cf1ff404f406b8946158c03540d397fe040c0dd409389321bda042c0930109027e14c80848117062c04540858d2e062c04080850117159c23e80dc810b1a5c04086910d3615840f382d30aca1a7c04f80d30116171c56a824f041e0874042866481a71a6c34f81e70d2215843458373092a17142d8869104b2095c1db83971781027e1a986910d36158416985650d3e096c12c809f043a0854332867b096a2b4a04fc6910d361584169856516f21a7a040c18b0d22096c12a86a30ab20b4c0f7869b0ada079c040809f0bc20d4c256824f0b3a20ac57589b503d2124c1f48692813f1a4435180d30d160ce4346809f0256182a069c1e70ab22bb424a40818d221a8c0f7869b03ce15640c582b904b2095c1ba80810d1612542de85a3042618d433282110cf6034c1d3860b014e0e7c3464213841e0ae415880270026006c01285f3071a086c10986650c8619ec25784390341020610780270026006c0128081010a17cc10d866486eb096c013801304b2006c0128353095a20ac24684e10cf608441098665071217ca0f7c55905a6009c009801b004a15a434f8375041e087c10e82150c8617cc332867b09e20224345852f03de182a1bac55905a615a434f83750bae2b542ea859509aa2a4c345878303ca0d142f04375981e0dd41cb83990c160fbc34644b1895e1232253c4c118550e26044838889331554363447d894616da040c081095a0e2612a825907120c8a205c25b04ae102c1ff440d83b207444da440b857611621f8c6f30dce101c36c41d78396075a1f7c25904ae02bc19941e983d212e21ecc61710021a5420686e884bf0d7c12f4393857a194a1c8c25911610de61648a1486eb15442fa4329858e23c2135cb871675097e2428c3484530ad427341ff896209aa0c6c25b04ae163a0a6c40b0c5d))))) (q (q (q (ReplayFast.packedGroup 6 0x135c0ed803f066202fc05944e180562e342ff80950672006c141448784ca293c16e8a48879b2d1401f828287371bf419a8286868f146422641ef89d6081a0f4ca9108b1065e0918541075105fe2af82150c9504ee14f8bba8273015409d8139155a27ac0bf86a1032e07a403480c912e507a60bf813b155a04e44f5842303d20d1c0f789e6868f05fc167825906aa04ec556813913d61a844d58299079a04720cbc13b155a04e44f5817f000e15544f3824b053214044fd417f80aa04ec556813913d627cc1a3813b155a04e44f5817913e605fc22f89fb0d9a2fd4094839b13e905fe09d813913e6121c4f382cd04b20d5455689eb1112108c0f4841702fe26ac27082891776065c1968b470acb139422c44e1879a1652243c13b0272245c09d813913e62ab44f58299008e000436682df021a2dfc4d5434781d60b7c4d54217848a2dd209cc13b155a085c2438a5100aa2ab4167825906be0d841aa84e1138622ec45c8131160628bc5a38347159629644c38069049604e445a8007033a07e428e8b98890f04ec10b8055155a2c0c51782cd04b22ab45818a2f059a04c430881390796183c4c38487060201bc13882890091121e0788355155a0df41c084ef1726157c52c423d89fa2bba10bc055042e08f42b282cf0a3a105c0f7818b090d07be167825906be0d8411081ee8acb2c0c09d82170d4208f428e856500d2228c4bf45659606085c11e8179166204ec28e83471486041c393855f0e3908f602a8217047a15560bc82cf04b20d7c1b082210aaa062c0f7455583061dd211ec13b000e085c581824b047a290a298c5530f29085e10b805487ef040c497439b875e1c7210bc39b02760fdc16f8bf50d9a043410b43f785be0e6c166825906aa012c0bc813b07ee14c422f86cd17ea043408f8129013e15542b280eb023a13e4389871d0512162421a8a208acb242c4eb87710f2a10e42bb455593a229ec075871d0ab21ca2298c2cd007a18a42aa85650a62242c3c84565882e144c243455593a214c6075838c890f2cc422243f78276001c07981830e261e1c085439b82762c0c51d839b17ea24ca1cdcb03027628f44998b03027605e401e82df137e03ac1cd845f14860ebc588871c873726fc075803d071b2c4439142df807a2cca0bfc29f02fd065e1668196842f1e1c26e4197888a121c138417f859a105c22a804d093a26cc222827504e2002c25686fd07f213f209dcaad02fe065c441813b059e108c018829b05be279448a804b04b209541b0835f13de2d1c16a8347042e27c216fcaad02fe065c14d813b04ba0a940bc861b04aa14bc4f7419782fe04ec0cb8055059e012c110825904aa0d841af829b084600c40f7819f13d1065e09d817f00aa0a6c025819708be0b7c28e829b0b9a0c043668129071d0b7e12a829b05c20b540b3824b1401065e167841712ce30140cb421787620b7a0bfc29b0cd605fc09d8b0300aa0b3c2118031155a012c12c84e104aa0d541b0835f138e23145198b47008e183c0198989164e01420bfc0550cd605fa0cbc2cf032d05fe14d813b007a2d4c02383cb000604e40ce82e10556085c28e817f03f22c4411c4217827605e402582550d42059c167825906c2060c105876d071a085c38941ef968e1af209dc13b03de246414d819f027607bc55689ed17ea27f20f7c13b155a0e6c48a839b02762ab40f78be313dd07be1cd813b155a0fdc4f282cd0096220c2118031082e24ac0f7829b155a0e6c09d89a901d60b3420b81790c1e204c298845f13e10fde14b825d155a04dc4f8845f054a0f3e0bc87848737015409d829b05ba2fd401e86cd166604342ca89ac827719ac1cd8aad0276162c02a413b8536238447280850092011c001803503ca04ec09c8bf30b2e0f3c2de85b918260fdc208439b80aa2f8c1cd8555076605e414d86cd17ea043408a8b030b2a27042b289de8b2b03ac1ac811c8aab0a6c1cd81790aaa1b345fa8129022a1c7407587151381162e5fa839a8aef154c3c94565853e117c3c24555853e1dfa1cdc555155a0e6c335872f14b515565f1839b155a0a6c1708047055200cc5998bf700a2271c0868b388a6311142248ad10e450e6e5568941155a2f8c4a1829b10260e6c4a4452f85aa2eba295c057005114963ce81da8a170fd420840bb805606bc08180bb17151406602834689ff14741e044ed96ba124c2a3845889b303ec26c44e783022dba270c2cf06c6096226ec8bd132104964688125174a21e226cc363112d13161ad84c4889f030422744d580d203a44b5423d830608f2266c8a300da030418a8511125113160fd8b0a894f218c430848c87770b3c18a88a300da030457b84a70a0e14440ca835f0c5a0d4c1dd82a4889f0604227802310b512fe08a812e897b048c37c42b186e60ac203cc079002512ee44c8b948647121423b832288fb11f4579859a8973018402f836e896b124c4744177844605dc29144a18546284a24ec04d1692079a24dc789043e1c6224cc2f505f20d2224bc04b04462b7429184790946125c2c78456892f058c0d1870c892b00a4203c2fd00cd05be3e184070f7d04d602584171366166c17a802f07ca0b34226816f0446075c5708135160d0f2612c8295092d04d609a83c907f61da40b2449383a60c7e2d48456861f0414060802f05960c7c18785c1094e) (ReplayFast.packedGroup 6 0x19e03389d71332233c53d406797be0b8416a89a5163e2a12031c139003a0604223819b02b6051c0d38195082e115415b845900ce14cc29c8be5007e00a403182fb0a49019e20b801d0272060404a84470336069c0a3815b08b206542c885750c5a08ec07c84550ba20adc01f85470052121405581ff00ce02841a6419b803a04e40c0823f01f208dc0cd8a8d0add066e00e8139030208dc20b857508b102fe4038553100902ce01f8576812b00740818139003a06bc0c0823f003a04e40d78181087a02fa046c0a50c961e7c1724077987223a202ec7ab04221ed200ec139003a0f8c2c88417011a062c219805d1736066c085805d003a0234219813907c601dc0dc814702b6072c02a804b007a125412c407780ba0074046843108be015401b859c80bb179402e401b8056025400d8b8d105a2ac40ae80190e8d017600e808d0866117c0c58139082e0154025803d044209641e4823d0046018402e84b909ca02cc316807700fa16f2059c139003a02340c5843300aa096411e859107c608840cd818f086210d422f80b315c228d427086cc847b015401e804b048600dc5c6422b890e162a0bbc58b0536121a046c5e5011902ce0078472811b08ac09c801d07c6105c2118055009600f40468125016607a43a8817709e206e412181cb00ce0bf414584d282ef023409c801d0456015409280b30ea2105c0f485b9009611542c884230e562be43a48bf5047a10f4145822302ee2f94196879d017a175c26b812e847b01545fa855d00aa00dc2d1812f09a20cec3ce86608167105c22a83e30b2213f40f481c0811b105c02a85b9027200f4115802b10ba02cc06081ab1822023404881e900c21cac2d880068457105c09c8591003a0f8c22a844108460f2c1f2822f033605640a28055009600f412c83c900520bf42b2836e8337013411e4065905a0f3200ec037003a019408582df00a9049621188d50aa901960928065086e117c02a804b04b204bc090811502ed0196092822b00ca1bc400e8139082e108c02a8ae103ae00f42d984bf0ea2066c3fd85550b6a07ac395864b0eb6155c5fa8b750ebd0fc6108873c80cb049420b822b003a04e42c8842300aa2b840eb803d0b6601940cd87fb16ce155435c85b503d61cac003829b0bd9066e0258443080e0692032c065022a066c06b422b824a04e4115845f087210dc0af8add0446003400f816080cb105c22a850d0a0613f40f480648457105c22a8125003a04e42c880550b7216cc1f8822a8baf108c28685d711aa2a9c2cd45d78aaa1234258c2f905ea0d321f8c1150382035c1b584df033612c41f845c7815600a22dec5d708b916e62e286cc824b015401e85b9162200742788055024a04e401e8423025e045408d8751040a134c025843b0026101e203825889a71cdc39684d30e6916e602a803d16220154092845f003a1676025812f0242047c08a8751040a058c325879f0eae027c21d8730824b04e402a803d003a111c09281490b722c44278859d085612fc3a845b989e215ca2cec64b133e1c8a092c055007a2c44092455b85360a645214125824a007402a812f024204543a882050ab615763cf87528ab71c2439e412580aa00f4588801d0249155601885db10c20c0c4684125882e015411084230ae604bc086811508ae0ff409284d789a21982092c0310249058e384873b042a1d0200ec0c1003900de02a812b0d99007600e803702c610dc22f8add158e088a0b1c5e502c50b963e9855d0fa1058e02a8221007a012c09c8037035600740c5802b02c601f426b861482c7007401b81630f5a19dc09c822108be18b4015808f165601745708769157a04bc4168bf5021a0a24172879f0aaa2f3c39a85610ce61cb22aac5550f420ec42de45558e6a15542ad87368aab067c2aa42e58e620b942e04163844200f4025845f0c5a04e40d9818b0b22105c21d801304b20174030807d091a0d345fa84e5170a117201bc5e50b8e00dc08f8054806f04e401b841700562e6c00e845f031617bc55e85f302ca058c21d843909c22bfc060831b0121138609c818b006e17bc22f84230b7201540258121013e131c27085c107621e82270c59d09c117ce0118bda8bdf00ac026805f09ae2982263c80b0aae154c4044191898e06422f6c007033e059a2f4c03f0bc1007600e85e5962601522f0cb1100a917560e885d48b6f16dc00345d7970a0d322dbc5b702cd17560e2817b0fbd007600e84170ba317142e3c6cd00a917065e78006803b04e400e81ab032a0154059c41708aa04e4059805d03b60ff422b40b3809600ac26b8661016516d60eb85b4803b04e42e38139082e11542e0800700561644211885d0182304400e8b8d01222f3c00b802300c21f9c55e81650b3a110c25682230919170609c85c70b8116e632585b90b39171e0e381d3005605ec3fc81628b8b091422c45c1827200ac0608c11171a024455e801700c216c62d8812e8b7b16e432545b18fce16c22daca8f08ad16c62118031082e115409c859100aa04845aa85b10ae6168c3d085b70b6a16e607980e913b516de2b9864b0b6b0ec440645b1895a2b622d1c5730856192c2cec7090e7e1d04269873a8b1729d44cc8ad71485162601f8289165d15de59a82828aab277c2ca8a848a03201c2ab880289c31d5432540bf80561b8c27040b38056)) (q (ReplayFast.packedGroup 6 0x53c06c8423155a006c0a280670a3a092c0ad414f88462ab400d814500ce007c0a68139082e053c0c084390886052c24b8054829f108c556801b028a019c00f813901b21bc405982a515c21f0c5ba85570f8d007e0a68423155a006c0a280670272105c0a7843902be056432c81a3003e141c28e8acb061a07344be401f8272108c556801b028a019c0a7843902b2196400f88990b3605340af843700aa096411182f50a360dbc1a184be82b304e40a68423155a006c0a28067029e10e40af862d01b202cc15287bb0ac21f0a0a7c14f08462ab400d814500ce04e4166859b00aa012c12c8223070611f20a7c14d0036053c0abc2a51711053e0a68423155a006c0a28067027218b42bc84a302be072c27381f5088603640db805504b2088c152852306be0e0c177414d88462ab400d814500ce105c218814f029a115a0a7c13908462ab400d814500ce054c21f8417086210f41ee83e3029e0ac400f815d0c5a012c362894880bb01740ad407f80fe1564280414f8036108c556814500ce10c421e8055082e096425a8458828b00c445c40a78656199a03cc079176502862ff8bf6811b16ec5fb40678272019c02a801b01662162033c067011a028409c8aad0036060422f8417088a0b340ad80b3054a2d5454887e28143023422080770272019c22f856b0036105c22c853317ca02340ac814505fa015415f803b063d023600d806708be105c09c87fb01660a943e0406180c225da033c01b0272019c59282a5059e105c046844500aa028402582590986114c04f835f0efa074c570824500a2055c38884a915f9028609c8067003602cc59282a5011a2ab406c80a70141036652c8a390a5e299a053c4170272102c00d80b3164a0a9402a8aad0c5a05cc57e8b11071e0c040c7408d8272006c0338b2501662ab402a83e307ba0f2c1678259014e1f12033c01b011a04e4152859b00ce105c166844d088a0c2418b80d900aa09640a784c308a613943be848c829f04e4556801b016606040a784c704961e7a046c13901b2019c0be808d02ee05243a78453171105de09c841700aa012c00d819100762bf4570809f0a8e10ec0bb4191827206042ba80550096006c059819108760efc04f41918fc616da046c17d0aea130c09c806700aa036400d844708a60644046874f15c207ac48183a10256177a0c8cc45034e08ec0948b110ec2240a0c7c49b0b9a280a0bec13901b2006c0598aad0142053a0adc00702ce14bc50141258682166a06cc13900ce015431680d902b623a457082450249056e09c815b082e015400d8259087605f423b847903c6151a0bec13902b6105c02a82590876006c57d81c9038e151c0bbc4830da1056e316809502be11dc5708546829f29640cf8a6681b3105c09c806700aa05cc06c862d16aa10ec12c814f08f611dc0ad836e82e707cc0a3415b80aa2bf4599414f8272105c033805501b218b45aa843b04b22bfc57e814f166626da0a7cafb0392105c00d840308b9049657e805081b318b404a815f099e051a059c2890975028603f85590fe21fbc2a787ec80cf006c09c805500ce10cc12c8aad07960f945ca80a7086a02cc05082a50fb2139424c8be4816729642d28a38814f099445340678036105c02a804b0926116404f84410036105c24984590a8e12142ba8aad02720f9405082a5172a0f2c05387e300cd029e613823b112604b4053834c814302cc21a843302720f8c260801b07ca2e541ee83cb155a015412c84fd01b2063c05080668167006c31880b1882e115a052c0b10665028631680a480cf0994501401b80360b3c09c8067039e02cc2c880a10a2e179415740678272019c00d82cf082e102c3508423024a07140e8818b006217540bd8445000e13540a783870e45053e1678076824b006c033813901660b3c2c880a10a2e0c4c15785e9099e06b425b40a1827202cc050406782720f8c1f283cb00360b3c2c88417084608bc5cd80668167105c5cd40a1859e1644033c7c500ed018e1b284908037006c5fa8054806f20b400ec86f0165006e0318067027200740c081e1082e006c224844d03161464284809500ee0dbc23f82f90f3a12c455884e710fa015200dc139003a060403181e100ce00dc1e583e5024a0284284836f05fa05dc0d781030035028609c801d0302018c033803703c20f942ad83cb014208aa092c06300ef096402a4067827200740c08591082e01345778b9b06d60db403384fd17ca0d1a033c181033207140e8812502f6240201bc139003a060403181e1082e019c22685190a12025403b8aef06de00dc2584077801a007c0be816115c22dd2033c01d082e019c21880550b722d0c22c406780c604e400e818103c2019c57783e300aa01dc3ec80d98c5a2bec11b81c709d60832050c1af17cd019e006801f0b4e181a031c01d00c6144c21b841700ce17445ba40958c5a2bfc0af406780c6105c21b845880c7018c22f80a1003a04e40d381b10866062c04a81810b22019c26184530aea08ec06c814f15c205ec49285fb01f202aa06cc4c30b7605cc1438331065a076c29f848c80cf04e400e818100c6117c050862d082e062c0d381470fb210cc2dd819104c6025415985e5047607e402a815b0b12019c08a80d882b70904366414795c2075c547845c8143007409c8181047e018c21985ff0bc1) (q (ReplayFast.packedGroup 6 0x1c07487e517ad03be49980fb0b860d8c08a81c112fe03bc5d18137068a226a077c00701de061c548870b0e620e7439c40ed8156004c0768871148e2f8c51f41278b8a049a052c35306a20bcc05240ed8156004c076814502a60b541488a31075a0b8a0a9c81f028b21c405580ed002628ec36b8a2e81db004c33580ab028a05e41f6887101da279a0a2c0ab0026054c01583eb00aa00ac025857b044200f451d82df0d9a2c444df810d023e046c0a2415382a6152c4bf415380aa15ec16f86cd185e26fa0a8c57116320914097414f87aa24620a6c66b0025051e08182848157004c33580aa82730a6c3f540ab815629f409c814714e2222c4fb83110cc61af45d18995079604fc00341479116253c0bc803d071a03ac16f89d2827302ac09c8a711876222a09cc0ab111601540178139007a012c45088d70d9a0b7c588810d023e046c4e981458be614ac5bf413991422654078829f17760cc406f803d00960e345708a8f03e60b7c588880f034a1cca055c14d015604e4188831d059600bc5da83cb07be2ab40a341398156033661d814c8157004c0a6814f0156001c0a28055000e00f436682df1622043409c85c1139e1ccc39180cd02920fc20a2c29f028902ae017829f04c2054402a8bbb065a2fc401e822100961b3416f810d015600a44428beb02a6266450f89d682a71414135415192961b3416f810d09b9053e0a68151000e20740a7415184c2053c0a88aad127d05465568a59117222ec4c38ac509de295c2b9856f09a214e4481810d022a287c4e1414f955a29420a2c0f3028905360bc814c828f22e445d87c5071613bc21441378a2a15ca084c47b118503b61ea8798812f02d404b401381da004c0848a4a80270154009829101da04dc2bd803d149e0a6c02382e105fe000427786cd05be2c442b9810d1382051c5bf838f148903b600980ed05360a4453188eb11ce256c02382e1000200d415486cd05be012408689dd03ca032c0748ada829b06143ba40ed81da01520a2c857073e0f2c0ba40ed81da00bc009825d0536053414f8144829b0a4402382e100660aa4022805116660984086814b938e13e44c44147807a1324208833714090516042884105c2026c13a40ed802605e4076829f0a4d03b614d80ec826f207c51940ed852203b44f741098af6256a009c10914ee004c09b802f155a08245294013802629dc0a0c4ef1589004e53c8a7b002629bc53b816709f61f5a009ca6f028215bc2998539155a294c4a6804b0d9a00f416f810d025227441068b7f047608e402b8012828329dc09bcb5b13e9042651e857b1299019e033813700c20c4410c814080cf006c09b8a7302120d5c03384ef003604245398061059a22b43e78997087e183a09bc01b0762153409b8af50a9a04943788790826f0ec4033c01b0a9a019c05f40dd80d20372059ca250a8613940f3406781662032030c061028a0184033824b02cd019e09b806100362934083851d052e019c5ea413780c204dc0a2c01b14f104de030801b149a04dc5414139819e0d6c4e74061827201840a0c24b000d018609c801b00c227e45818a4080c304e402a801b00c204240a040618302006c46d88d9020e1034560806115520f8c4f0899705ee1ccc2948068828306043e7413987622f82033c0670602132a09ac4f70a6904ce57a81258a0215842ac8816821329cc1d78a7881bb2674075896e81b307bc55e804d03cd02ce2408543038e11dc57d40ad824a2262054c12d06990186054806081430d9c1ff408d859e0aea040c58d01b901de1ee83ee80cf0b3c4b3406182120c8202ec01b10e5007e0568126803701dc20b8139003e117c2118aad0036051403385030a2202cc0a3808100aa012c046807708462ab400d8145003e117c03380810b0a006c1528077082e2b842118aad028a007c22f80550b6a07c40f580670a2604e403081e9010202cc286851100ba110c0a5814104b20a9402585cb0b1e12244db80a5054a30441a7408195c2075c2b181f3151e116a03bcaad0036108c0a28067003e105c09c845f00aa140c22a804b00ee14440598081011b166c4d98b070ae214dc4db82011665020600d801f08be01840ab807788462ab400d814500ce007c2b1845f16a9018620b801b003e117c34e8423155a0514033843f02720f94289806102a2238c2d980b3054a0172030c4170036007c22f813908462ab40a2806702a610fc1f285030a260a9402a804b00c2158c22c4061864e02043908be5039204cc03080c6803f007c2118aad00360514033813900ee0b3402a804b052a095423e84390096095409c889905120b3412b8423155a006c0a2813510be230443a810d0b2901de00f8423155a006c0a2806700ee095402581b7129101de00f814d08462ab400d814500ce04e420b80b3054a0154025807701b210e421b837503ce0d9404681d715c2051c050843908f2163c0b787bc828f07340ec817a814312343be83fb0ed2028206cc13908462ab400d814500ce053400f8077082e11545c485cb03ae2b840b6858f0ed211e424185230302028203bc62d0af21bc425184e702be148c2218294803f04e406c8b25027203642cd82cd08462ab400d814500ce007c0c08af309be01da00fc0d9003e015409c8423155a006c0a28067082e2b8409a8b75039a051a06ccaad0036) (ReplayFast.packedGroup 6 0x2d9a002c0e90009019e1cb806684870af422b40a786ca029a109c21316ed08fe452801a847b084c12c423b9426006a117c21304ad08ae230801a82cb058458e816481b70db406d421f85660bb2109c2c90035000600085c0819f000406742118002129a106c0010769001e0008006841300044694201800222e20ffc00110c107d600088d883e3000446f41ef8002236a0f6c001077107ae0008a5483c7000453b41e1800226520edc00114e107660008a7483af000453741cf800228fa0e6c001145d07260008a3a838f000451e41c58002290a0e1c00112650706000897e837b000445441ad800222aa0d3c001132506960008996834300044c8419f800226620cec00110c506660008a408327000453c418f800229ca0c6c00114fd062600089be82ef00044b54175800227520b3c00110f1057e00089ce82bb00044eb41598002270a0a5c00114ad04e60008a52823b00044c34101800227aa06ec00114a1034600088ba819b000452c409b8002279a04bc00113f5022e00089f8810b0004443407f80022542032c00112950126000893e808b00044a74035837608da018c4ef004d00263f983a707520d94045400388d2004a000c00905b20a440228001172a2fb402382d5126200cc5fb8a3280030114004803100020a6c5f680850d1201240f282ff106a20c4001803504f6157c2cc818d049d00060188009008a0a6c5f680850d1201240f282a905560b5417f8001006a10942af86cd17ea0b7c1e8810d115e22cc4e0811d01a2165c5bf821f0b9e07b2022c2910062108c032807f05362fb40428689008a012417f883d107200d4107859281170d9c0bb407f80ca0024148803105362fb4042804705520aac16a809b0066109402883cb021a183c0908b330295019616c805505360024018842305b218a414f8bbb01be0cc4032807f005e2fb404282ab013613d203fc82d17b22eec19680df044205e41e7818b0d9a047c5a2817503121dba032c46905a2004c3c2854d15c22a3c24081f300fd016e0058bf680630a4402d803105b20a6c435815c808b0114170405b85b2006c1488031053605745f680470d5a1682018c59f00b600c461d80dc8063016c01e80cd012e022c110803105b20a7c06f8bbb17b220b4198832d00ca2b840bd8769156218e4080814d004e2c441a98175095a06845db81be82030b6400981010271019602d829f17760cb40668bd901be037401e808b012e088401882d902be004c3668b1105be047c095806502b205d40c387510e25057e14f810105361dfa0acc02f04c20c640d581871041037602d8097030a05e414f8158819b025c045805b05b211a406680dc81df05e43ba40dd85b211a4009886902020b8a04bc05b05b2006c0188097005e03ba04bc08b05b2006c02d8031012e063c0c98bec812f05e402d82d9003600f4110803106e20a7c3c380ef17760cb404b87e704de2c4416f80dd0e3d056614d876e81df0a7c5dd832d0f0e0b3401e804b01de09d204bc2cd009609c45888b4704461c6a045c62900b70b6402a800901162fd4525805b17c1022e00482d900362fb45fa8bdc80b70b643648a4b0762004a004c00905b221c2008c047012e0122004c29105b2006c004894700220024148829705b2006c02d89bd142d016e00482d90036016c2d08bae80b70a5c14882d9003600440048a19049629b2008c00905220b6400d829714be2c7c4c682dd14ca004409080c11701004600482d900360a4452f8297163e263416e8a65142e03cc2fc89cb183a2eba004c00900220a5c16c801b034a05645d740118012108c018822105b2006c0cc82970b9a0c0401e825d175e00440d681a680232c44504400980220b6400d895700120a5c58f82d9003623fc13283cb0e2a113c48e4009852e0b7458f800908460b6400d892d109e257407987d502be0d645d5805b011500465fa842305b20044297819e80232fd40b38297163e0b6400d82650b9a0f2c18082dd1346040c0608011012227fc0ce8bad008d022e045859482cf2fd42978009052e0b6400d842302ce067c4778b1f008e092401a81c30afe2eaa0dcc537178503fe1b180ff0425068e1ae82cf1786297454f8315034506c600d81ad88d601820d3c2d51511069650c82cf05b2006c148835d128e29745e1862114d1068e3108b3c833f2a0c00d8a8082e706742778bfc81df05cc077419b820e23c20ccc2cf00960d741ba81e708320cbc2c38b590725046608c83aa8127041c04988810729064658b849f0a2608ea0c7c209053e1af4259817d87b60f8418882cd012616b20bbc02f0f622b7c19a827482eb053422984d1181505be166841b16120f6200fc5c5003d03960b780e482e721bc16683e102e5036610384e901b1039614f850f065e1c0c437800b00822c3c200827509060acc2f583a30246151457280bd01c905ce4f0849c82df05bc14f886e82df0a7c416832f0e06065c1fc80bd081214b20afc90f003624320aec947003625120adc3d5027d056616a895c82af06f45ff84770779054e2a6814d88da006c235414580c60a2a080c3b307622a0207dc0f109e60ab450740ef85062fac2e340ed8992142a055c29304f9004e00980ab10e203b43358a3e81db053443880ed0156004c521893301de26fc07d8415020228bc01e8ba30fce04da07dc9bf06b6)))) (q (q (ReplayFast.packedGroup 6 0x794026409981320442026c04d0c7a04a432285f1013a01a405c40d9809a0d741cb867f024604a448488b70c8e197432085590205023605082c706ba079c06c841d01de0bb40c584510cfe0e8c094808c81df046405082c706ba079c06c8373097a104c053808101de061c10382eb084e1edc0bf87ce823302841ae80a7139204a4085c141121103be163810a81b302841638081178e0d740f481e701de108423c80d90a42042e19a819a81df0b1c11180d9866a288a046c35d05e20232053c0090102258c05082c7001a24e414c824b0b9a09bc0df408d86520bcc114408181420d74178808d01422c6c1ae80090102192c06c892c810302840048b1b01020464053822b01de24440fd868281df028400480a706ba036606c81b71211036611d822b0252272419d86c4814f092c4b2408d84aa0232040c2c701020364120867e811b023405882c706ba079c10982c28143002402a40958496001a02ec0070496063202dc7910ab21e92004c05317ee00f40b5800904e2093a004c12110be093c029801b00b601745fb8017014e002429e854101de03dc0cb80a103b602540af40a180a6006c5fb803d03da0284127805300b6017407b8bf7032e025420a8a0f02b9029e050801b030a029a01ac03505c903be1b48bfa814f053407740a1849e2fdc090839700a614dc00d885f04e2065c004810a80bb01741598225049e0b341628bf700760064005801702420e5c05380a104e203040a384bd0216061c56f816080bb093c0908397052a014c00d805d044a029c138831901821ec4085405d857a093c5fb803b007a183c2d4805c849f014c00d857b049d016e5fb803d00960954029857b00b60922139c4a30a3d082e0a6842a81ef01a407b81a083db2ab40f5416187d20582085c18503d9016e138812110be029c02d804b06ba0c443bd82db09562ed204ac01b014e048442f80a104e218a41cb8095000e061c10581fb03da1cb456f8a370215025620a8121104e041c556885f012a14dc33e8009020109c631480b104e1065e00586290242217c061819704e2240a0cbc541032e1fcc19e827284e32ab410041ed82f21d8c3b88705013209b40f685ab0b060442136c54d029a1dd20e8c05312c506be1e58bd282fb0c440be827081630744245818b035e09b45f4840300a620cc2a5884901622132136c2c9031606bc02988330a962122135caad0d022522134c2a1054605b2130c2d71591097e556894684bb0e0430c842882d72ab40a541318db6183c14483cb16a503f63d3855f0f29038600d807e815712245e6408984562da201bc2c9058a0b1c1598939126a00dc07080f301e203ac49088f3120a097407e891303f204c458a4037858a0b1c49a82c9127200dc340893c806f0b140448937006e20cc163893505d20b9c15a8aad126202ac135845909de158c4c185c881570b1449d4089858a20cc17482e7056a0acc29d8aad12621b04020808904c21bac1364037858a0b1c49a82c912720ba4173825f126e09a40968a29127a00dc2778573068a1d3201bc269145224f4096812b0b920c0401b833f010605ac2b1871a806f24ec06188330ae20d2429c8325006e24c416b80aa84d303c406088f284c3161449d425f858a0acc09585eb02db2ab4498416b8c722ab40b5816d177e24c2068c22101a1096e0988b150465001600281c70386093e5fa8249955a0732002c1c30332044c20a842504b22ab40e686cd05be04340c481290256211400281c1105e001a0d8c1b1038908ce0898198843f0f9c134838883d307a40f3421b857a106420d842d150d084e12f839083ef122423c83dd10510056150801483d30e4c1d1836709c6079a044c86f15c901061508702807f03041e38aaf008200fc57e8123011204ba0e5c261000d06a61808842802b2abc00a81a883672d2c14141af858a231a006c2a3001906ae23282d283531c0c55783c5043500365e8835d058e0c4444a8ba913362cf400684ab0786096a0bbca5d17860cbc09585e282d303c41c04117940e25e207bc0f101d605da049c09317810336151899b11ba0d4c1a5800b0212129457d8ac303962efc1994095819a1a0406e403f80560fac19780c1078e1c0c557835115ca0c6c54a803f09a2061c04a40a3860225ea048c0c1022e0a8407b80a310de00dc0e585ef105a00fc0d4809102f21f9c0fb40a38316087c0514145987a093a0a1c22b0d91044e00d81ce81d32cdc00d82c9082e092411f84450466206a00fc31501d20b1c00f888f04f60dea00fc0c101d211c400f41038bb207b207fc02b020606040d7844f10ba084c343814481d3041418a832880bf08ac20b8455005603dc02f811703d2304450880d901d206ac5a784fd02d2050c41183fb0226298200fc02b018204140368315058e03fc45188530366278c5fc82810a42008c231801f025d09ee08180c100da0c541608855143a18b41af834d06a602bc150833283d307a460d4275963e0a2411d426f8602066a127c2c7009a28b45b2824f04460e62131c4d106a5027e22c8493013d0976225812b0d3109661e983d5013500fe005801707ee00fa12bc47b172d093e026836303cd08ce00d82c90456105c11f8233088909261158417049213b40c0821282ab05540f3424988b2124c5ba40ff858e03fa122c04d144d03a61b5836d17ca) (ReplayFast.packedGroup 6 0x11c49c837902d9011e010804d006e01940df805508c6007c012829901e6016458182650b9a0adc1738aad123603041e58301128a0d4c41680470c7200cc3b780790e45019602a837900bf0094060805504760a24164801f01622ab45818923122a03cc02f890703f602dc582404d806e01540108463004a0a640268b031236016415a8aad128a00240608b81012202ec093405980aa2fa4039404d80aa118c16484170a2623b201bc0550042118c01b805900a900de2a58036803f009402a804d00ca108c00f802080cb0194026802500aa228c0368105062a18b4504856917de01ce556894480cb01340128055020a0b041af80c100120c541a6835305420ccc057885480b30a245558268809b02040268055004a224449a8379014e2562026c02500aa2244032402580120092024c059127101164b183d312790096012807302da01340398021004a012413a804480932ab447a404580920112039c05505420134010823b00e601540108463009a009403f80f1060624dc0a18a29127901fe479854b11f901ce02a82a1006e0a6458f8aab11f90166279893c809b015402c8021009a01ae164822b17d10136012804d00cb24d42a5895480b3013404040258042009402c805500d60a8c0268953047609ac4ad405980aa01ac4af82a311f601344a9823b12b613cc07d8429060206ba012caad00aa00940108059054601ac11d826b12890166012802100aa0b1414e823b170601640e8811716b6247a02cc055053a08ec1ab83af00b21a0447e405980aa0a7411d80f106fa0dfc18084f317a62f241e5802f0c22246a012caad00aa0b140268941004a01541628be904560262026c009009a008402a82c701622254035831105462ea44cd823b019a26e4084800b025a030c237857901262682026c04d1276013400488f3126e015441b8833058e2ab44988145054224140348b83105a211449e810d0496248408383b7025e11e41fc80c315622bec387404d809a152c02a8299155a17344a283011756011c05a803305420d4c07686fc809b2ab40268055058e2fa41158020809b20ec02a8299160217341e58301035608644a4824b1245007614f83fd003a02f41314043801224da01bc03705d90106166818107ca166c584844c807f00244ad4021807e2584010807f058a009201fc07f05920096012893b007e152c4b0403f804a24ec428884d007e255c0208043125a08641db830103ee099c1eb891c808723fc107800912ba010c262890e808724ec428884d09b22d9417b8301062627841478245128d010606487dd00da228c4968173121d00fe012893b007e2594004895d06ae0ebc60c8305125a23fc0608b030532080c48e4025807e2594004895d109a224415188ff00821d645568947004a05e419681dd016605f44ab8357075e14c4456404188ce2fa412f403f807e25841bc825e807f0104004895d007e23fc2a5893b0546179c4ab835701e22ab412e894709de13ec012892d16f203e402183370ada1c9439a8b1702f2052411c40418042243c01f88ff00d200244ae835b0082251c129826080830a8c004895d06b6211408780590a9a213c425804112ae097427d8b7900860c04601807303be2ae445f404397a62f241e5800b0e86103a020c311112a2e8c48e815b125900fe44880218a9624ea00ac1b502ad003602580b108aa027c12183f916f60082004c009001a028400a803f009a2ab449887d505420de4557832f0082241411d893d006606cc1ac80eb08f2010c05a852d06a2177c1808afb16be0e042e9808c809b002401f80a100ca08ec1448b0304560ae4117804d059200345568be911ea241c48a80ff10ce248a046c4ef0aa203f2032c00901420a645568047128e00cc611404d8606003201fc009007e17e400a800d0faa012449c804511f901262a5816c808b0a344a2403f801200fc4868009002a152c482403f801202840228015009220dc0608269155a24c41978041078e2abc1a883f5063605c42648639081e2a5401f87b88093152c004801512720a64004801501420114024830101822ab460f89448093173449c404580120114006801512720c0c47e4045808a00341ac80150142002455684f9021a152c4988269065e01042f583a905660bb4229893a808b0054004854b11e5005655680a1002a002405880e5128d005605084a1014200340048015008a02c4072806b04d501160048849155a03944a2401580122134072825e801b0234032804d008a0b1c004800d155a25140dc8014801b0194022800d0a960194022804d001209a45568bd102ee24c2022c009011a01140328aad0a9601242c081c2811b00240708065009a0d74446851116b211940948acd0ae50196004804d00ca023455683791281023604e800900ca25540468935017221b417640b9809a00244ab8537013a0ad422c409d80120134032846312ad02360048065009a0b140468b8312ad0136004804d00ca256404e80a7126a12844ab40a796022c0c4ab824b079624644938181047d0276004804d12aa02742a58934813b0024026809992aa019420a8425079602344bc814e811b019414e8081955a2502026c0a1014e02041ae804d030e041c085404d814202341ae804d025604b41d2833917f1013632383970bba08342d785ab0afa160c06c80990c12)) (q (ReplayFast.packedGroup 6 0x340128094801b007c2778ac5001e00940068009003e13bc0ed808f03c603c4347400d803e15340068025029a005c0048132802f15340a68017015a0024030400d802e060400f85190a12153400d822b00f2105c11f80b105922e3c031800c802f00940078021041e007c2a6801b030a009c06280f90126005c28f8273091e12b4257802300561f6c2b08ab28057002400f84ef049a155c32a87c90f5e01c407a808f00fa0d5c17f8ac8804f003c010801b0012061400f854d04ae025c013802b09b615d404f8b750a3e01640ea84ad095e0ccc05482348057003c0108009012e006c0c2801f0a9a008c118812d005605343e7402b801e061404b8043003e13bc2a6803f0ab21ecc383806f02d22b140ed4027803e1534094821700471cc42ac87388043009401081790a9a053402d4021803e15340048af4803f007c012854d029a0084004803703e62bfc0bd847703a6151a00bc04b001203e404985750a8e035c00b808c80431534012814d0041007e00f802502a5008605a8790803f02fc2af85591031003e012805d001e30ec02f400f804a05ac0128023004e00840898023004e011400f800f0136061420a8ac504b60a9c27781f90abe00d400340218012008c2f38021114200ac1048167158a131427783c1000d0086022854d029a017c01084c109860492010c31105961ea41ef8475063a01142a680230f8a0edc02885bf0041017e011804502f206141364045804600940228009014d011601280230012000c011805f004a0024009818b0622019c032829f00e6007600e804500b1019e02f802506222e8c00385e700122ab40168139098a056202fc02500bb008c04e800f030a0fb40bc82590ee5009e01288708047009c0128023045607ba026c24700fd009e0128423004e01341198027004605340518a08809b008c1888a090299009e0138387070a21dc013800106c6008c115800700be069411584c502e9009e011818b015e0b3c0264023804a009c00d818d0012008c27f8060804f006c011851d059e002409b8ba318120d141b0856f014a1522011c02500460f2c0138009160201740e34023804e008c1678089004a017e0048192804f0094013805d800e006c01182cf06222c941c5813d06c20d7c1e583e107b602840f78b47027e0212013c01b0046009c1e58b010331009e033801b059e111409e841b08320c1c18981f5091a0b4c0f84023804a144400d805c80231df40c1400f804a00240008871013a071c002808715320f2c0088027000e061c262818900be003c0118164804f10540cc842709de092401e8107037a06b404380490fce0fe42c38093004e01a410581c4802321c404e84150012071c0e48625002102d62af87a28167118c0f6403f800200fa057c2b50435005661980148083310402040a5808a10ba050c0010421027e2b1898e812f000407b40938096036a047c00103c1021e00081c080fb00040d3407b8002069203bc001034101b6000819e805b000408e402b800207fa014c0010339007e012800180da00045568011003e03740f58b5b103a072c080401f955a01b40008011063200b414f8277079601cc1fa80c110ca103a008c00910e2027c04e81cd000a153401e87e700922b14001801309de038a000caad00020b343c38c3700ed000600d8aad0296000401e80528003007c00282990036007c000801101150006036801b0182007c0528009005623dc0478ab500ae010c000817501960434097401f8012006c1808029003e05340d880610ab61732014c301155a021c03d8029039a2e542e64029807a01241f98028809300f41cd401f80da2ab400f830b0636025c4f080c1001204bc02280470092012c050802b0be623dc01480070002081403e872b02c6110c04940a182f2011c02580a1000e00043918713087610e4026872701aa085438b40a18036002428980a102961f9c0a8856d08762dac272804c8143144c00d87130ee206443bc856d06ee1f9c06e4097803607d2036c06d155a08041dd8871039a0c3c165807782620402036c663062a0284438801b03462ab400f8105018201b445184cd14122bdc0ca862d095e05343e2834d00c209fc03b8b03012d027e04f81c6814f053400940a5803600240a680610319028618a8004813f21c404e80050392071418081fc813b21c40e7401f81a2007a006c00d003d026609d801e8043008410f409380420552048c021014902361df801e81030084063407f9206007a03cc23d003d01ce06f801e80d72ccc00f40658442007a02fc529003d0166366801e80ab00844d940539622007a028c02105b5013e028801e807700ec00f40398072007a026c02103cd00a601080288097045400f40498236007a023c04f003d011608f801e807b00f400f4043819e075c1ad815e807f07840cf81a71452068201bc80d0abe158440a402580a6007a010c04b003f00840238043006e011400f802500aa224414c8b010b9a06a43dc401f803e06fc60c803e808b00dc02183d3003e13cc21440378086011c01b802500aa22440228b008087011c00f802500aa224401b8049127a010c0b68357075e04d4490825101222412023c22b00aa0b245f48009008e08ac01b802500aa224411d828900be03040744047808e009402a889102d9011e0358054806f009402a8891006e) (q (ReplayFast.packedGroup 4 0x4c0a6800303160d5c002800b098213442b38011000e00e401d80470806013424483330eca020c1138186802305340c5801b01662ab45ad8a9908ba04041e582b5083e1074017827880170034004801b00260534001818b06ae0014008856d000e130c29c800b003200cc01d80bd119a0242008c00d0012006c009814d09de2b140594007809e01ac0868a1f155a0562002c03d00ca0a7c039801d06021f9c01881688007003c00d8871001207240e38087000a2ab41ab8301039a05a401e87e700620122000c00f0006063c004807b001e001c00080f1155a0c0c0e681c7000a00f41ab8301064602ac3f380490702100427781d30779001e007800d03b201b418181c4800700340c6800f031e00340048003059a07bc0038aad02960a7c04c889900e60cb4168816f00aa0d5403d808b02d21864308400780f60034277800900060b340f780f1002e001c10a821d01ce005446a859b11320f940178301062e2c240ba829f068201d4226804b0ada015c5488ae3002202042024015800205e400a81830ed5005e00680f109de002400181ef008205e400b856d02d600f43f380530e35005e0068009162e05e410784ef000600045bc8193002e007c11c80f902ea2114086805902d5007e11681bb0e49005e0048b17032208dc0698776801b) (ReplayFast.packedGroup 2 0x4a003c000800300b22ab406e4003801e01dc00481d7021a012c422815e80030004006800f0012006c009814d0006062c002807d00522ab4016803d053e01ac0398097003a0c043f380310b91001600680090036004c0a680030316001c5568139007a001403580ce800f003407880090036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20132 : (runProg 6 (evenMask 217) (s20132,get4 s20132 0) p20132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h21 h22 h24 h38 h52 h56 h68 h70 h72 h80 h85 h103 h108 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u16 := (R u80 Z777 80)
  have u20 := (R u52 (R u24 (R u4 Z1008 4) 24) 52)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have u23 := (R (R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56) u152 152)
  have u32 := (R (R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56) u152 152)
  have u31 := (R u32 (R u27 (R u23 Z1558 23) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u87 := (R u23 Z1148 23)
  have u19 := (R u24 (R u23 (R u21 Z1149 21) 23) 24)
  have u7 := (R u24 (R u23 (R u21 Z1151 21) 23) 24)
  have u55 := (R u24 (R u23 (R u21 Z1152 21) 23) 24)
  have good : Claims4 f s20132 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5788,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1477,Z7560,Z1477,Z1477⟩,(R Z2642 u116 116),Z4180⟩,⟨⟨Z498,Z6289,Z498,Z498⟩,⟨(R Z1812 u103 103),Z7834,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2938 121),Z4490⟩,⟨⟨Z707,(R Z7052 u7 7),Z707,Z707⟩,Z2117,Z3181,Z4732⟩,⟨⟨Z1139,Z7251,Z1139,Z1139⟩,(R (R Z2354 u38 38) u174 174),Z3456,(R Z5376 u20 20)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6101 u7 7),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1525 u22 22) u158 158),(R Z7710 u55 55),(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,(R Z2748 u85 85),(R Z4280 u20 20)⟩,⟨⟨(R u91 Z541 91),Z6515,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u108 Z1849 108),(R u57 Z2956 57),Z4586⟩,⟨⟨(R u80 Z759 80),(R Z7118 u7 7),(R u80 Z759 80),(R u80 Z759 80)⟩,Z2162,Z3206,(R Z5083 u20 20)⟩,⟨⟨Z1329,Z7284,Z1329,Z1329⟩,Z2427,Z3620,(R (R Z5412 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6138 u7 7),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1591 91),(R Z7746 u55 55),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2798,(R Z4322 u22 22)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z6580,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R u101 Z1903 101),(R u121 (R u91 Z3029 91) 121),(R Z4654 u112 112)⟩,⟨⟨Z910,(R Z7139 u7 7),Z910,Z910⟩,(R u108 Z2263 108),Z3257,Z5125⟩,⟨⟨(R u27 Z1369 27),Z7357,(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u121 Z2516 121),Z3860,(R (R Z5469 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z6202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1733 u38 38) u162 162),Z7786,(R (R Z1733 u38 38) u162 162),(R (R Z1733 u38 38) u162 162)⟩,Z2888,Z4422⟩,⟨⟨Z671,Z6653,Z671,Z671⟩,(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R u121 Z3138 121),Z4688⟩,⟨⟨Z932,(R (R Z7170 u7 7) u55 55),Z932,Z932⟩,(R u101 Z2310 101),(R u32 Z3283 32),Z5191⟩,⟨⟨(R u27 Z1397 27),Z7514,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2584,Z4084,Z5616⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R Z5850 u112 112),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1496,Z7692,Z1496,Z1496⟩,(R u52 Z2650 52),(R Z4194 u22 22)⟩,⟨⟨Z504,Z6372,Z504,Z504⟩,⟨Z1818,(R Z7848 u55 55),Z1818,Z1818⟩,(R u121 Z2942 121),Z4506⟩,⟨⟨Z716,(R Z7060 u7 7),Z716,Z716⟩,(R u108 Z2145 108),Z3193,Z5020⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z7260,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,Z2374,Z3564,(R Z5380 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6108 u7 7),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1535,Z7724,Z1535,Z1535⟩,(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R Z4290 u20 20)⟩,⟨⟨(R u91 Z550 91),Z6538,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 Z1879 37),(R u121 Z2976 121),Z4598⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z7123 u7 7),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R Z2195 u44 44),Z3210,(R Z5087 u20 20)⟩,⟨⟨Z1345,Z7311,Z1345,Z1345⟩,(R (R Z2433 u103 103) u112 112),Z3722,(R Z5431 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u20 20) u132 132),(R Z6158 u7 7),(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u20 20) u132 132),(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u20 20) u132 132)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z7758,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,Z2802,(R (R Z4344 u22 22) u112 112)⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z6594 u55 55),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,(R u101 Z1934 101),Z3052,(R Z4662 u112 112)⟩,⟨⟨Z920,(R Z7144 u7 7),Z920,Z920⟩,(R (R u108 Z2270 108) u112 112),Z3262,(R Z5153 u56 56)⟩,⟨⟨(R u91 Z1380 91),Z7367,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2537,Z3873,(R Z5478 u22 22)⟩⟩,⟨⟨⟨Z459,Z6237,Z459,Z459⟩,⟨Z1750,(R Z7794 u55 55),Z1750,Z1750⟩,(R (R Z2908 u88 88) u116 116),(R Z4444 u112 112)⟩,⟨⟨(R u6 Z679 6),Z6678,(R u6 Z679 6),(R u6 Z679 6)⟩,(R u72 Z2053 72),(R u121 Z3149 121),Z4700⟩,⟨⟨(R u91 Z964 91),Z7178,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z2317 101),Z3301,(R Z5221 u22 22)⟩,⟨⟨(R u27 Z1404 27),Z7526,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2588 u116 116),(R Z4108 u56 56),Z5760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5857 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1501 32),Z7697,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R (R (R u52 (R Z2672 u20 20) 52) u56 56) u180 180),Z4242⟩,⟨⟨Z508,Z6498,Z508,Z508⟩,(R u4 Z1825 4),(R u57 Z2947 57),(R Z4564 u112 112)⟩,⟨⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R Z7067 u7 7),(R (R (R Z749 u7 7) u16 16) u31 31),(R (R (R Z749 u7 7) u16 16) u31 31)⟩,(R u108 Z2154 108),Z3198,Z5072⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z7266,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2379 u112 112),Z3574,(R (R (R Z5399 u20 20) u56 56) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z6129 u7 7),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1545,Z7735,Z1545,Z1545⟩,Z2790,(R (R Z4298 u20 20) u56 56)⟩,⟨⟨(R u91 Z558 91),Z6550,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u101 Z1890 101),(R u121 Z2980 121),Z4616⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7128 u7 7),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u108 Z2205 108),(R (R Z3236 u31 31) u55 55),(R (R Z5095 u22 22) u112 112)⟩,⟨⟨Z1351,Z7344,Z1351,Z1351⟩,Z2443,Z3762,(R Z5441 u22 22)⟩⟩,⟨⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z6164 u7 7) u55 55),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7770,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2834,(R (R Z4356 u22 22) u56 56)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z6606,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,(R Z1957 u70 70),(R u108 Z3097 108),(R Z4670 u112 112)⟩,⟨⟨Z924,(R (R Z7150 u7 7) u55 55),Z924,Z924⟩,(R (R u108 Z2274 108) u112 112),Z3267,Z5171⟩,⟨⟨(R u91 Z1384 91),Z7372,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2552 52),Z3880,(R (R Z5491 u22 22) u112 112)⟩⟩,⟨⟨⟨Z478,Z6254,Z478,Z478⟩,⟨Z1759,Z7805,Z1759,Z1759⟩,(R u57 Z2918 57),(R Z4456 u56 56)⟩,⟨⟨(R u6 Z689 6),Z6686,(R u6 Z689 6),(R u6 Z689 6)⟩,(R Z2086 u169 169),Z3166,(R Z4710 u56 56)⟩,⟨⟨(R u91 Z982 91),Z7205,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2329,(R (R Z3315 u96 96) u112 112),(R (R (R Z5320 u20 20) u22 22) u112 112)⟩,⟨⟨(R u91 Z1428 91),Z7538,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2592,(R Z4130 u22 22),(R Z5773 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5871 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1507,Z7704,Z1507,Z1507⟩,(R u101 Z2732 101),(R Z4266 u20 20)⟩,⟨⟨(R u27 Z518 27),Z6504,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u52 (R u4 Z1834 4) 52),(R u57 Z2952 57),Z4578⟩,⟨⟨(R u80 Z754 80),(R Z7089 u7 7),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u108 Z2158 108),Z3202,(R Z5078 u20 20)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7271,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2388,Z3614,(R (R Z5404 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6133 u7 7),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1549 u96 96),Z7740,(R Z1549 u96 96),(R Z1549 u96 96)⟩,Z2794,(R Z4306 u20 20)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6570,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u101 Z1898 101),(R u57 (R u27 Z3003 27) 57),Z4638⟩,⟨⟨(R (R (R (R Z904 u2 2) u20 20) u22 22) u146 146),(R Z7134 u7 7),(R (R (R (R Z904 u2 2) u20 20) u22 22) u146 146),(R (R (R (R Z904 u2 2) u20 20) u22 22) u146 146)⟩,(R u108 Z2253 108),Z3246,(R Z5101 u22 22)⟩,⟨⟨Z1356,Z7350,Z1356,Z1356⟩,(R (R Z2460 u16 16) u44 44),Z3792,(R Z5452 u22 22)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z6189,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7775,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2856 u87 87) u103 103),(R Z4362 u22 22)⟩,⟨⟨Z666,(R Z6622 u55 55),Z666,Z666⟩,Z2011,(R u57 Z3118 57),(R Z4680 u56 56)⟩,⟨⟨Z928,(R Z7162 u7 7),Z928,Z928⟩,(R u37 Z2285 37),(R u32 Z3274 32),(R Z5177 u112 112)⟩,⟨⟨(R u91 Z1391 91),Z7383,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2566,(R Z4058 u20 20),(R Z5506 u22 22)⟩⟩,⟨⟨⟨Z491,Z6262,Z491,Z491⟩,⟨Z1763,(R Z7810 u55 55),Z1763,Z1763⟩,(R u121 Z2932 121),Z4464⟩,⟨⟨(R u80 Z700 80),(R Z7047 u7 7),(R u80 Z700 80),(R u80 Z700 80)⟩,(R u121 Z2102 121),Z3175,Z4722⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z7242,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,Z2348,Z3341,(R (R Z5325 u20 20) u22 22)⟩,⟨⟨Z1447,(R Z7544 u55 55),Z1447,Z1447⟩,Z2632,Z4166,(R Z5783 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5847 u56 56) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1483,Z7688,Z1483,Z1483⟩,(R Z2644 u116 116),Z4184⟩,⟨⟨Z499,Z6368,Z499,Z499⟩,⟨(R Z1813 u103 103),(R Z7835 u55 55),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2939 121),(R Z4498 u56 56)⟩,⟨⟨(R u80 Z709 80),(R Z7057 u7 7),(R u80 Z709 80),(R u80 Z709 80)⟩,Z2122,Z3186,(R Z4906 u22 22)⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z7252,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,Z2361,Z3460,(R Z5377 u20 20)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6102 u7 7),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1531,Z7711,Z1531,Z1531⟩,Z2753,(R Z4282 u20 20)⟩,⟨⟨(R u91 Z544 91),Z6516,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u108 Z1855 108),(R u121 Z2973 121),Z4588⟩,⟨⟨(R u80 Z760 80),(R Z7119 u7 7),(R u80 Z760 80),(R u80 Z760 80)⟩,Z2168,Z3207,(R (R Z5084 u20 20) u56 56)⟩,⟨⟨Z1330,(R Z7285 u55 55),Z1330,Z1330⟩,(R (R Z2429 u103 103) u112 112),Z3716,(R (R Z5413 u20 20) u56 56)⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z162 u2 2) 4) u8 8) u20 20) u132 132),(R Z6145 u7 7),(R (R (R (R u4 (R Z162 u2 2) 4) u8 8) u20 20) u132 132),(R (R (R (R u4 (R Z162 u2 2) 4) u8 8) u20 20) u132 132)⟩,⟨(R u91 Z1592 91),Z7747,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2799,(R Z4332 u22 22)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z6582,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R (R u101 Z1904 101) u103 103),(R u121 (R u91 Z3038 91) 121),(R Z4656 u112 112)⟩,⟨⟨Z914,(R Z7140 u7 7),Z914,Z914⟩,(R u108 Z2264 108),Z3258,(R Z5134 u56 56)⟩,⟨⟨(R (R u27 (R Z1377 u19 19) 27) u31 31),Z7362,(R (R u27 (R Z1377 u19 19) 27) u31 31),(R (R u27 (R Z1377 u19 19) 27) u31 31)⟩,(R u121 Z2519 121),Z3861,(R Z5470 u22 22)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6204,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z7788,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,Z2893,Z4430⟩,⟨⟨(R u6 Z676 6),Z6654,(R u6 Z676 6),(R u6 Z676 6)⟩,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R u121 Z3142 121),Z4690⟩,⟨⟨Z933,(R Z7171 u7 7),Z933,Z933⟩,(R u101 Z2311 101),Z3291,(R (R Z5193 u20 20) u22 22)⟩,⟨⟨(R u27 Z1398 27),Z7517,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2585,Z4086,(R Z5668 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5851 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1498 u85 85),Z7694,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u52 Z2655 52),Z4216⟩,⟨⟨Z505,Z6377,Z505,Z505⟩,Z1819,(R u121 Z2943 121),Z4556⟩,⟨⟨(R Z722 u70 70),(R Z7062 u7 7),(R Z722 u70 70),(R Z722 u70 70)⟩,(R u108 Z2147 108),Z3194,(R Z5058 u22 22)⟩,⟨⟨Z1254,Z7262,Z1254,Z1254⟩,(R Z2376 u112 112),Z3569,(R Z5381 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6113 u7 7),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1536,(R Z7725 u55 55),Z1536,Z1536⟩,Z2780,(R Z4292 u20 20)⟩,⟨⟨(R u91 Z554 91),Z6540,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 Z1880 37),(R u121 Z2977 121),(R Z4608 u56 56)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z7125 u7 7),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u108 Z2197 108),Z3211,(R Z5089 u22 22)⟩,⟨⟨Z1347,Z7312,Z1347,Z1347⟩,(R Z2434 u103 103),Z3758,(R Z5433 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6161 u7 7) u55 55),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u32 (R u24 Z1621 24) 32),Z7760,(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,Z2803,(R Z4346 u22 22)⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z6595 u55 55),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,(R u101 Z1936 101),(R Z3075 u44 44),(R Z4664 u112 112)⟩,⟨⟨Z921,(R Z7146 u7 7),Z921,Z921⟩,(R (R u108 Z2271 108) u112 112),Z3263,Z5156⟩,⟨⟨(R u91 Z1381 91),(R Z7368 u55 55),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2541,Z3874,(R (R Z5481 u22 22) u112 112)⟩⟩,⟨⟨⟨Z471,Z6249,Z471,Z471⟩,⟨Z1755,Z7795,Z1755,Z1755⟩,(R (R Z2910 u88 88) u116 116),Z4446⟩,⟨⟨(R u6 Z680 6),Z6679,(R u6 Z680 6),(R u6 Z680 6)⟩,(R u72 Z2056 72),(R u121 Z3150 121),Z4702⟩,⟨⟨(R u91 Z970 91),Z7180,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z2320 101),(R Z3311 u112 112),(R (R Z5314 u20 20) u22 22)⟩,⟨⟨(R u91 Z1422 91),Z7531,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2589 u116 116),Z4110,(R (R Z5770 u56 56) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5863 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1503 32),Z7700,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2700,(R (R Z4256 u20 20) u22 22)⟩,⟨⟨Z509,Z6501,Z509,Z509⟩,(R u52 (R u4 Z1828 4) 52),(R u57 Z2948 57),Z4568⟩,⟨⟨(R u80 Z751 80),(R Z7085 u7 7),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u108 Z2155 108),Z3199,(R (R Z5073 u20 20) u22 22)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7267,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2380,Z3575,(R (R Z5401 u20 20) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z6130 u7 7),Z88,Z88⟩,⟨Z1546,Z7736,Z1546,Z1546⟩,Z2791,(R (R Z4300 u20 20) u56 56)⟩,⟨⟨Z560,Z6551,Z560,Z560⟩,(R u101 Z1891 101),(R u121 Z2981 121),(R Z4624 u112 112)⟩,⟨⟨(R u65 Z859 65),(R Z7129 u7 7),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2222,Z3239,(R (R Z5098 u22 22) u56 56)⟩,⟨⟨Z1353,Z7345,Z1353,Z1353⟩,Z2449,Z3763,(R Z5442 u22 22)⟩⟩,⟨⟨⟨(R u80 (R u72 Z388 72) 80),(R Z6165 u7 7),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7771,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2837,(R Z4358 u22 22)⟩,⟨⟨Z647,Z6610,Z647,Z647⟩,(R u37 Z1959 37),(R Z3100 u116 116),(R Z4672 u112 112)⟩,⟨⟨Z925,(R Z7158 u7 7),Z925,Z925⟩,(R (R u108 Z2275 108) u112 112),(R u32 Z3268 32),(R (R Z5174 u56 56) u112 112)⟩,⟨⟨(R u91 Z1387 91),Z7374,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2553 52),Z3881,(R (R Z5492 u22 22) u112 112)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u138 138),Z6258,(R (R Z481 u2 2) u138 138),(R (R Z481 u2 2) u138 138)⟩,⟨Z1760,(R Z7806 u55 55),Z1760,Z1760⟩,(R u57 Z2925 57),Z4458⟩,⟨⟨(R u6 Z691 6),(R Z7043 u7 7),(R u6 Z691 6),(R u6 Z691 6)⟩,(R u121 Z2093 121),Z3172,(R Z4712 u56 56)⟩,⟨⟨(R Z985 u87 87),Z7207,(R Z985 u87 87),(R Z985 u87 87)⟩,Z2341,(R (R Z3316 u96 96) u112 112),(R (R Z5321 u20 20) u22 22)⟩,⟨⟨(R u91 Z1429 91),Z7540,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2593 u116 116),Z4150,(R Z5775 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5882 u7 7),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1512 32),Z7706,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u101 Z2734 101),(R Z4274 u20 20)⟩,⟨⟨(R u27 Z520 27),Z6509,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u52 (R u4 Z1837 4) 52),(R u57 Z2953 57),Z4580⟩,⟨⟨(R u80 Z755 80),(R Z7092 u7 7),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u108 Z2159 108),Z3203,(R Z5079 u20 20)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7278,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2389,Z3615,(R Z5405 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6134 u7 7),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1550 u96 96),Z7742,(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z2795,(R Z4308 u20 20)⟩,⟨⟨(R u80 Z592 80),Z6572,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u101 Z1899 101),(R u57 (R u27 Z3012 27) 57),Z4644⟩,⟨⟨(R (R (R (R Z906 u2 2) u20 20) u22 22) u146 146),(R (R Z7135 u7 7) u55 55),(R (R (R (R Z906 u2 2) u20 20) u22 22) u146 146),(R (R (R (R Z906 u2 2) u20 20) u22 22) u146 146)⟩,(R u108 Z2257 108),Z3247,Z5115⟩,⟨⟨Z1357,(R Z7351 u55 55),Z1357,Z1357⟩,(R (R Z2461 u16 16) u44 44),Z3835,(R (R Z5466 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z6194,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7782,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2857 u87 87) u103 103),(R Z4364 u22 22)⟩,⟨⟨Z668,(R Z6624 u55 55),Z668,Z668⟩,Z2016,(R u121 Z3132 121),Z4682⟩,⟨⟨Z929,(R Z7164 u7 7),Z929,Z929⟩,(R u37 Z2291 37),Z3276,(R Z5187 u56 56)⟩,⟨⟨(R u91 Z1393 91),Z7387,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2573,(R Z4060 u20 20),(R Z5507 u22 22)⟩⟩,⟨⟨⟨Z492,Z6264,Z492,Z492⟩,⟨Z1773,Z7811,Z1773,Z1773⟩,(R u121 Z2933 121),Z4476⟩,⟨⟨(R u80 Z701 80),(R Z7048 u7 7),(R u80 Z701 80),(R u80 Z701 80)⟩,(R u121 Z2106 121),Z3178,Z4724⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z7243,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,(R (R Z2350 u38 38) u174 174),Z3432,(R Z5342 u20 20)⟩,⟨⟨(R u21 Z1455 21),Z7545,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2633,Z4168,(R Z5784 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5848 u56 56) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1494 u85 85),Z7689,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2645 u116 116),Z4188⟩,⟨⟨Z501,Z6369,Z501,Z501⟩,⟨(R Z1814 u103 103),Z7836,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2940 121),(R Z4500 u56 56)⟩,⟨⟨(R u80 Z710 80),(R Z7058 u7 7),(R u80 Z710 80),(R u80 Z710 80)⟩,Z2135,Z3188,(R (R Z4937 u20 20) u22 22)⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z7254,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,Z2362,Z3462,(R (R Z5378 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6105 u7 7),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1533,Z7718,Z1533,Z1533⟩,(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R Z4286 u20 20) u112 112)⟩,⟨⟨(R u91 Z546 91),Z6534,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1867 u68 68) u116 116),(R u121 Z2974 121),(R Z4594 u112 112)⟩,⟨⟨Z765,(R Z7120 u7 7),Z765,Z765⟩,Z2170,Z3208,(R Z5085 u20 20)⟩,⟨⟨Z1331,Z7286,Z1331,Z1331⟩,(R (R Z2430 u103 103) u112 112),Z3718,(R (R Z5414 u20 20) u56 56)⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u2 2) 4) u8 8) u132 132),(R Z6146 u7 7),(R (R (R u4 (R Z163 u2 2) 4) u8 8) u132 132),(R (R (R u4 (R Z163 u2 2) 4) u8 8) u132 132)⟩,⟨(R u91 Z1598 91),Z7754,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2800,(R Z4338 u22 22)⟩,⟨⟨Z618,Z6584,Z618,Z618⟩,(R u101 Z1932 101),(R u121 (R u91 Z3040 91) 121),(R (R Z4658 u56 56) u112 112)⟩,⟨⟨Z916,(R Z7142 u7 7),Z916,Z916⟩,(R u108 Z2265 108),Z3259,Z5136⟩,⟨⟨(R u91 Z1378 91),Z7364,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2525 121),Z3863,(R Z5471 u22 22)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z6209,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),(R Z7789 u55 55),(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,Z2899,Z4432⟩,⟨⟨Z677,Z6655,Z677,Z677⟩,(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R u121 Z3143 121),Z4692⟩,⟨⟨Z934,(R (R Z7172 u7 7) u55 55),Z934,Z934⟩,(R u101 Z2313 101),Z3292,(R Z5214 u22 22)⟩,⟨⟨(R u32 (R u27 Z1400 27) 32),Z7522,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,Z2586,(R Z4096 u112 112),Z5671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5852 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1499 u85 85),(R Z7695 u55 55),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u52 Z2661 52),(R Z4228 u112 112)⟩,⟨⟨Z506,Z6382,Z506,Z506⟩,(R u52 Z1821 52),(R u121 Z2945 121),Z4560⟩,⟨⟨Z724,(R Z7065 u7 7),Z724,Z724⟩,Z2148,Z3195,Z5065⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7263 u55 55),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2377 u112 112),Z3570,(R (R Z5383 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6114 u7 7),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1543,Z7726,Z1543,Z1543⟩,Z2781,(R Z4294 u20 20)⟩,⟨⟨(R u91 Z555 91),Z6546,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 Z1885 37),(R u121 Z2978 121),Z4610⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z7126 u7 7) u55 55),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u108 Z2198 108),(R (R Z3233 u31 31) u55 55),(R Z5090 u22 22)⟩,⟨⟨Z1348,Z7315,Z1348,Z1348⟩,Z2437,Z3759,(R (R Z5439 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6162 u7 7) u55 55),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z7761 u55 55),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,Z2804,(R Z4348 u22 22)⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R Z6596 u55 55),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,(R u101 Z1937 101),(R u108 Z3090 108),(R Z4666 u112 112)⟩,⟨⟨Z922,(R Z7147 u7 7),Z922,Z922⟩,(R (R u108 Z2272 108) u112 112),Z3264,(R Z5161 u56 56)⟩,⟨⟨(R u91 Z1382 91),Z7369,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u52 Z2544 52),Z3875,(R Z5487 u22 22)⟩⟩,⟨⟨⟨Z472,Z6250,Z472,Z472⟩,⟨Z1756,(R Z7796 u55 55),Z1756,Z1756⟩,(R (R Z2911 u88 88) u116 116),Z4448⟩,⟨⟨Z681,(R Z6682 u55 55),Z681,Z681⟩,(R (R Z2058 u103 103) u112 112),Z3155,Z4704⟩,⟨⟨(R u91 Z971 91),Z7182,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2322 101),(R (R Z3313 u96 96) u112 112),(R (R Z5315 u20 20) u22 22)⟩,⟨⟨(R u91 Z1423 91),Z7533,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2590 u116 116),Z4116,(R Z5771 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5869 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1504 32),Z7702,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u37 (R u21 Z2710 21) 37),(R Z4262 u20 20)⟩,⟨⟨Z510,Z6502,Z510,Z510⟩,(R u52 Z1830 52),(R u57 Z2949 57),Z4572⟩,⟨⟨(R u80 Z752 80),(R Z7086 u7 7),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u108 Z2156 108),Z3200,(R Z5075 u20 20)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7269,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2381 u112 112),Z3578,(R (R Z5402 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6131 u7 7),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1547 u96 96),Z7738,(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2792,(R Z4302 u20 20)⟩,⟨⟨Z565,Z6552,Z565,Z565⟩,(R u101 Z1892 101),(R u121 Z2982 121),Z4626⟩,⟨⟨(R u65 Z866 65),(R Z7131 u7 7),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z2251 108),Z3240,(R Z5099 u22 22)⟩,⟨⟨Z1354,Z7347,Z1354,Z1354⟩,(R (R Z2457 u16 16) u44 44),Z3764,(R Z5444 u22 22)⟩⟩,⟨⟨⟨(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88),(R Z6167 u7 7),(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88),(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7773,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2853 u103 103),(R Z4359 u22 22)⟩,⟨⟨Z660,Z6618,Z660,Z660⟩,(R u37 Z1960 37),(R u57 Z3106 57),Z4676⟩,⟨⟨Z926,(R Z7160 u7 7),Z926,Z926⟩,Z2276,Z3270,(R Z5175 u112 112)⟩,⟨⟨(R u91 Z1388 91),(R Z7375 u55 55),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2554 52),Z3882,(R (R Z5493 u22 22) u112 112)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u138 138),Z6260,(R (R Z484 u2 2) u138 138),(R (R Z484 u2 2) u138 138)⟩,⟨Z1761,Z7807,Z1761,Z1761⟩,(R u57 Z2929 57),Z4460⟩,⟨⟨(R Z694 u16 16),(R Z7044 u7 7),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u121 Z2096 121),Z3173,(R Z4716 u56 56)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z7238,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,Z2342,Z3337,(R (R (R Z5323 u20 20) u22 22) u56 56)⟩,⟨⟨(R u91 Z1430 91),Z7541,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2594,Z4152,Z5778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1513 32),Z7707,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u101 Z2738 101),(R Z4276 u20 20)⟩,⟨⟨(R u27 Z522 27),Z6513,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1845,(R u57 Z2954 57),Z4582⟩,⟨⟨(R u80 Z757 80),(R (R Z7093 u7 7) u55 55),(R u80 Z757 80),(R u80 Z757 80)⟩,Z2160,Z3204,(R (R Z5081 u20 20) u112 112)⟩,⟨⟨Z1307,(R Z7281 u55 55),Z1307,Z1307⟩,Z2392,Z3616,(R (R Z5408 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6135 u7 7),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1551,Z7743,Z1551,Z1551⟩,Z2796,(R Z4310 u20 20)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z6577,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R u101 Z1901 101),(R u57 (R u27 Z3014 27) 57),(R Z4650 u112 112)⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u146 146),(R Z7136 u7 7),(R (R (R Z908 u2 2) u22 22) u146 146),(R (R (R Z908 u2 2) u22 22) u146 146)⟩,(R u108 Z2258 108),Z3251,(R Z5123 u56 56)⟩,⟨⟨Z1358,Z7353,Z1358,Z1358⟩,Z2488,Z3858,(R Z5467 u22 22)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6198,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z7784,Z1712,Z1712⟩,(R (R Z2858 u87 87) u103 103),(R Z4366 u22 22)⟩,⟨⟨Z669,Z6626,Z669,Z669⟩,(R (R (R Z2032 u38 38) u56 56) u168 168),(R u121 Z3136 121),Z4684⟩,⟨⟨Z930,(R (R Z7165 u7 7) u55 55),Z930,Z930⟩,(R u101 Z2304 101),(R u32 Z3277 32),(R Z5188 u56 56)⟩,⟨⟨Z1394,Z7389,Z1394,Z1394⟩,Z2574,(R Z4062 u22 22),(R Z5508 u22 22)⟩⟩,⟨⟨⟨Z495,Z6269,Z495,Z495⟩,⟨(R Z1787 u163 163),Z7816,(R Z1787 u163 163),(R Z1787 u163 163)⟩,(R u121 Z2934 121),Z4478⟩,⟨⟨Z703,(R Z7050 u7 7),Z703,Z703⟩,(R u121 Z2109 121),Z3179,Z4726⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z7245,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,(R (R Z2351 u38 38) u174 174),Z3434,(R (R Z5348 u20 20) u56 56)⟩,⟨⟨(R u21 Z1467 21),Z7552,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2639,(R Z4176 u56 56),(R Z5785 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5849 u56 56) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1495 u85 85),Z7691,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u52 Z2649 52),(R Z4190 u20 20)⟩,⟨⟨Z503,Z6370,Z503,Z503⟩,⟨(R Z1817 u103 103),(R Z7846 u55 55),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2941 121),Z4502⟩,⟨⟨(R u80 Z713 80),(R Z7059 u7 7),(R u80 Z713 80),(R u80 Z713 80)⟩,(R u108 Z2144 108),Z3192,(R Z4965 u22 22)⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z7257,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,Z2365,Z3563,(R Z5379 u20 20)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6106 u7 7),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1534,Z7720,Z1534,Z1534⟩,(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R Z4288 u20 20) u112 112)⟩,⟨⟨(R u91 Z548 91),Z6536,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u37 Z1878 37),(R u121 Z2975 121),(R Z4596 u112 112)⟩,⟨⟨Z776,(R Z7122 u7 7),Z776,Z776⟩,(R Z2193 u44 44),Z3209,(R Z5086 u20 20)⟩,⟨⟨Z1344,Z7309,Z1344,Z1344⟩,(R (R Z2432 u103 103) u112 112),Z3719,(R Z5417 u20 20)⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z164 u2 2) 4) u8 8) u20 20) u132 132),(R Z6148 u7 7),(R (R (R (R u4 (R Z164 u2 2) 4) u8 8) u20 20) u132 132),(R (R (R (R u4 (R Z164 u2 2) 4) u8 8) u20 20) u132 132)⟩,⟨(R (R Z1603 u87 87) u96 96),Z7756,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,Z2801,(R (R Z4342 u22 22) u112 112)⟩,⟨⟨Z621,(R Z6593 u55 55),Z621,Z621⟩,(R u101 Z1933 101),(R u121 (R u91 Z3041 91) 121),(R (R Z4660 u56 56) u112 112)⟩,⟨⟨Z918,(R (R Z7143 u7 7) u55 55),Z918,Z918⟩,(R u108 Z2269 108),Z3260,Z5148⟩,⟨⟨(R u91 Z1379 91),Z7365,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2529 121),Z3864,(R Z5472 u22 22)⟩⟩,⟨⟨⟨Z455,Z6214,Z455,Z455⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z7790,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,(R (R Z2907 u88 88) u116 116),Z4434⟩,⟨⟨Z678,Z6677,Z678,Z678⟩,(R u72 Z2050 72),(R u121 Z3144 121),(R Z4696 u56 56)⟩,⟨⟨Z935,Z7177,Z935,Z935⟩,(R u101 Z2316 101),Z3295,(R (R Z5215 u22 22) u112 112)⟩,⟨⟨(R u32 (R u27 Z1401 27) 32),Z7523,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,Z2587,Z4098,(R Z5757 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5853 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1500,Z7696,Z1500,Z1500⟩,(R (R (R u52 (R Z2669 u20 20) 52) u56 56) u180 180),Z4230⟩,⟨⟨Z507,Z6494,Z507,Z507⟩,(R u4 Z1822 4),Z2946,(R Z4562 u112 112)⟩,⟨⟨Z737,(R (R Z7066 u7 7) u55 55),Z737,Z737⟩,Z2150,Z3197,(R Z5066 u112 112)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7264,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2378 u112 112),Z3572,(R Z5388 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6125 u7 7),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1544,Z7733,Z1544,Z1544⟩,Z2784,(R Z4296 u20 20)⟩,⟨⟨(R u91 Z557 91),Z6549,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R u121 Z2979 121),Z4612⟩,⟨⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R Z7127 u7 7),(R (R (R u80 Z826 80) u96 96) u112 112),(R (R (R u80 Z826 80) u96 96) u112 112)⟩,(R u108 Z2201 108),(R Z3234 u31 31),(R Z5092 u22 22)⟩,⟨⟨Z1350,Z7343,Z1350,Z1350⟩,Z2438,Z3760,(R Z5440 u22 22)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z6163 u7 7) u55 55),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z7762,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,Z2805,(R Z4352 u22 22)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z6605,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,(R u101 Z1939 101),(R u108 Z3094 108),(R Z4668 u112 112)⟩,⟨⟨Z923,(R Z7149 u7 7),Z923,Z923⟩,(R u108 Z2273 108),Z3265,(R Z5165 u112 112)⟩,⟨⟨(R u91 Z1383 91),Z7371,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u52 Z2545 52),Z3879,(R (R (R Z5490 u22 22) u56 56) u112 112)⟩⟩,⟨⟨⟨Z475,Z6252,Z475,Z475⟩,⟨Z1758,Z7803,Z1758,Z1758⟩,(R u57 Z2917 57),Z4452⟩,⟨⟨(R u6 Z688 6),(R Z6683 u55 55),(R u6 Z688 6),(R u6 Z688 6)⟩,(R u57 Z2067 57),Z3158,Z4708⟩,⟨⟨(R u91 Z977 91),(R Z7186 u55 55),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2325,(R (R Z3314 u96 96) u112 112),(R (R Z5317 u20 20) u22 22)⟩,⟨⟨(R u91 Z1424 91),Z7534,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2591 u116 116),(R Z4126 u20 20),(R Z5772 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5870 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1506,(R Z7703 u55 55),Z1506,Z1506⟩,(R u101 Z2729 101),(R Z4264 u20 20)⟩,⟨⟨Z511,Z6503,Z511,Z511⟩,(R u4 Z1831 4),(R u57 Z2950 57),(R Z4576 u56 56)⟩,⟨⟨(R u80 Z753 80),(R Z7087 u7 7),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u108 Z2157 108),Z3201,(R Z5076 u20 20)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7270 u55 55),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2382,Z3579,(R Z5403 u20 20)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6132 u7 7),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1548 u96 96),(R Z7739 u55 55),(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2793,(R Z4304 u20 20)⟩,⟨⟨(R u4 Z567 4),Z6558,(R u4 Z567 4),(R u4 Z567 4)⟩,(R u101 Z1893 101),Z2998,(R Z4636 u56 56)⟩,⟨⟨Z883,(R Z7132 u7 7),Z883,Z883⟩,(R u108 Z2252 108),Z3245,(R Z5100 u22 22)⟩,⟨⟨Z1355,Z7348,Z1355,Z1355⟩,(R (R Z2458 u16 16) u44 44),Z3783,(R (R Z5450 u22 22) u56 56)⟩⟩,⟨⟨⟨Z406,Z6169,Z406,Z406⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7774 u55 55),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2855 u87 87) u103 103),(R Z4360 u22 22)⟩,⟨⟨Z665,Z6620,Z665,Z665⟩,(R u37 Z1969 37),(R u57 Z3112 57),(R Z4678 u56 56)⟩,⟨⟨Z927,(R (R Z7161 u7 7) u55 55),Z927,Z927⟩,(R u37 Z2278 37),(R u32 Z3271 32),(R Z5176 u112 112)⟩,⟨⟨(R u91 Z1390 91),Z7376,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2557 52),Z3886,(R (R Z5504 u22 22) u56 56)⟩⟩,⟨⟨⟨Z488,Z6261,Z488,Z488⟩,⟨Z1762,Z7809,Z1762,Z1762⟩,(R u121 Z2931 121),Z4462⟩,⟨⟨(R u80 Z698 80),(R Z7045 u7 7),(R u80 Z698 80),(R u80 Z698 80)⟩,(R u121 Z2100 121),Z3174,(R Z4720 u56 56)⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z7240,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z2345,Z3339,(R (R Z5324 u20 20) u22 22)⟩,⟨⟨(R Z1446 u96 96),Z7543,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R (R Z2620 u19 19) u55 55),(R Z4164 u112 112),(R Z5779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5922,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1516 32),Z7709,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u101 Z2740 101),(R Z4278 u20 20)⟩,⟨⟨(R u27 Z531 27),Z6514,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u108 Z1846 108),(R u57 Z2955 57),Z4584⟩,⟨⟨(R u80 Z758 80),(R Z7094 u7 7),(R u80 Z758 80),(R u80 Z758 80)⟩,Z2161,Z3205,(R Z5082 u20 20)⟩,⟨⟨Z1324,Z7282,Z1324,Z1324⟩,Z2401,Z3619,(R Z5409 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6137 u7 7),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1552 u96 96),Z7745,(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2797,(R Z4312 u20 20)⟩,⟨⟨(R u80 Z603 80),Z6578,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u101 Z1902 101),(R u57 (R u27 Z3015 27) 57),(R Z4652 u112 112)⟩,⟨⟨(R (R (R (R Z909 u2 2) u20 20) u22 22) u146 146),(R Z7137 u7 7),(R (R (R (R Z909 u2 2) u20 20) u22 22) u146 146),(R (R (R (R Z909 u2 2) u20 20) u22 22) u146 146)⟩,(R u108 Z2259 108),Z3252,Z5124⟩,⟨⟨(R u27 Z1365 27),Z7354,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u57 Z2490 57),Z3859,(R Z5468 u22 22)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6201,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1726,(R Z7785 u55 55),Z1726,Z1726⟩,Z2887,(R Z4368 u22 22)⟩,⟨⟨Z670,Z6628,Z670,Z670⟩,(R (R (R Z2033 u8 8) u38 38) u168 168),(R u121 Z3137 121),Z4686⟩,⟨⟨Z931,(R Z7166 u7 7),Z931,Z931⟩,(R u101 Z2307 101),(R u32 Z3280 32),(R Z5189 u56 56)⟩,⟨⟨(R u32 (R u27 Z1395 27) 32),Z7391,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,Z2577,Z4082,(R Z5613 u56 56)⟩⟩,⟨⟨⟨Z497,(R Z6285 u55 55),Z497,Z497⟩,⟨Z1799,(R Z7817 u55 55),Z1799,Z1799⟩,(R u121 Z2937 121),(R Z4486 u112 112)⟩,⟨⟨Z704,(R (R Z7051 u7 7) u55 55),Z704,Z704⟩,Z2112,Z3180,Z4728⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),Z7249,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,(R (R Z2353 u38 38) u174 174),Z3437,(R (R Z5375 u20 20) u112 112)⟩,⟨⟨Z1476,(R Z7559 u55 55),Z1476,Z1476⟩,(R Z2641 u116 116),Z4178,Z5787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20132 ok20132)
