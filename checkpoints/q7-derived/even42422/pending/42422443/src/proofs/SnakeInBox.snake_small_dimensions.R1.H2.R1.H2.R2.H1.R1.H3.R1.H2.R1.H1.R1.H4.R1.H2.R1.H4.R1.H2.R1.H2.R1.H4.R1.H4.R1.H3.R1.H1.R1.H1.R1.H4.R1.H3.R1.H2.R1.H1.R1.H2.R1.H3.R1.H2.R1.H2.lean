import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s19892 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 806234503990509600) (lf 286739) (lf 286739)) (lf 16040468655) (lf 17114603739) (lf 3211569)) (node (node (lf 3557007385) (lf 129754385612908) (lf 3557007385) (lf 3557007385)) (lf 3825541145) (lf 136355549839528) (lf 3178861)) (node (node (lf 103914654638221) (lf 6936768483318561112078) (lf 103914654638221) (lf 103914654638221)) (lf 1581121) (lf 8121131061) (lf 131956428898400)) (node (node (lf 55528894308389) (lf 8707655926492527198244) (lf 55528894308389) (lf 55528894308389)) (lf 184723389923400) (lf 17114816703) (lf 1117024661869101120))) (node (node (node (lf 17717067800) (lf 1071944679626792992) (lf 17717067800) (lf 17717067800)) (lf 106114751783057) (lf 1843421) (lf 3326269)) (node (node (lf 204823) (lf 8117261023746805940236) (lf 204823) (lf 204823)) (lf 12819341499) (lf 68726792429613) (lf 3375481)) (node (node (lf 88521357615255) (lf 8117288053041151606810) (lf 88521357615255) (lf 88521357615255)) (lf 106115288670369) (lf 974935) (lf 810733698323677212)) (node (node (lf 3154436131) (lf 8117414165925346115632) (lf 3154436131) (lf 3154436131)) (lf 16443482325) (lf 3195139) (lf 806222408020246540))) (node (node (node (lf 112160656171140) (lf 98418102501424) (lf 112160656171140) (lf 112160656171140)) (lf 1482805) (lf 1603345246266892324) (lf 3342667)) (node (node (lf 837756402579759250) (lf 6936768482219049484300) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 13503516619794991923246) (lf 837753103238774808)) (node (node (lf 53330676293657) (lf 1062934181703188506) (lf 53330676293657) (lf 53330676293657)) (lf 179227241136206) (lf 16980599019) (lf 1080966176425066536)) (node (node (lf 101716705222821) (lf 103362683600956) (lf 101716705222821) (lf 101716705222821)) (lf 123159665344664) (lf 3162383) (lf 846775145632071692))) (node (node (node (lf 96766755192972) (lf 1071960077420576828) (lf 96766755192972) (lf 96766755192972)) (lf 1515671) (lf 1892455) (lf 3244381)) (node (node (lf 2214830093) (lf 6051225688587089690638) (lf 2214830093) (lf 2214830093)) (lf 1135012671898681500) (lf 132507124990128) (lf 105562780467244)) (node (node (lf 8265006124671624741008) (lf 846764696245076000) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1679501) (lf 139105067180221) (lf 1135009369000722476)) (node (lf 59926672416781) (lf 14698569883) (lf 3326235) (lf 78073312182286)))) (node (node (node (node (lf 1335429) (lf 806241101060374560) (lf 1335429) (lf 1335429)) (lf 12819226767) (lf 1008926177661403294) (lf 3522869)) (node (node (lf 1243039680132513810) (lf 6493893502061884063756) (lf 1243039680132513810) (lf 1243039680132513810)) (lf 12416622761) (lf 8255283307) (lf 3309933)) (node (node (lf 846764701413228684) (lf 8781442890692871716878) (lf 846764701413228684) (lf 846764701413228684)) (lf 70922862567457) (lf 16980582645) (lf 7084252369413516525592)) (node (node (lf 10773348927599370608674) (lf 8117414159328276348964) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 6107619411) (lf 70927023841377) (lf 131956428505160))) (node (node (node (lf 106507) (lf 792723702357032996) (lf 106507) (lf 106507)) (lf 1080961229026295952) (lf 6913040483) (lf 3440961)) (node (node (lf 12416458905) (lf 720652911562194956) (lf 12416458905) (lf 12416458905)) (lf 16845856923) (lf 13429788191944845590572) (lf 3187075)) (node (node (lf 10805829783) (lf 8117306067439661121562) (lf 10805829783) (lf 10805829783)) (lf 869299194305052832) (lf 2023639) (lf 7822230220953321111580)) (node (node (lf 15503515811) (lf 990888681219424304) (lf 15503515811) (lf 15503515811)) (lf 1540295949585891350) (lf 3383707) (lf 720652909616037900))) (node (node (node (lf 9961593105864873598986) (lf 1062947930162167856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 134702859460773) (lf 130307497681061) (lf 3293521)) (node (node (lf 981886983952621714) (lf 8781442889593360089100) (lf 981886983952621714) (lf 981886983952621714)) (lf 95509714830349899516968988) (lf 140203907735727) (lf 85771571003420)) (node (node (lf 10625756967207516209176) (lf 6493992592248802672672) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 647179) (lf 17114816731) (lf 1135039058768003112)) (node (node (lf 828759099802173604) (lf 1071960073998024764) (lf 828759099802173604) (lf 828759099802173604)) (lf 6241869907) (lf 3293455) (lf 990890333708189708))) (node (node (node (lf 1204243) (lf 129754385449040) (lf 1204243) (lf 1204243)) (lf 1466519) (lf 1108016365720846502) (lf 3318163)) (node (node (lf 51129505521677) (lf 6493974567954688507918) (lf 51129505521677) (lf 51129505521677)) (lf 8523358271) (lf 2056437) (lf 138548129792044)) (node (node (lf 1351843) (lf 846764699466301472) (lf 1351843) (lf 1351843)) (lf 1695823) (lf 139104664395965) (lf 7084387492795500675124)) (node (lf 59927477723149) (lf 68725718605909) (lf 3244321) (lf 720660606197432346)))) (node (node (node (node (lf 89070240841860) (lf 98417028759584) (lf 89070240841860) (lf 89070240841860)) (lf 1450033) (lf 1144034166482518174) (lf 3522871)) (node (node (lf 5838675991) (lf 8707502790911056789516) (lf 5838675991) (lf 5838675991)) (lf 12953526425) (lf 16846266603) (lf 3482023)) (node (node (lf 990895282651873420) (lf 990869989521752078) (lf 990895282651873420) (lf 990895282651873420)) (lf 96718788228421268288241696) (lf 16980549845) (lf 810731499300421656)) (node (node (lf 1026919682362613922) (lf 990882084149657636) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 981902380739747986) (lf 70927023611969) (lf 1144046261780856928))) (node (node (node (lf 147336437276682) (lf 990890335318802468) (lf 147336437276682) (lf 147336437276682)) (lf 434227) (lf 15504023779) (lf 3211591)) (node (node (lf 32437673631771) (lf 720652914783420428) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026797) (lf 1080994218402152652) (lf 3359103)) (node (node (lf 10671579287) (lf 8707655920994969059354) (lf 10671579287) (lf 10671579287)) (lf 15302557900) (lf 2040053) (lf 9298023790048298139676)) (node (node (lf 1384489) (lf 8707854091473201627184) (lf 1384489) (lf 1384489)) (lf 16711868629) (lf 3260681) (lf 738667308125552652))) (node (node (node (lf 927837190414786694) (lf 135801498239024) (lf 927837190414786694) (lf 927837190414786694)) (lf 1098979476296319140) (lf 15906676901) (lf 3359063)) (node (node (lf 33537319477275) (lf 8707709956493916209164) (lf 33537319477275) (lf 33537319477275)) (lf 103916399665309) (lf 9372026984762366017710) (lf 1026906486611935260)) (node (node (lf 123705863954577) (lf 8707601881097975398432) (lf 123705863954577) (lf 123705863954577)) (lf 1794253) (lf 70926889492573) (lf 864790088797028396)) (node (node (lf 15704998062) (lf 1071986461069115472) (lf 15704998062) (lf 15704998062)) (lf 12765696388745191374874) (lf 3227925) (lf 806229005224329230))) (node (node (node (lf 1812127763) (lf 135805658841168) (lf 1812127763) (lf 1812127763)) (lf 1368215) (lf 16175112361) (lf 3424613)) (node (node (lf 6241624093) (lf 8707583856803861233678) (lf 6241624093) (lf 6241624093)) (lf 8523341855) (lf 2023635) (lf 1008905282241953844)) (node (node (lf 1351717) (lf 87969520812064) (lf 1351717) (lf 1351717)) (lf 909391) (lf 1139548161054572732) (lf 9298023803242437673012)) (node (lf 61026184060943) (lf 12839492374438441811996) (lf 3195173) (lf 806241100657721370)))) (node (node (node (node (lf 10134610055) (lf 1062937480237834272) (lf 10134610055) (lf 10134610055)) (lf 1369121227842879528) (lf 70925010313249) (lf 3178813)) (node (node (lf 10671546515) (lf 6051225687487578062860) (lf 10671546515) (lf 10671546515)) (lf 9150449853405299277976) (lf 1958123) (lf 3473779)) (node (node (lf 17044242358287) (lf 6051252716781923729434) (lf 17044242358287) (lf 17044242358287)) (lf 106115691421857) (lf 16443416757) (lf 7084306414808068325404)) (node (node (lf 1026919682362613892) (lf 8707854084876131860516) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14832804051) (lf 70926620958785) (lf 1135043461646352504))) (node (node (node (lf 85771571798148) (lf 98417297588260) (lf 85771571798148) (lf 85771571798148)) (lf 1482931) (lf 59930162520101) (lf 3162443)) (node (node (lf 85232590957989897477251082) (lf 8117306059743079727116) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 68723570860077) (lf 1957999) (lf 3309953)) (node (node (lf 12819095695) (lf 8117414153830718210074) (lf 12819095695) (lf 12819095695)) (lf 125358554316932) (lf 8389615675) (lf 1135039057962696732)) (node (node (lf 10920724719606218145828) (lf 1071953476928258096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16711950549) (lf 3244301) (lf 792710503654096908))) (node (node (node (lf 97316511015053) (lf 135802303152188) (lf 97316511015053) (lf 97316511015053)) (lf 93696104730989123072213014) (lf 16443613413) (lf 3539287)) (node (node (lf 6241361947) (lf 1071933684510752780) (lf 6241361947) (lf 6241361947)) (lf 139100905971869) (lf 9372022478413690945710) (lf 1144000076923781148)) (node (node (lf 123705863938193) (lf 8117360113933724549152) (lf 123705863938193) (lf 123705863938193)) (lf 1925339) (lf 68726792364093) (lf 131953475354668)) (node (lf 26941055082509) (lf 14832853147) (lf 3162395) (lf 1112485874513608718))) (node (node (node (lf 945853788618670227) (lf 16576938064) (lf 945853788618670227) (lf 945853788618670227)) (lf 8120639541) (lf 1117024664420122792) (lf 3457383)) (node (node (lf 121506840682651) (lf 738668409583337486) (lf 121506840682651) (lf 121506840682651)) (lf 12819325087) (lf 1859795) (lf 1135012668878323776)) (node (node (lf 29140078338083) (lf 1062937481580478496) (lf 29140078338083) (lf 29140078338083)) (lf 1695887) (lf 2089087) (lf 1080981571198697536)) (node (lf 11142328850567594819598) (lf 9298167940976811344028) (lf 3326245) (lf 990890334647713818))))) (node (node (node (node (node (lf 141839281831946) (lf 738678307805233184) (lf 141839281831946) (lf 141839281831946)) (lf 105015240155279) (lf 17114603727) (lf 3309873)) (node (node (lf 1243022086335823890) (lf 130853897240686) (lf 1243022086335823890) (lf 1243022086335823890)) (lf 8120639529) (lf 1925227) (lf 3195245)) (node (node (lf 121506840682637) (lf 792711605111881742) (lf 121506840682637) (lf 121506840682637)) (lf 70922862583841) (lf 8389566565) (lf 131956697333860)) (node (node (lf 55528894341157) (lf 8781442902787499622436) (lf 55528894341157) (lf 55528894341157)) (lf 184724396580942) (lf 17114718399) (lf 1135039060378615872))) (node (node (node (lf 17717329944) (lf 1071944680231256096) (lf 17717329944) (lf 17717329944)) (lf 132504104607919) (lf 15101304993) (lf 3350935)) (node (node (lf 270361) (lf 6051252709085342334988) (lf 270361) (lf 270361)) (lf 12685107355) (lf 1639378441399517284) (lf 3408249)) (node (node (lf 88521357615247) (lf 8707583863400931000346) (lf 88521357615247) (lf 88521357615247)) (lf 7121298999747529801888) (lf 2040055) (lf 864776894657429532)) (node (node (lf 6912532515) (lf 8707709976285125509168) (lf 6912532515) (lf 6912532515)) (lf 2007253) (lf 3227907) (lf 1112467182681440268))) (node (node (node (lf 1171471) (lf 135801497845808) (lf 1171471) (lf 1171471)) (lf 4094074917) (lf 15906676963) (lf 3178833)) (node (node (lf 981871590655615122) (lf 792710505600253964) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810925) (lf 13503584176538449985582) (lf 1008889889079164952)) (node (node (lf 10625612834976808796184) (lf 1071941381092147226) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 663625) (lf 16980599003) (lf 1080969474959999016)) (node (node (lf 11879653541) (lf 8707854098070271393852) (lf 11879653541) (lf 11879653541)) (lf 1117015867253227672) (lf 3211535) (lf 98415686582284))) (node (node (node (lf 792721505079378060) (lf 120958292295760) (lf 792721505079378060) (lf 792721505079378060)) (lf 2023609) (lf 13208400242012121219110) (lf 3277149)) (node (node (lf 4093911069) (lf 6493947546356924235790) (lf 4093911069) (lf 4093911069)) (lf 4362592315) (lf 958563) (lf 9664266284)) (node (node (lf 8265006124671490523280) (lf 8117414157129253093408) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 15906611405) (lf 139105067049149) (lf 131954280759340)) (node (lf 33538124849165) (lf 16846119067) (lf 3440927) (lf 135799216144398)))) (node (node (node (node (lf 1204359) (lf 792721503333777440) (lf 1204359) (lf 1204359)) (lf 16040452239) (lf 1144037465285902494) (lf 3359031)) (node (node (lf 1243039680132513816) (lf 6936615359831718608908) (lf 1243039680132513816) (lf 1243039680132513816)) (lf 12416622745) (lf 13355992209000642732130) (lf 3342701)) (node (node (lf 990879889489084556) (lf 792711608333107214) (lf 990879889489084556) (lf 990879889489084556)) (lf 70922862534705) (lf 16712114405) (lf 7822122132363240767512)) (node (node (lf 10773348927599370633253) (lf 8707709969688055742500) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 6107586579) (lf 70927023841345) (lf 9150612004428334268512))) (node (node (node (lf 122891) (lf 846775147242684452) (lf 122891) (lf 122891)) (lf 1080969475564880016) (lf 6778806307) (lf 3522881)) (node (node (lf 101165808427158) (lf 8117288045344570212364) (lf 101165808427158) (lf 101165808427158)) (lf 9224227824150620029082) (lf 1639378441399468076) (lf 3219847)) (node (node (lf 105014166282383) (lf 6936768489915630878746) (lf 105014166282383) (lf 105014166282383)) (lf 869299194036617376) (lf 2039929) (lf 1080962877084827676)) (node (node (lf 11745419399) (lf 1062946276331094064) (lf 11745419399) (lf 11745419399)) (lf 1761491) (lf 3178761) (lf 806232303625043980))) (node (node (node (lf 96216999387271) (lf 1112518862144634928) (lf 96216999387271) (lf 96216999387271)) (lf 846777897163571364) (lf 15369789605) (lf 3342673)) (node (node (lf 1286173) (lf 792710508821479436) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 140203773485287) (lf 810733704497758236)) (node (node (lf 88521357631633) (lf 6936714450018637217824) (lf 88521357631633) (lf 88521357631633)) (lf 876635) (lf 17114816699) (lf 1144046258022760488)) (node (node (lf 15772115119) (lf 1062970465587003472) (lf 15772115119) (lf 15772115119)) (lf 8255152219) (lf 3326223) (lf 1062947927746248716))) (node (node (node (lf 188435) (lf 129750358917200) (lf 188435) (lf 188435)) (lf 1564839) (lf 16175128805) (lf 3375457)) (node (node (lf 51131384602653) (lf 6936696425724523053070) (lf 51131384602653) (lf 51131384602653)) (lf 4228341807) (lf 2007267) (lf 810743600102408238)) (node (node (lf 15235063971) (lf 990879885126402080) (lf 15235063971) (lf 15235063971)) (lf 663631) (lf 139104127525053) (lf 8486340042399976734772)) (node (lf 1433647) (lf 12839366271999406669852) (lf 3277089) (lf 806232304564568090)))) (node (node (node (node (lf 11074117765) (lf 87968916832288) (lf 11074117765) (lf 11074117765)) (lf 26941189365801) (lf 1843297) (lf 3391803)) (node (node (lf 5838725143) (lf 8781289767206029213708) (lf 5838725143) (lf 5838725143)) (lf 16711688377) (lf 1941739) (lf 3359091)) (node (node (lf 990895282853224588) (lf 1062927584633421838) (lf 990895282853224588) (lf 990895282853224588)) (lf 96718788228421268288176160) (lf 16980549813) (lf 1134990677302935576)) (node (node (lf 1026913085091496068) (lf 1062939679261327396) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1744981) (lf 70926889590881) (lf 9298276031209849946212))) (node (node (node (lf 147337511018506) (lf 1112510065246175268) (lf 147337511018506) (lf 147337511018506)) (lf 483379) (lf 15772459235) (lf 3227975)) (node (node (lf 50029859659795) (lf 6493992581253686394892) (lf 50029859659795) (lf 50029859659795)) (lf 68723839311931) (lf 1135039063399416012) (lf 3383707)) (node (node (lf 10671579279) (lf 8781442897289941483546) (lf 10671579279) (lf 10671579279)) (lf 14228750468) (lf 2039993) (lf 1008892084880998428)) (node (node (lf 2751782949) (lf 8781641067768174051376) (lf 2751782949) (lf 2751782949)) (lf 14430150809) (lf 3326217) (lf 806234502648332300))) (node (node (node (lf 927837191354318991) (lf 103359462211635) (lf 927837191354318991) (lf 927837191354318991)) (lf 1098981675319574692) (lf 2007269) (lf 3424599)) (node (node (lf 51129505521691) (lf 846753704350023692) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021045) (lf 8855513644349823500462) (lf 131951865495580)) (node (node (lf 123708011454623) (lf 8781388857392947822624) (lf 123708011454623) (lf 123708011454623)) (lf 1925325) (lf 70926889492541) (lf 98960878764076)) (node (node (lf 15704998050) (lf 129750962896976) (lf 15704998050) (lf 15704998050)) (lf 1810651) (lf 3277077) (lf 806232303759261710))) (node (node (node (lf 10403111059) (lf 8590590003) (lf 10403111059) (lf 10403111059)) (lf 9076653869361316282518) (lf 16711983273) (lf 3539301)) (node (node (lf 51131384569869) (lf 8781370833098833657870) (lf 51131384569869) (lf 51131384569869)) (lf 12953575599) (lf 2056419) (lf 864793392700719162)) (node (node (lf 24741763391523) (lf 8707854082677108604960) (lf 24741763391523) (lf 24741763391523)) (lf 647183) (lf 1139548160517701820) (lf 1008905279020531764)) (node (lf 61026049777679) (lf 139103053717661) (lf 3227941) (lf 1112485875318915098)))) (node (node (node (node (lf 11208351879) (lf 1062947929088426016) (lf 11208351879) (lf 11208351879)) (lf 1369129474381430828) (lf 70925010214945) (lf 3244349)) (node (node (lf 14429642899) (lf 6493947545257412608012) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 1925347) (lf 3506547)) (node (node (lf 34636696870927) (lf 6493974574551758274586) (lf 34636696870927) (lf 34636696870927)) (lf 106115557171377) (lf 991351) (lf 8264898035527627112476)) (node (node (lf 2751782947) (lf 8781713118765142343716) (lf 2751782947) (lf 2751782947)) (lf 1745107) (lf 14167680482238421467200) (lf 1144050660901109880))) (node (node (node (lf 918820095555379332) (lf 135800692932644) (lf 918820095555379332) (lf 918820095555379332)) (lf 1532083) (lf 64328745918501) (lf 3195211)) (node (node (lf 85232590957988797898440714) (lf 8707601870102859120652) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35738221977645) (lf 61030076833839) (lf 702645114417414168)) (node (node (lf 7010483411371519295630) (lf 8707709964190497603610) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 6912925769) (lf 8523833403) (lf 1080956280149180446)) (node (node (lf 97318121824421) (lf 990895278289190972) (lf 97318121824421) (lf 97318121824421)) (lf 15101239449) (lf 3260685) (lf 806241099718197260))) (node (node (node (lf 97317584773263) (lf 990895284127760444) (lf 97317584773263) (lf 97317584773263)) (lf 1515699) (lf 134706081079461) (lf 3539291)) (node (node (lf 33537051025421) (lf 76974404534284) (lf 33537051025421) (lf 33537051025421)) (lf 864795044787683484) (lf 16175194349) (lf 92368640770088)) (node (node (lf 8264866511433774596240) (lf 8707655924293503942688) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 128657491869900) (lf 114852675792889672658419772) (lf 1135006070465789996)) (node (lf 59926672416805) (lf 1794259) (lf 3195163) (lf 846775145766289422))) (node (node (node (lf 1946361875) (lf 1062970470351863900) (lf 1946361875) (lf 1946361875)) (lf 4362543145) (lf 131956832239784) (lf 3506535)) (node (node (lf 103914386186381) (lf 8117306060842591354894) (lf 103914386186381) (lf 103914386186381)) (lf 17114325179) (lf 1728691) (lf 116557896908872)) (node (node (lf 55528894275619) (lf 6936768495413189017636) (lf 55528894275619) (lf 55528894275619)) (lf 16040714383) (lf 14093889002893577470014) (lf 1080987068756918336)) (node (lf 11879702695) (lf 9298167940976811278492) (lf 3375401) (lf 1112510064575086618))))) (node (node (node (node (node (lf 1106053) (lf 1112479278651703328) (lf 1106053) (lf 1106053)) (lf 131403519221903) (lf 14430101663) (lf 3326257)) (node (node (lf 1243039678521868306) (lf 5903597691702104670220) (lf 1243039678521868306) (lf 1243039678521868306)) (lf 8120639513) (lf 7449976939) (lf 3244397)) (node (node (lf 121508719763613) (lf 8117360104038119899150) (lf 121508719763613) (lf 121508719763613)) (lf 35738221944865) (lf 7852564565) (lf 139654084034686)) (node (node (lf 10773132750418941878306) (lf 792723702961012772) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 184724396580936) (lf 1148555360443678910) (lf 1144046259633373248))) (node (node (node (lf 17717329960) (lf 792723697793630244) (lf 17717329960) (lf 17717329960)) (lf 132503030849681) (lf 1843361) (lf 3375425)) (node (node (lf 466969) (lf 6493974566855176880140) (lf 466969) (lf 466969)) (lf 16845873339) (lf 1639370194860933164) (lf 3424633)) (node (node (lf 10805829787) (lf 6493992588950267789338) (lf 10805829787) (lf 10805829787)) (lf 869299194305118384) (lf 2089207) (lf 954848888547016732)) (node (node (lf 6912598055) (lf 8781496952580097933360) (lf 6912598055) (lf 6912598055)) (lf 16443482325) (lf 3326211) (lf 806229005090111500))) (node (node (node (lf 1216014782356905994) (lf 990890336124108848) (lf 1216014782356905994) (lf 1216014782356905994)) (lf 93091568025198314593337380) (lf 1876195) (lf 3211601)) (node (node (lf 981886983952629915) (lf 8117360102938608271372) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 140203907735787) (lf 711654512695427100)) (node (node (lf 10625756950164884652056) (lf 84670985928730) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 745551) (lf 16980598971) (lf 1080987067146305576)) (node (node (lf 12416524453) (lf 990895280705208380) (lf 12416524453) (lf 12416524453)) (lf 136354475966616) (lf 3244303) (lf 76973800554508))) (node (node (node (lf 96767761850510) (lf 135804450734160) (lf 96767761850510) (lf 96767761850510)) (lf 1564851) (lf 16040911075) (lf 3293533)) (node (node (lf 6241394717) (lf 693632413309550606) (lf 6241394717) (lf 6241394717)) (lf 4362592303) (lf 811091) (lf 16107307052)) (node (node (lf 1335331) (lf 8707709967489032486944) (lf 1335331) (lf 1335331)) (lf 14832738445) (lf 139104664527069) (lf 1135012667535654956)) (node (lf 59927477723173) (lf 1810525) (lf 3178785) (lf 1062947927880466446)))) (node (node (node (node (lf 1335431) (lf 1112485875721568288) (lf 1335431) (lf 1335431)) (lf 131404458745999) (lf 1144037465285836958) (lf 3408183)) (node (node (lf 1677910035) (lf 639588118269378572) (lf 1677910035) (lf 1677910035)) (lf 16711622837) (lf 16040960235) (lf 3285391)) (node (node (lf 990895282853224602) (lf 846754800640425998) (lf 990895282853224602) (lf 990895282853224602)) (lf 70922862469153) (lf 16712114357) (lf 8264843990133075312664)) (node (node (lf 125906229469349) (lf 8781496945983028166692) (lf 125906229469349) (lf 125906229469349)) (lf 14698586323) (lf 70927023808609) (lf 1117024664016584800))) (node (node (node (lf 221195) (lf 98417297195044) (lf 221195) (lf 221195)) (lf 8855301943827497287824) (lf 7181492323) (lf 3547567)) (node (node (lf 1269787) (lf 8707583855704349605900) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 10805829775) (lf 792718202181648410) (lf 10805829775) (lf 10805829775)) (lf 869298094524989600) (lf 13872528070710259515448) (lf 9297969746852769595420)) (node (node (lf 15503581351) (lf 1071953475720052784) (lf 15503581351) (lf 15503581351)) (lf 1761431) (lf 3211529) (lf 720652914179440652))) (node (node (node (lf 783713206245908614) (lf 1071955129416925232) (lf 783713206245908614) (lf 783713206245908614)) (lf 9002857885867424759972) (lf 16443613413) (lf 3375445)) (node (node (lf 2214830107) (lf 846753701128798220) (lf 2214830107) (lf 2214830107)) (lf 106115557187741) (lf 140203773485231) (lf 864776900026302492)) (node (node (lf 88521357598865) (lf 738678305187987488) (lf 88521357598865) (lf 88521357598865)) (lf 1486246157188972554) (lf 16846119099) (lf 810743593928343596)) (node (node (lf 12483674274) (lf 1071977664975962192) (lf 12483674274) (lf 12483674274)) (lf 6241869851) (lf 3178773) (lf 1071955127001006092))) (node (node (node (lf 221203) (lf 135805524607056) (lf 221203) (lf 221203)) (lf 1564823) (lf 16711999717) (lf 3440993)) (node (node (lf 4093878285) (lf 720654011073822734) (lf 4093878285) (lf 4093878285)) (lf 8523341883) (lf 2007219) (lf 864790094165835828)) (node (node (lf 1368227) (lf 1062937480238071840) (lf 1368227) (lf 1368227)) (lf 7449747535) (lf 1139548161054703836) (lf 9297996781644673400884)) (node (lf 26941189316623) (lf 12839492374438441861148) (lf 3457315) (lf 720660610760835098)))) (node (node (node (node (lf 1155205) (lf 135800424103968) (lf 1155205) (lf 1155205)) (lf 35737416622121) (lf 70925010313297) (lf 3440955)) (node (node (lf 10671562903) (lf 639588121490604044) (lf 10671562903) (lf 10671562903)) (lf 12416524441) (lf 16040943843) (lf 3391859)) (node (node (lf 1302559) (lf 1071934784022380558) (lf 1302559) (lf 1302559)) (lf 96718788228421268019740704) (lf 16443547861) (lf 1080969473886257176)) (node (node (lf 8412526037914533249156) (lf 1071946878650286116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6241820755) (lf 70926889590849) (lf 9372063007504822370404))) (node (node (node (lf 1206988891270258698) (lf 1062947929356861476) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 417827) (lf 1053968771944571042) (lf 3293511)) (node (node (lf 85231410240267290920763402) (lf 6936714439023520940044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064504365) (lf 1135037413930598604) (lf 3473791)) (node (node (lf 12819095707) (lf 792718205402873882) (lf 12819095707) (lf 12819095707)) (lf 15302492292) (lf 8523849851) (lf 1134992876326420508)) (node (node (lf 3288670245) (lf 990888683635441712) (lf 3288670245) (lf 3288670245)) (lf 16711950551) (lf 3178765) (lf 738667312688955404))) (node (node (node (lf 927837191354310790) (lf 103366106153020) (lf 927837191354310790) (lf 927837191354310790)) (lf 516153) (lf 16443547813) (lf 3473751)) (node (node (lf 1946378253) (lf 990868890010124300) (lf 1946378253) (lf 1946378253)) (lf 139100906021021) (lf 9372026984762365821102) (lf 1116978479159509020)) (node (node (lf 88521223381137) (lf 6936768493214165762080) (lf 88521223381137) (lf 88521223381137)) (lf 1794255) (lf 70926889361469) (lf 963869282075574316)) (node (node (lf 128655344124066) (lf 130850474541136) (lf 128655344124066) (lf 128655344124066)) (lf 14832853203) (lf 3293461) (lf 806234502782550030))) (node (node (node (lf 14161207443) (lf 12013535312) (lf 14161207443) (lf 14161207443)) (lf 4362543157) (lf 16712081577) (lf 3408231)) (node (node (lf 88521223397517) (lf 6493992582353198022670) (lf 88521223397517) (lf 88521223397517)) (lf 12953575583) (lf 2056403) (lf 1008908580776837178)) (node (node (lf 29139809902627) (lf 990879887542419488) (lf 29139809902627) (lf 29139809902627)) (lf 7449731087) (lf 9335178535360133824700) (lf 9298023806540972556346)) (node (lf 61027123585039) (lf 9298167940976811344076) (lf 3260709) (lf 98416626106394)))) (node (node (node (node (lf 91269532598407) (lf 1062937480976498720) (lf 91269532598407) (lf 91269532598407)) (lf 1369129474381414440) (lf 1585320401323032608) (lf 3277117)) (node (node (lf 10671546503) (lf 6936669403027247153164) (lf 10671546503) (lf 10671546503)) (lf 11585104751533025091634) (lf 2056427) (lf 3539315)) (node (node (lf 10551816850933027127318) (lf 6936696432321592819738) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 106115557171361) (lf 1040503) (lf 1080956280014962716)) (node (node (lf 3154452519) (lf 1062939680603734052) (lf 3154452519) (lf 3154452519)) (lf 14832804051) (lf 14167680482238421270592) (lf 1144052859924365436))) (node (node (node (lf 112159850864772) (lf 846775148047990832) (lf 112159850864772) (lf 112159850864772)) (lf 1466531) (lf 1603340847750594596) (lf 3244363)) (node (node (lf 120409073885339) (lf 8781388846397831544844) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311925) (lf 69826438291503) (lf 83572547747864)) (node (node (lf 1318945) (lf 846761400931418138) (lf 1318945) (lf 1318945)) (lf 179226167328840) (lf 8255266875) (lf 131952669982760)) (node (node (lf 11342766245) (lf 1062952873400860732) (lf 11342766245) (lf 11342766245)) (lf 16711852185) (lf 3293453) (lf 792710508217499660))) (node (node (node (lf 97317584773261) (lf 1112510066856788028) (lf 97317584773261) (lf 97317584773261)) (lf 1564857) (lf 15906676901) (lf 3178845)) (node (node (lf 51129237069837) (lf 8707854071681992327180) (lf 51129237069837) (lf 51129237069837)) (lf 1135012671898730676) (lf 16175194289) (lf 810740301567524904)) (node (node (lf 8265006124671624773784) (lf 8781442900588476366880) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1810637) (lf 114852675792889672658288700) (lf 1144013269854748716)) (node (lf 33538393350157) (lf 2056411) (lf 3244315) (lf 78070694699022))) (node (node (node (lf 5704458259) (lf 120958292590684) (lf 5704458259) (lf 5704458259)) (lf 4362543129) (lf 136354878750888) (lf 3539303)) (node (node (lf 121506572230797) (lf 8707601871202370748430) (lf 121506572230797) (lf 121506572230797)) (lf 12819226783) (lf 9224480056518695862450) (lf 16107307080)) (node (node (lf 29140078370853) (lf 792723699739787300) (lf 29140078370853) (lf 29140078370853)) (lf 1513262256791076936) (lf 14093884496544902529086) (lf 1080989267780206656)) (node (lf 12819243183) (lf 9298154428528259072156) (lf 3424553) (lf 1062947928685772826))))) (node (node (node (node (node (lf 1204357) (lf 792721498770374688) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 1144037465285902542) (lf 3391797)) (node (node (lf 1243039680132481042) (lf 6051171644292049518604) (lf 1243039680132481042) (lf 1243039680132481042)) (lf 12953526453) (lf 7315742819) (lf 3260781)) (node (node (lf 121508719730829) (lf 8707655914397899292686) (lf 121508719730829) (lf 121508719730829)) (lf 70922862567473) (lf 7852564533) (lf 702645107706527768)) (node (node (lf 10773348923201055662114) (lf 846766895268331556) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 5839167571) (lf 70927023841401) (lf 1026943867054456904))) (node (node (node (lf 145140367032344) (lf 806241101328810020) (lf 145140367032344) (lf 145140367032344)) (lf 1080969475564880040) (lf 15101304993) (lf 3408193)) (node (node (lf 10805780631) (lf 6936696424625011425292) (lf 10805780631) (lf 10805780631)) (lf 12819325083) (lf 1639378441399517228) (lf 3449251)) (node (node (lf 88521357582479) (lf 738675006653104154) (lf 88521357582479) (lf 88521357582479)) (lf 869299194305118368) (lf 2023655) (lf 7084360458003596869660)) (node (node (lf 11745435815) (lf 846773495559323696) (lf 11745435815) (lf 11745435815)) (lf 1761367) (lf 3547567) (lf 1112473779751305228))) (node (node (node (lf 1216014783430647818) (lf 1112510066051481648) (lf 1216014783430647818) (lf 1216014783430647818)) (lf 103916265447589) (lf 15369789605) (lf 3244369)) (node (node (lf 981886983818403986) (lf 8707655913298387664908) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714816837451367415836) (lf 140203907735759) (lf 756690508969213980)) (node (node (lf 10625756967207516225564) (lf 8707854079378573721626) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 876623) (lf 17114816747) (lf 1117024660258488360)) (node (node (lf 12416589993) (lf 1062952874743267388) (lf 12416589993) (lf 12416589993)) (lf 1794139) (lf 3260687) (lf 135799081926668))) (node (node (node (lf 96767761850508) (lf 129749620490291) (lf 96767761850508) (lf 96767761850508)) (lf 1466535) (lf 16040911015) (lf 3342685)) (node (node (lf 33537319477261) (lf 6051252710184853962766) (lf 33537319477261) (lf 33537319477261)) (lf 4362592287) (lf 111830139851395718072385586) (lf 136349106503724)) (node (node (lf 10699552943005363372067) (lf 8781496943784004911136) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 15906480269) (lf 139104664527037) (lf 1144019866924613676)) (node (lf 59926403915789) (lf 53332555817045) (lf 3211553) (lf 1071955127135223822)))) (node (node (node (node (lf 1335443) (lf 846764694902824992) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 1144037465017401502) (lf 3424567)) (node (node (lf 2080579607) (lf 8117206980551277395980) (lf 2080579607) (lf 2080579607)) (lf 12953526441) (lf 15906726115) (lf 3309935)) (node (node (lf 8117414157133615939724) (lf 846754803861651470) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 96718788228421268288241712) (lf 16980549861) (lf 9297861658262689251352)) (node (node (lf 810740302977712260) (lf 846766898489557028) (lf 810740302977712260) (lf 810740302977712260)) (lf 14430134419) (lf 70927023808577) (lf 1135039062526099552))) (node (node (node (lf 1155085) (lf 135800692539428) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 6913024035) (lf 3162439)) (node (node (lf 17044376608787) (lf 8781370831999322030092) (lf 17044376608787) (lf 17044376608787)) (lf 35738222026805) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 12819112095) (lf 8117360110635189665818) (lf 12819112095) (lf 12819112095)) (lf 15369674957) (lf 1693419988264583224) (lf 864776895194464284)) (node (node (lf 15503515783) (lf 96765613834288) (lf 15503515783) (lf 15503515783)) (lf 15101255893) (lf 3227913) (lf 1112477078286237708))) (node (node (node (lf 927828394321764486) (lf 98418102894640) (lf 927828394321764486) (lf 927828394321764486)) (lf 1098981675520925874) (lf 1941733) (lf 3490133)) (node (node (lf 18143888236557) (lf 8117414146134136815628) (lf 18143888236557) (lf 18143888236557)) (lf 139101174472891) (lf 9372026984762366017742) (lf 85771571232796)) (node (node (lf 106113677910161) (lf 8117306070738196004896) (lf 106113677910161) (lf 106113677910161)) (lf 1695949) (lf 2072701) (lf 837768490630152236)) (node (node (lf 15704899746) (lf 120954869743696) (lf 15704899746) (lf 15704899746)) (lf 6107586587) (lf 3195157) (lf 98415686975500))) (node (node (node (lf 679955) (lf 130853897093200) (lf 679955) (lf 679955)) (lf 2023615) (lf 15504023721) (lf 3514795)) (node (node (lf 6241361933) (lf 8117288046444081840142) (lf 6241361933) (lf 6241361933)) (lf 4228243487) (lf 2056439) (lf 98965710766132)) (node (node (lf 1859747) (lf 1071944679627030560) (lf 1859747) (lf 1859747)) (lf 5436465167) (lf 1139548161054703804) (lf 8486367063997741006900)) (node (lf 34637904994319) (lf 12839492372788973043740) (lf 3522851) (lf 1112477079225761818)))) (node (node (node (node (lf 1351813) (lf 990890335050367008) (lf 1351813) (lf 1351813)) (lf 35737416605737) (lf 53332555735073) (lf 3522875)) (node (node (lf 10268893319) (lf 5903651734897633214476) (lf 10268893319) (lf 10268893319)) (lf 16711622825) (lf 16846282987) (lf 3424627)) (node (node (lf 18144022454287) (lf 78073916162062) (lf 18144022454287) (lf 18144022454287)) (lf 96718788228420168508112928) (lf 16443547829) (lf 6641539521041959993372)) (node (node (lf 1026919682161262724) (lf 90168544067620) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1531287651155091538) (lf 70926889394241) (lf 9372081021903331885156))) (node (node (node (lf 1206988891270258698) (lf 1112518861339328548) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 417811) (lf 1876069) (lf 3342663)) (node (node (lf 85232590831888008332066826) (lf 738667310071709708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 68723570860085) (lf 1135039063399366860) (lf 3211649)) (node (node (lf 10671546511) (lf 846761397710192666) (lf 10671546511) (lf 10671546511)) (lf 15302557828) (lf 8389615707) (lf 1080987066340999196)) (node (node (lf 3825541157) (lf 1062946277673500720) (lf 3825541157) (lf 3825541157)) (lf 16711868569) (lf 3195149) (lf 1112479277309526028))) (node (node (node (lf 88520417992845) (lf 103362079621180) (lf 88520417992845) (lf 88520417992845)) (lf 466967) (lf 1876133) (lf 3490135)) (node (node (lf 4093878299) (lf 1062926485121794060) (lf 4093878299) (lf 4093878299)) (lf 139101174472861) (lf 9372026984762097385646) (lf 1134992877669023772)) (node (node (lf 106113677893777) (lf 792721500716531744) (lf 106113677893777) (lf 106113677893777)) (lf 1925327) (lf 68727329366109) (lf 1035926877187244076)) (node (lf 33538393350181) (lf 16846135515) (lf 3326229) (lf 1112479277443743758))) (node (node (node (lf 14161240211) (lf 8590909520) (lf 14161240211) (lf 14161240211)) (lf 3825639465) (lf 136355549855972) (lf 3424615)) (node (node (lf 103914654638235) (lf 6936714440123032567822) (lf 103914654638235) (lf 103914654638235)) (lf 12819325103) (lf 2056371) (lf 131954281414720)) (node (node (lf 55528088969251) (lf 8781713116566119088160) (lf 55528088969251) (lf 55528088969251)) (lf 1958095) (lf 1139544861982818492) (lf 131954280824896)) (node (lf 11142328850567662002214) (lf 8265136760400524181660) (lf 3309861) (lf 135800021450778)))) (node (node (node (node (lf 4899282969) (lf 1112518861070893088) (lf 4899282969) (lf 4899282969)) (lf 97318524493969) (lf 1585337444088807456) (lf 3309885)) (node (node (lf 1253401) (lf 693631313797922828) (lf 1253401) (lf 1253401)) (lf 11585104751532957909018) (lf 1941613) (lf 3252619)) (node (node (lf 10551816850382935736334) (lf 720660608143589402) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115557105825) (lf 974951) (lf 9297915703657241051164)) (node (node (lf 6912548903) (lf 846773492338098224) (lf 6912548903) (lf 6912548903)) (lf 1810645) (lf 3162371) (lf 98415686901772))) (node (node (node (lf 112160656195725) (lf 1112492473865175088) (lf 112160656195725) (lf 112160656195725)) (lf 1466515) (lf 1603345245797105700) (lf 3260747)) (node (node (lf 120409073901723) (lf 738667313292935180) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311917) (lf 13503584176538450182222) (lf 810731505474502680)) (node (node (lf 53330676293663) (lf 990876586591518746) (lf 53330676293663) (lf 53330676293663)) (lf 179227241070664) (lf 17114833147) (lf 1080962877890134056)) (node (node (lf 11879653543) (lf 1071960072789819452) (lf 11879653543) (lf 11879653543)) (lf 136354475983060) (lf 3326221) (lf 1112485874379390988))) (node (node (node (lf 87970662170764) (lf 1062952878165819452) (lf 87970662170764) (lf 87970662170764)) (lf 1515687) (lf 16443547813) (lf 3195229)) (node (node (lf 51131384569883) (lf 5903651735997144842254) (lf 51131384569883) (lf 51131384569883)) (lf 1135012671898730652) (lf 16175177905) (lf 98965710602284)) (node (node (lf 8265006124671624773776) (lf 792721503937757216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1941709) (lf 139105067180253) (lf 864793387331960876)) (node (lf 59927477755949) (lf 1794203) (lf 3277083) (lf 98415820800014))) (node (node (node (lf 5704687635) (lf 1071986465699643500) (lf 5704687635) (lf 5704687635)) (lf 8120705081) (lf 136355549855912) (lf 3441003)) (node (node (lf 121508719730843) (lf 8781388847497343172622) (lf 121508719730843) (lf 121508719730843)) (lf 17114325167) (lf 8121131109) (lf 138548129792072)) (node (node (lf 55528357437477) (lf 8117360116132747804708) (lf 55528357437477) (lf 55528357437477)) (lf 1513262256791076936) (lf 17114816751) (lf 1080990367291850816)) (node (lf 11879702671) (lf 9298167940976408625308) (lf 3440943) (lf 738678303241830432))))))
set_option maxRecDepth 524288 in
private def p19892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c346866307da106448b47c586d20c140ef837106d60d1c43987c506d628262a98559139d21ce1b4830503be0d1c4e68559094e1a0c34386ab0d1a180430e821b058a07ac14d8813957a01523e2c4a70d0e1a3430e87c48c33077c038837306d60d1c4b588ed0ab2129c34086870d521a342ec861d0c320454099891f01be289a30cc36b06e225bc1b988ed00e225ac1b480f10c321f16162876385361ade1058499156d18661b5859b860e25c2262c21106d2082c53d4071884201c20a1c0d1113d01c61b8837306d60da40a18071122a0f4c1b28a7e80e3050c03884c48a57075c53c8992898b0dac1b889d107a60d945674277858a02e44f0861880e30f4c0a182110652077c13b807085d70dc41b58a27128509de182836504221d8c56784e083f31034533876280e3077c0a1821106520dc41b58369068e25c44b78553060e129c34086830d0e1aa4355868d0bb2180435b861d03f20454099891f06d6204c10e821b01ae01c20fcc3d306ca10342bc859b0a560f4c206821d03620d6c26284cb0f0611e4287853e82870dcc1b583470286223448988ed122e07842a98a4714d9050e1b8837306d608441b483d314120c140fc886710d6235c0ee8a6d0b7a19a4301821b03d629ec08a8133028625020fcc30506e20dcc1b5834703be2a4408a813310e6154c25386810d061a1c34486a90d561a3433485d90c0218742de8a6d043a086c3e2889f01a201c60ce837106e60d241a282c5059208cc13b82eb016e01c40fc487391b621dc439814312892a460ef830504220dc41b58369068e29ec20681eb15a6154c25386830d562a42569c32913aa13243b14a09868e25b44b888a903be154c25386890cd216f407683490069050e068830506920d140ee8a6d0b7a16d42db86690d521aac30185d90bce086c10e80b70172050c0ce82eb00e20a040fcc259141207e2568cac309f92b3e1b48a7e959b10dc2524acb951a1912564c6830d56191255dc35d1575173e35585ce84db09b41914abb95760fd2563c5bb0bd6052255dc3a5073a2aea2e8c69f0ba1194e3538652958b05a40ca4ac389360d6a560c49d157f126c27e45e58146289c0a185d90d52179255ec00d039928de1e98a3695770d6c55cc497092a13f255bc1d5001a015255ac29b03a92ace0518ab180da020a29fc3d30a7e10324f5c9eb0d052abe14d81d2955b0f7c0624aab82de0752554c58308192a9e0098040954b027c0104a87950e129a551c16903992a860518020953f03d454f803a949b0d245264a9f86a2030a54ec30104352a6e00380c69533004c0b4818e952f0f7c0644a958d1a18722dfc6230b7d289e1a48345144d2a4e1cf83f694db0d2453645eb8d1a17aa548c60104352a1e1a48345150d2a3e24c81d0951b1aac32f4a8b89321352544c00d14e12a1e34086a90bb2289a542c0571507082c0294a8180ae29a4002804e94ff12641ad4a7d87a6103253dc06700a529e61058a778932174a53ac42306ca040c1e9840d07ee0fec2bf85110add29ce1b0801508ae0cd2538c2c5053629be24c81d494db039c01a4a6b87be030a534c36500ae040c01d4a67898a1382532c34714a5298e2948525082129861a8834f14bf14a4292840694bb04e417f805494b708140284a59806616d435485d901aa289a197c533078a0cbc23b4a57819e04ac0368a248bbf1a342ef4a5582d2064a529ca47006529462ac81e901e6293e2538a4d93be00d2525ca3b0cc9292611f823d0021291e4ef84a6948b082c0284a438cd2180a520c12d081128fe1b38040825700a40708030824f049c0958272947b00dc4ef84a4947719a4344440f802e0cda205c40f06aa102a263c35706b21022262c4c7098a0d6a51cc5c10d5216aa51bc42307f51906320834c946b00cc519c37f146316fc311864a945f00cc2dc8025145b1a7c2d74a2b8d561a0a359c26104ba04ea358c6b30d6128a6136832a944f01b405b4a25816e1abe4f085b48c5718ac31686ae944709b40554443888613f2503c08f140d28861cc84fc943f0bd419546a38a3609e435149e9837209644f485fa940f047412c8a070bc5182607888a08b4f169c30446a58d4e1a92129c23904a514fe29f856e85070a0c28d82310a0205f4351c52f048a181e30386a2943b036444b4a1b8d56179a349c5130ae119e634886788b5316a434984e68c0f1ab4303460b8b52182c12c45fd8d4e17f250cc4f704e5285e28b8250849b08e412642518472094214ec233053919463598650942b14fc2c24a138926174e0b481ce8aef1a342e9457387b2030a125c23904950cb62bb84e90ae50c56288857485cb0b9418a825913d21892194c32d04ba0ca24f3c34d006e279c31c4a118f021e642c5879a941f040c506c0150075282e1b380130079275e00a89d6941317fc503c6a70c1d281600a83610079280e147829502c128062db86ab0c0127fe10084d293fb16ec4fdc68d0cc50e361c684fc8bef19a42fb49f987b613f24fbc1f113e127d61ef835a93e715642544033805200ca4f8c02b008d27be1f484a88d2b1ab434a49ed8d5218ba4f5c6ab0b5927a6359860a93cf1aa42da49e58b6a278e35485c093c31aa42ec49df8d1219a42de49dd8b7217ce34f85f2870f0e1c1d449db85f6152c15549d986f601524ebc361066906fe0e381bf04e5) (ReplayFast.packedGroup 6 0xeac1a9849b093a13f400b83a3066529660148a58944b00a4065806d144a00da54ec1c303252a4e1ec8a1b884e17fa1ebc3d7143517fe1ae8a928b5f267c2d785ff12191a3e334868e94db111422984fc94b70d741cf83388bff17fc4668a6d137a17fc466805b14b529061bc83d308462902548c17501052a261bd820509a5296e1ae8029073e293c1988333130e10dc00281e7147a12144df837b14b52a1e01585ad0b8618c40118025008a011c19e809105de27a60ce89e8950715140e94a81805616b42e18023008a027c08a815a8b5f010c4de85af133e17fc4668a6d86ba032c213839f07ee0f6406a8936941f0cf401183a7013e109c1cf83c08b5f16bc4808a0f0bfe222a507c90d0c5f00a431749e9804a008c14089e88bff0d7402e8a0e83ef096430786a70bfe07da344c1690d2916ce31185b28c5f29b453345af8d120d74213839f06660054466834314ce190c32386a90d3e18bc2d7833d004629de1d3809f078129c607c857294db19142db803094cf0d0c1c0468986ba109c1cf83330662002421b86890a9e0f4c1fa4689805600c42de85b50cd21aa434485c10946011c24181eb039d293e1ae839f149b005c1994695893208040e7460d84b2139c34a860c833307141394191833200240c84a1b87aa13f20a1ca1b01ce050a50dc8a901b6247a308c2590c5a18422edc6ab0bb5282624d8aaa940309cc00d820700a9276e1f681490cbf286c32f4431890211fc21884688d070f7c099868292eb25d4453889d01a6233a4bac975019e03a449c497592c6037448e485d8b5a16de35585b690b7216c42e827290e70c342a886f88f8b005c19a47638146008a346c23b13b51a0e06186778016013a331c559094d0be6500821c84130824139426d852209b405542ab84760be415540df81be039c06880eb1141188610589d881bf188407980df112d188645580db124118762ac86f88c3310641f6460184760aaa2f2c20b0a5712640e743498aa615644ba41f9860a086a038c49d09f900d61b5803506d201c41b9890d025a0dc44df89bd03f22a1446641f986d6078453285d90a9e0dac1b48371137e216442a842307a62aea01ac07106e60dac01a891303f2049447280d706d60dcc09288e5022a077c1a3834912221564543434986d60dcc1a4812511ca04540ef834706ca040c51b854f150d0d260ef8347111a29342538553122d07e61b8837306d600d448a807106d207e4076888d14ea03c448841f986e60dac01a891303be0dc448a807106d20d1c0fc888d14ea24442ac84a70d061aac300836b06e60dc448a8917060e086c10e81eb036a29dc47c427782d2074a0fcc1df06920d1c13b8916806b01c4096836906d601c401a805715020dc40fc804f000a002c54f8a83139a037c4a141f980e204b4038803500ae0dc41b5836900a6082c0fc42c18d4e19da0fcc36900ae013c02981eb0032006c5408347068a27444378871139a077c2ac84a70d061a1c355868d0c02198c1f68413041209cc54e80a902c100d6038812d03f20dac01a82c1098b03b407888d485830b042f283d30a5613122f2c0ed11ad14ae2958369068e154c2538a650d161794302c6230c09180e0af815b05220c922f2c0cb0a56086c0f580550016030c06b889e898b03b446d42c185820c1c295862084ef154c527403580e2131413b836b03f214ac1b483490bca272c46b80350b7a19a4301861f043607ac02a800d0c3229c22f2c071098a09dc1b581f90a560da41a3861d0aa6179213bc36b03f214ac1b4834908460f4c531876310d2235c01a85bd0cd2180c30f821b03d60154006827714e11d8e1b5852b06d20d1c3b1861d894e1a0c34386ab0d1a180430e821b03d62a2402a476386d60da42a7855310ea2aea262c07103f20dac29584c5060e1794310c9d306d6299446d45e586d617942ac89d28bcb0dac4e7452b83be14aa262c30706d60da421183d314c6274c46d887514ca09de2a78aba83f30dac1b889d103be2364532855313a901c61b8837306d601c448689bd137e07e40ed8a79130d07e613b836b06e601c4486896106d2131407289bb03f204cc0668936898b0dac0388373121a13140998937022a25844e0830d0bc9131613b836b00e226f426289bb06d625841a383450c42129c343868d0cc60fb420c89c08c430dac17544c586d60da40fcc96104220f4c1b289c106520c3421081f884ef0dac0388961119a03841b58071119a26f40f08371137e0dcc4868349068e00d42de86690d12129c262811504ee17664dd82eb8aa2270213bc34703c225841a480350b7a19a434484a70a9e16dc35585e710b221541b483d313820c340a38413157501c6038837106e60dac17589cb122627444b680eb060a14ac3108115026625043b185d906920d1413b476386d60bac0388619139518861b5837312260dc44e8852b13960da41b5837312260dc44e8876312da0c1407583450f8a0b1431086230cce0fb420c89d28f8b0dac30cc55513a50bae038837306d60d1c1a281df0c320bac488855901d621ca175c7c506d604cc17580d101d624fa175c7c50266045418281df06d60d1c1758a09094e1a1c346861d058a176614d820b151d0bae0ef837106d60d1c4e68559094e1a0435485d905d51f160ef837306d60d1c1a280e30f8a24442ac8873894e)) (q (ReplayFast.packedGroup 6 0x45402388cd14b201744cf80450b8a28b42e185f10bb6052c5128a57137a0d8400a8aa705d6261c0da8021066a10dc0c581870002020405b86ac94b3011c466865b02b2289452b8115008e233452c811514cf177c2e3804494b3032c07a8557126d295e1e686ac944b26ec02388cd0d070d9400a8447873e0cca0acc159008e2334223890d06f62a12223c683008e23341b0844702b2126406c8a24947b05945374a2593ea24da506c33506660e6c28a844509f927d61bb89f490af0ddc1ad4683808e233434186b986c2005402046b793e21aa62e48a4304311a760f589f08d33062c044843707260ce2348c551094d1a0e02388cd01ea24dc22381590932189e03683cd0056188c0f589f10b86176c00186a702ca2aba311c1cf03a2059414d85a30bba02ea2d7c1651569111e0ac8047119a111c4dd455780da02da260c9ed0679111e1bb8a7482b3011c4668159121a10fe02b8a04885301745024159937e111c313899f02b207c44de8485027a27dc2e185c91456290c34784a7094a086c10c84c1098615442ab842905d209ec18881b50c52188c21f44558bae1a2a0acc9bf0c4e267c0f88447008626f42428047119a076c2d7898713ee170c2e485db0d1e130c2bc84550196056222ac99f03b6261c0b4801305d60d4c0e985d305ee083c12f81bd0326063c22a824e82b303d40ac89370d4e0a6c13b835706b2103232dc3611419189e02388cd00ba16be0238a051199157604481790b49111e02388cd137a04f44dd8365020616bc0f889f70b86172451582eb090a129c25285030ab90bae0ed80410026261a0cdc16b088d046e2128408808f011c486812d033626ec4de811b008e2434341899f05d6196a1a3c6130c4d046e023890d025a011c48689bd0236267c0f08033137a066c4dd8047121a046c4cf81e10b7a16d42dd8a3b13da27ec1a389bf06f61a741a584830416276400c801b05d603bc0cd89bb07de0fb41c9841310aa216431d858304e614cc05483c48c77136420584610c2b0e9c1a043478b7a28ec486811b133e0784242869c8237016c0ff837900a5011e0cd89bb137a011c1ba89bf0c2a1aac1a38375137e185435b4047833626ec4de80470c2a046c35585b5137a066c4dd8615022a00a4354834b0d31046e4de80470c2a066c4dd811b0d5518560f08691133d046e0cd89bb01de046a282c34b07d9046e08d899f137a07842dd89fb0b6a278c2de8a3b033626ec28284ab094e10dc1a5848307de0e4c4f881eb066e176600481ce8a0b26f40cd85d888bf112c22f84fc872b0294010411b808e066c4dd89bd01de26ec34886b70912121c1a5811b0d7224da08dc5bb13f61a442da89e10b7a28ec429885714b21a9c08d829d0c2a0bac25583ef0a0a0e5431d46b98b6a27b42de8a3b10aa21641bb842507be102429083a7138215442558437075a13740df847b08c20d0235bc5bd14761a72356c125126d1aa609286a9126d1aae07780368d530f342f646a7879a1a8e03680ba808f26fc4de819b1376011c34fc0ef0061011e24285bd147603bc023869d85d6129a023c1e7008e261a34dc12d12191a660928a59126d00d63418035133d1a5e0f080328d23079c3448986888f111c23284348c9f05ec2cf463d86ae073a0cdc42703360f4c2ff455d8d1e290c10d821909860ba413d858b0a6a0c44315855c8c73278c022442b83e228520d0c5b513c627c20cdc697133e00d434b899f137a1a4406580370b6a1a6448689e101f224dc03683e510a6215c0cd834b0c720454512419b806e16f452180290b6a01b42cf819b0b72174451d85bf094e19bc32081a10a0610ac29b83cf02f618f4044864f072d18e61a58485017626fc14d837b0d6d068601b85bd147616fc01484a70cde1904281842b0a6e0f3c0b38638833706840cd82188d33278c07c893700da00a402289f108460f4c08a81eb03e2167c4df816506ee1484537840d0a96180234bc0cb0d2200dc2da89e101f224dc10885af144e0454341837312191a0e1b4805b00a608143414691937a079c0f08987133e16bc0b486950d070dc44df467f83fe015229fc3770a7d19c60168a568cdf00a451e462f86d618ba334c36b14cd196e0f08a648a5b1404351452186ee2aa2231c51f08c50a7e119829e875314841d443878a420e1a28dc51b0a5914be28d852e8af714742bd457d8a3a15f205ac02d016902ee01680ba817300b405c40b7805a02da122c231048901260158048808b00ac0224031805200c201bc029006d18b61bc86828b4318b42d046178c5a185a31dc6a70c75096635382588c471a9c33845a58c4616922fcc6230bf1178631185e08baf188c2eb45cb8c46172a2f7c6ab0bdd000e35580028be31aac2f846578cde195a327c66f0c9d059e34881668c271ab4309463f8cd21ae230fc6690c3d168e34f85a28c671a7c31945ed8d5217b22cfc6a90b3d139e34e84e68c7b1a6c273463b8d2e139a31cc69909cd122e33f848a87a3196c1e8434d8c7e0d32307c63d069917be31d834c8bdb18e41a642598c1e09620b3c5ed02cd16862f781668007168400145a58b4a000a2d1c5a30005167e2cf8002942b0dcc4f845c18a4a28522c2c5250b0901e611f8078849f08e412744698a4e11a2023c02910b2215401885b50d521704023804503d604542e98425098e) (ReplayFast.packedGroup 6 0x76c0ef88b48a37140428d4b4986d60e025a3c35906aa133e2938525099d2d161ac835100822d0e00481d29683278c50a4b3f890a0db42f64b3d81ee2cb24fec0ef0d3e27f41f543ff93d200ca1fcc3f906a20ffa59dc35303a92ce6083803e948f291c01b4b3787be04942044b358d4e022415b83ee966715641f74159879a0562598c49303a52cbe518838293d327c4022802500460bbc047821313d12cb61a983510546031c595c00f03a52ca606e8030964f028c066806d010a17344f189e1144d12de15180c6895f12bc1a984b68a8715042a1835a8c030d741ad45c185fe13242e043118a261514300825d05ee284c12642e98b160ba41884b258c8e0e02591c36f07022c444f8485787a6215a54ec01702d2115c54e4b2183ce00ca319c6330cd10df620a837c963f153c1fa44e58582194c23184e507512c7602d812d02c112c61ac84b087e7137c00a844f07e52c6e58c8a3116192c66074803087e7010419c83f3096d2c5e05480a704e518e631c85aa962b05940014adb896e12c42a08ada96270de4096804e9623172c3254b0d882e0dfa2fcc5f90d1516ce2d9864a8c6718cc3234b0986f210224efc4a513be00ca570ca3100652abe1e685ee93eb04b455746598cb20ea24f5c9e3126d111e24c8ae0806b111c01a80cb0d7126fe2a28600937b01644de4137826e013a4dec1ff007a01441a989bb801a073a4cfc3dd1621261e1ee83db088525861ee835a926f0dcc022490d8aa210641f8451b84f2146a2d3c3fb07ee14442a084fc8a97169c12242fb8a960bec2c24859822a011242ac0fd00810da624e8aa8806b111c00a836106d2275c1998393088e0d8442a8859121a26fc01a89f5092e12545544035806a25840518b09088e24dc086806d0cb6021402c8577133e16c401081b508ae261a486c437006a25840518447002a0d8422b844f130e26f44868b0d133d243624281b503b600844f584a48a9b10dc0c4436986d22c244dd844706c200d44b0890d06e62c4c49b8b19093a15321b4c37906d22c244dd8447002a0d8401a8961121a275c199843707262c4c49b8b15130e113c4de8377162e2c662238361002a215442c8a0c962f00d44b0890d06ae028c4df8485162e28542e185c51456173c516808b004205f42524b1783d60aa40e84b1594e6111a589c06d0a592c4624e835a961f045c0224b0d80b200f2585c0fd0d712c263418446960f008412081b1031d2c0e21083f4958b0d8c25845d78bae199a466c42107ed082610382088cff04dc09c82728a9b0f8c1ad42eb85d616b2223cac516062c1c466803512c203a401885b90ba228b42da83e5088e2434014885510b2028c0898021036a2a444cf80690266030c06083510a9a28341aa80050cfd2c1e466803512c203a401885b90ba228b42da8029126e028c0368a9100412b164c38b03119a00d44b080e9002e233401a8961006216e42e88a2d08ae103c1c980a30116008412081b11589185e22b840e89cf185c2734b0393762334223890d10aa21641ae839f149e2b641988987137a10dc229844503ce0f5c58189bf160b0dec53f4b03806a25840708af3890a19ba548ca910b3d299e0708af290a7006400d82728a5b0f3408b8a67016d11ae26a846b09b1111e01a804300be2584466844713762bfc49b80e9006216d44f183df06e6011408a85b90ba228b401488530146044c01080c30d7601a403980ab0b3e020c29981750a5a1b5232cc6110cb1171e0a285eb0b8d2c062278330944f045c51380448a7f01b4042439187560e42223cad9119a14fc2234aff86e61a6e08b80cf0ae71a6c022444786e600d44b0835d025616d44f18045022a045c49b8573000e111a57ec48509492bee24284a28a7f23341b9803512c2042409583d90b7a16d451d89e3008a04541ae89bd073e293c2108331130e0fd421b845303ce153c29f84a9090a26fa57cc0a30d752bde2db812a95eb12644fa4af3806216e4578ca2d0ec511660e781d3034e0bdc107403588b200d4577c44f13ad2bb61b38aa695d707640194ae982de10d2327c64f01112b9e03480c295cb07ec0e742ab8a8a0aaa522c37b148912462488adb891e13f2356c51704a5093e0c7819308b6093a22cc8cd08b22b6c4dd86ad133e00d442a885906be113c56e8331130e0e4c0ec81b50d5603bc2de85bb148627ec1bc8ae315be0f1c1f783eb043a165c4e04ae38922123c5544ae18416075256fc35f06b51166466890d006a11644c386ad133e076401985b513c610ac4df8abd89b60d7c2278abc95bb0d7c56e4a39885628e40104add88ba1f1256dc03515b30d8c227839f06612b5e24081910aca0a341274ad5874e0cf2569c493039d2b3e1f084fc8aaf03542ab49f783b200cc4f289f6957b124c2584a5b802e117452d4abb8b6e00da226c519049d110e2268442956f07ac10c4ab5809e00641394aaf86f2103222cc035002e1174249816908b2065c0c98aab8512093a554c39b074613f2542c1eb142929d62df803094b3137c22884b094af124c0234a2585ee1802356c0350926011c01a445986be116425a851106711a6e2e182eb8b6e00c2023c35f09be113c258403585d624340968035008d0bae1b98046830f0cb4374415980da036405b404782b2011c34d409d8a9a0aaa04cc27301320274008404782b2))) (q (q (ReplayFast.packedGroup 6 0x14cc23f4241800a001c02b812301ea0902558c5290a4a102a3c4c4150f1112ae0ef855909550e1620a838481a30344051824315612f1624283710bd92f0e24283710bdd2f061d584fc92f310544bc4bbf836a09120b5c16b08692eee5dd8b90967f00b459f40b9822a02e25dec1df0ab2129e24284a6977706c45dcc01314a92c0e1e9854f16052ede5788b5c8ca319441d44bb586f6149429384d98416136259fc3cd167d2ece51d84aa974314dc30641f983be07e2331c1df0cc519de1bc81330cee03221f5c3cd07d52e1e54a8687095528f614d8a3c87d7034c1f5485586ca21525bfc1cd009600425a2c02d079a2e840decb3f0c8506660de819880e701cc0644b2d8546073254dc2a301f62cb45a28a9b00812d461ec80c487ef24841fb856907ad24861fd8b5107f104de06a80e101de248200cc019026d2dc61e680dd07d92dbe09180c496c70c7c0134b578ad612ba570cae10701271e1a789c6969b137c5b84b39892607fc0e84acf847e08ec0634ab587c62b3a512c1d3144a073a528c19705a612d249ec0f70246124c49e40c1801e030251bc35106b212d2518c379025a014a513c2470321049e0938ab492f70d8c2b58105146d162e5188ba085d3162c174427b83d22e1a10ac27b042914be0668a268a5b034c29640bb81aa02ea1bec36d06f909e60148a50846707a4119424584f2091227fc4ff0a5d16860f0897a87e70d9c1f94235846a16820b3c23502cd00ee02b803a8073017401c453b86e60cfa176c2ed0a752cae24d8b5686230d9459c42d385a60c421c8c3db07211a9e06c86a694bb0de452e4ae9892609da562c01516dd2a7e1b08b629393126c574419b892a066a4e3c357096527161b18a9e934f167c2d58024931f0bcc1074969822a032249ec2a316560302487c201170508de11b82350b3d234e20a8382846308dc11887638146020a119c233046203cc2ac82c68ccf0dac1a1833e8c2b0f4c58140c3824a0f7c07b80c28c0f199c2df869e8a6b118430a840886ab19145a6424181860d5402740fd81aa00c202cc4931589009e01a834311a6181c02c8027127a03f44b480f5048103f602c8027127a00d43038763145a191c1bf8b0d082603f44e283df0bfd01661b58034804f234c30389c70c8a190c2ed89e30a6a2714013896900ae017448789a701b21a9c4f8842b053607ac54789c8804f14d44e283cd138e190c4f18645151a234c01a860706c2105c58780d307d6243c1c9805916c6269c0138457131d14d64e38647145a181c00a87630a6929a6051853f819a14fa29ac96914d2040c29a890e938f0e0401a40fd81fa03d44e2841712d127065bf866891a7281430344a5951a28ac1f5834b0949181e46989c1134e00d45b38607138e079c54e898e9383181c4e388d30d2e16dc322866913810da61ad8ac306d12ec624c84dd13fd2d9e5b38032973f10dc1984607889e00d456c89c50c0e275c4698b6b81de2daa4baca2d0c8e19a2315c3d901f2286a303c3431381090629a8057121d02fe12080cb0105027605f809c8a6b25a401a8535131e196c02e8b9f134d14d6553816906a6073c01a81eb1645135e0ec803689a3135c1ab84d0848b0914303851a8a030eb420442e98a6a1404174455b81aa036446e40df81be25d2280c62b0ab5091628082448af714d42bd44c386ea130a4eec9dd03112ebe211815c8a7714ec2bd42eb85d600920c6c2890a2e06341284abb9576170a193c2f5064d0936146850d04992eb65168020953f15ac259403b824603d454f803b00160d3c0274bab835a083a5d4c0e9006d2e9e0eb81f8896f0f6425b4ba58ad213f2104c27304120a840e6421d836a076410e4b6188320c345b04ba3848e07140c746a9885607c43544ba1882e0e0a551c29b15452a860da8aa0973f06d42d94b9d836a2e425cdc28b0495009e0da83850c8e28b4051802689b3126426c44c3898627c25ccc2a7039901f603e800295972b2c1f644c38b921a3c2614b97839a2e5600780c68b670dbc2d94b9383622e422d9c5b307012e461a186690b6716cc0124b8f868619a4578caf10c8d2e36064800f03992e2e2db869e824301cc09080c28073040401c4b8989262dea22dc45b089213f2597cb2f0d3d12c61a884b0970f15642428a46970b0db41c14b83854607424dec48d06c6215a31ec05903fe26f401e8005001218f402849bd83fe0d3c1a985d913792e06073803696ff2b242524b7d873e1d425bdc16916f30a8c0e94b778a9e128a5bac223162e05825b9ca3b09452dc622884ae94eb0fb453a8666870f024c1c34b6f86c20cca14ac29501552db61e98a1a96d700c45b4c5b70c8a2d22592c36f004628b45924b678b6e19143344b6581da03844b24b63802a0ce2519ca3300612d86051814896bf090c3654b5d86da0e02511c29114460c9a5adc37306792d562138b5496b30dbc1bf4b5587a60fda3b0c0ed00611d7e07681e3006d1d461ae83308e9f0d9408380408c73117c00b833885bf18e401240bb80da2d5405d42bd820a0b7a15bc2b70eca1d6c1578760856f0af43af82b70ea10af615982bd0e9d2d5e222846515d10f0e294852307852d562ef85bb006d25ee0f481e712f52d4e5a989a303c626025a9c1dd03b2262a5a8c3a107ad2d3e358866a842b08540ce82e4969b0dbc1c04b4b83c2) (ReplayFast.packedGroup 6 0x41e210810681ff03fc39241079012041c3dd841b15ee19141b58382820f1cac132825b020e0c8c404826904760abc37a86f3028202ac36042af8e56099412d8107064620f4404826904720abc37886ed028202ac35f42af856a0abc37041078e56202412d82690d86041c39287f10156033457c46c39012211420b872b1012096c13480ab01461b0a395c23d047608fc0338065002a2dfa296c06d0a591c961ec8ace8837106c427472186c62b6c2b284ae823f0d741cf8615023e1d42383c1ff181919be0f3866e8d571564347c4a714761924334464d886e176230dcb3f0c850f4630883d08bb312144e045a983ce2f422a6c1c317e512fe1c98ac480df18f40374479826601521bec1c308a2137c5a68b5715ad08c61ef8133161106f603b8390828b0f5c58f406f953a01ba071c577010501be03780e3116e2534070882d105e295c4c9812b0b7a16ec51d89fb028a07a401a81ff132e06f423c8990837b28c42a88419086e0fc41c98396828b12140a28991159a2df20a2cbe5132d047e21b8b7681c70d0c0718bb71145038e609834306e220144008ae1008e25440de81e90c5e0f1c4a580cb01aa07fc5cb8918808f2c04571804680df01bc08f814501c61ebc3d584b9046222b40f288a711620df4455847986ba0e7c392437d890a0d0c1be85510c8a28ac251817f1721038e0f381e301c6295c0ff8c1512e6303449180d50c5d051608f8343028a1ebc3d584b9046222b4458824d11560d741cf8b7d0666114c222800706f20e4430a83038a8613f2126c37d15922f92118c7af0f562c045ff839f114e044c455824301e209320a2c34317a1047e1a18bb681c7295c4b2406f80de22a408f88a9102a20440a2896b0d5616f451d80e317fe25b45f2897081c722a40a280e3115225ac35585bd0c3e16d40778029178a0f3448f8133182d05161cf835d16fa2c04199843712da0024242897117ba00d433780d5028a247a08fc1e701c7295c4b6406f80de1f1c3e180a301c62354072811f17fe235c18181ff11b608c43328661147617445188437030630441cbc331066e0d4c2ec43038f861f1c5ff88d701ca236c5f2868713f608c628e83cd113e0de40998812828b07fc596411f806a047c0f28a5711ad047e01a824311aa039446d855506120b2430d8a950ba21a1c0458be507262c0446b40e38f861f1c1ae839f16fa2c041998437088a235c00388db01c6306c01a40e381c6090c0f285530e4101be23c854d14ae028c23c80e1005201bc0f389cb03fe2c642da85b90b7628b42e885eb00422a44034806d13a6250420c8b83054605141ac896880df038401b85b90ba200a42da80a3145a0084548806b00de01b40db81b3046216ec2f585bd0d1e010c1cb886b1396274c20c814502920c0c12c85e3023d0e5e0148371178a1214523866f097e140c29b8181087216a4045864d07d20e5a2a6c0a30e0d11e623c803517f20e7c1ae854d03ce21a4436872596fa111419980071835153607080a3073e00a401b85bd0b6a16e42fb8a2d0ba200845488751000201b421b818900fe0e7c3a8843715e6250407f872488f30e7c0f18b810b7217442de85f70146090c60580010a9a1d42126c44f09be09343954289800e0e42126c24d04a6092c144847909d6097c2344c1d839a0d4c24e80091419306e30a83910ac52ffe1af844f09be2c041cd8bfe98330e4c580c35f1601204e0ff82a31025305e01a81130ab2090c556829b058d3056077862e98270d0c5334c118726022a383c0e1006a044c0f182430e0d2e1e1e680d30a390b162a982c49463154457d4721970e28c2383c70717361c82607c2a3022530361ec80ff172d144e2898252892312445fd4c0b81c6090c0414c09848606224eec0ed0486277401b401986f200623d3c7a70f4a09ca603c1ff15a524e606a8938957f03bc55f4ba582161b2250bca1705b9286600081888ac7158c5d249ff89de2862162c3090589070623089fe837707040dd8272973307f45cc4c05815e000a063c077018d300e15182da94e304945384c01872213f25cbc2a3172d2afe07689c2857b0f6408282a3057a031c2b18569001e01dc55f81d295072a0c5124bff895e159c56d4bfd8aaa0fc25fdc56b06c612d25fcc4df17ef124c4e24b5789be2d5a09ac1350a412fd6293852308fd2fce11c823d031d2fc61bc8133009d2fbe08a893693ff12644ff4bed80622fae2db8354845313741008228896f03fc25b4b9585462e0c0e6835917292fa61008a6e9517080454549d98d2a00344ec4b1d93da16d2518c55306120b22101c23b047a0752093c553094d006e02d8a31040610940968ab11626006c1bc8b17024e0c8458e4be780b607fc5184bcf890a2f3a5f2c551094d2f8e100822697c304545564bb3976616f25efcb1702c5134629284d0837b00a40de8b5c93d328b44f443f9884e0fe25eec48517b12f6e01a8bd981da154c5234bd781da00da5eac12501ee0a8c5564ab5956a032213dc0f304f52f4e0b281d494430e84510461981d214762a88618897f147428f84be80e30754504807097a30db45704b5181f22d420b3c1a302cd2f3e0778551148d2f361868148979714c427e4299848e0a621fcc10507f12da65b4869684832da4019403b848200ea5e4c379025a0152062cb7b054603dc1ac80c4978f)) (q (ReplayFast.packedGroup 6 0xd52260c03b0d0626d220dc48317a508c60778a32807726bc1a1836b0836105c212876d121600ec11888cb074e03bc26080308edb26bc20d83430eda232c4afc0ef17d91db620b84a581ea1ae220dc41b126a26bc20b84a50ed2232c02b865a8ed3036431744a5883624d406c89af06861b3c35c8060883724d406c89af082e0d0c3b6842512be1da420b8ac502020e8c013841b15ba129220dc02707ca26dc196841a92bf24d44d7890b06d60d0c03680d9079a105c030814b158a04041c9802712be0e9c5ad8631151a173c2ed8b3492bf24d426386268edb26bc06c84170eda015c3b4476d935e036450287698c5e232a252c98504a6090c3774417935e105c4658c1312bd105e20b884f10a210ce00a8317862e0d841bb83e0882f257c4d789b906da1a0c56289d7136a0e4c0728437082e115c2278985136e2e1432284a5168a079449a84330d71132655c8402886703ec01343a187421852181c35d0c020fd42198302892f003c06443e192c2283218bc353092d0c4e1f183e114d90b0e204840b07ba132212ac31704aa0c4a15cc2c305721da2357c2a900e10aee15882bf05761db22c3c58714221abc3c249c3855e2d2c2d088c0934f0d0c4d349a3802a28fc502810300c9161e2bc8586931704f403749658416276216dc10105b521ee0f3887a82cf10bc0b3490f8932243a408c107102121a637988688c4f0364313493b86e62a1a311c02d0c4518ee1bb863a8b4f0d642d342af855e00d2260c4c10b6923460da8aeb175a16e2157c93b11a229cc4c582af173a268a157c93b11a20abc2148964855f0d0c1b582af1276234434189c2927724ec6098964927724ec50789c306d60d0c01885b70c8a2332507c93b06d60d0c01885b50b7227b45168a0e94ef0e7c53b4a938a822a0a49dcaf912ca2a4c06a893a9527032c5498abe95f304f45b24af787ae29fa466c8cd06fd2bce2f1811c95e30d940818aa695b706d40124ad783622b3e22b8bb8892f125c506409d86f60272566c0e9163216ec2f58b6094f70c340134a4983ce2f3a4eec1eb147902765228499041600341ad8053013a29ba467c1691505233620a8026913b15442ac80268993132443fc2ff0b0916862d08b5290bf07640f08998906b0bdc0e9479d8d5e28422c3ca110b0e1abe2c786ae8b0f161c3c146af8b2a1e722abc5570d5e03f2409c3d3073e23323f8c11315591be6099840c8d230cb419486f8869707845d485bd0b7628ec4fd869106961862282c117126d025e01b85bd0b7628ec4fd80958a0a12a2027c095012e013a3f3c8cf01b2227221ac48f0869100e1ae88568803100c200835a8fcb117400b81928fa3036c0ee8036871f0d0c1b58b1a813710645e64079871e026c03c46338c66199a207c393081d1f2e37986ed0f961f9c3f88bd08f971f4459147ab89ee13b411d8239063e0b6c082856d05b9153600b854c816f176c05b47a787be08ec11f887e8e4b03e439242db847608e416d46f38f4e1bcc02181c28f4f1eac3d386f30f960d7c22783348f97041c133825b047221241a187e5106a07240da80250b5a16dc57587cb00ae196c36e81010486217a3f2c6f30fb708f411c88128f5727ac3d346f38f561bcc3d3c1950fc91bce3798017020e08ec11c836f0f4e065441a87d113e2170c2db8aeb0062212406582db863e0b6a3e8c23d04761bd23d3c015032a1f2a379c7ab002a1bcc3d0836f0f821f2c083826704ca096c1348a7b13e2170c4f185db0fa204542278b7d0f92056409287a68fa3005c00a87b30486099c132825b04d208ec11f85cd089e2c045be83930f9203c4044806d152e1e9a379c7ab002e1bcc41a87d510560dbc0768acd00611bce3d58107047608fc43d80330b72174437987e50fb6090c0768b010726022403687d111030f7c43fc12501911bce379887b83c6065442f46f386de00cc2da89e313e207ac3798a4910bd1bce1b780330b6a278c4f881eb0b7217442de85f7047a08ec12180ed0de606140c58001086e02241c98b3b06611bce076824306de00cc2da89e313e207ac2dc85b70c8a174437980010106007c5248b5d10fd1bce1b780330b6a278c02281150b7627ec4ee8437159e2df443d88810aaa10545b886f2959f0dbc0198acd8b6a278c4f88a7b83d6292624982028f5706543d5447b889e11ea3d5c7ab109227ae11e823b03fe07323d5c017173a20d2083c195020e206c60987aa820f041c3d589c183c22d9a4b4c23d0472076c3d980171027115c0cb47ab90262e3c3d54447847a08ec223487f847a08ec537887e914f0dec53d44ad86be113c2564845807a0d4c13b481784ce099411e823b039a074c24c820e9027041c10887fd047a08ec50281cd00960192404c065140920061a583ee820f2e3c08347fd802a29223f8c1e7153a1f523e9c0cf0e57045c37fc323006d1bd60f581cc8de708ec11f8a970ff9162e074858b00611bc6121808a8ddb08f411d8be88d870f7c567432393d616d2083c107064619da360c365008119de00a81c39492099c134801c832b08f411d8b30820f0d0c083823d047219dc400801708ae070c0ca46778f560c8c3e9810717d62c8452b881a8647041c5c7863d0645106e2ac86fe86471eac31780cb01de035440b87250fd5041e4048107108a0dac1a182af95e22c320a0c3df0ced) (q (ReplayFast.packedGroup 6 0x252c00b81690fca2aac0cb43238a9a0e2c1b6891b064624640ed84ed12450c8e2a683610a9a0db448d838b0646248c0ef891d0aea004c3f787eb14190c8e2498ae914260d9c576845105ee0c8c25a454d87160db448d889703b2078448c854d124515d624e82a504ed1536249835f15d205a422e801714a114be12e820e87170e2c48c852f14e6225a297cb67123d14361a18ae089db0e2c48c84511776247a1c5c36d123606d45c8891e86db0e2c44b8a73123e0d0c48c84ed123e0db41c588970fd21fb431e88df16ba16cc5928b230c8606cc0db81f513c6281c02244ed9232247c27688df06de08443f487ed03ef16cc5918381164a06cc0db864313c60114177808f03ed13b61c5863d112d0e2e1c58a5712450e2e1c58b21153a24621c5c5b70c8a19a448f409985fa026216cc2d90d250a36286828d04a10c8e16a89be86230db446942db85ae15c2134c48506ea190211cc7950da503fe0ab89eb02ae03fc3d381570472055c00e83430f9508e607f87f50472295c00e8863165216f451d854d005e21a4188887517ca0b6a11cc54d105a007406a806d08460f4c01885b90ba2295c11c823f820a286a11cc35d09ee13b401a824301120e4c2b783f481ff0074017810700be20443ef838b0a9a032c41680ff0fea08e411f85b5006e2c8443d8bf910d108fe4f189e10a5d08e6017810a81ff041c3ef8811005e017c11f811501fe218c1918b1881ff041c408825b04d208e407f80ab006a028c12186be847f08ec11f8a968717041c3ef881104ca09a436187f50276033c08b86c485b71bb4437401d803a1f0c31e8676845f12fc593401d820e0b6c00a801d0f4e1e9200ec2db002a08bc3d0802b0686005c3d9806d0dda1f345ae801d172219140b9800285b7070c117cbe7020d055e0ab8827002e1f6a0abc19509ee13b411d823910922104083822f0f76281435c810302ae040441e857503ca0ada117c849011a08e40f380330b7a28ec11782db03021d6216dc84903ce05c4046826704b6072439e422f95fa205c426408d91820654434854d011a0b6c11787ab020e0c4641681e70f850b6e16d8429020d0b6e434854d011a13dc276823d047608e441681e5006a0734111822505ba0c442b6422f845e079c0f4882a845f1ecc0f287c0811b2304117808d047a301c434422f845e0d0c460808d05b601bc460808d10ea0b6c24f838b0f5600d21c5c4850c7a2f643e1422f91820b6c046826509ee226c2c2822f071618f43e1438b9182023416d826509ee226c2c2822f10ea12145ed88c1011a0b6c037849f0f5509162c78244845f08bc5e8863d0f9d08be126822f17a218f43e4422f820e067e1bc8423025a29f2046c08d05b6067c3ef87c306ea08f411d81cd03d606860d08032833f230411e823b140a08940e6408d85b61bcc24288c1011a153441c86770f66277c52984370aa22df4418408d85b61bcc04680330b7a28ec57e84371182226c27b82650b0a2df437980330b6e19145c285bd14761214529854f020e099c132825b04d2067c43e85530b2e162442d831f0ecd067e3798485020e08ec11c8be504f2009c5b182dc811b0b6c00ec6f304ce08bc134801d0ffa1e843cf85d90cd218cc0158b91068610ec21c8645033e06dc0bb8b23164a28ac5e1800303ea023425385370716183216dc89b10de0b6c5b387cc85b7226c460886f020e017416d88610de6127c27b84ed110615bc2a986e88d9f04440ad43038d9e0c0a10dc3070435230644d819509c12286080865a9137137440bc447102d06765918b251722190c0ce828113c606e402285fb10ff0bbc047860a90bf0d4c24e8a0c907f114427047e785e6088c1954795826e1e5445080cd11551e5e4f185cc8f2b039450e479381b2226a358c6b112fd156e2ad89468af709ac19541ab8af605b40d581cc8d63217c46e81db117115ee0b6801085e30bc42bd42ed8d620bb23c5c00f03a91d461a7835108191826304875101de24e23a8c6090fcd1b8e03788ae8287050c01a4481837e1202367c58d0b261e5a304c0ed01ae1822181c7950f2616243c5400b806a0d0c3a8892b1182002c4d0839f149e2c044e186e2801700d41a1800b12be2402005c87f12aa109401a875110fe25541b58b13001600141bc883f107a0c0c4d086cf11820d84506849d07c11b3e1a1802f01de00c436785b5022227b456a8b3690ff21fc4d086831182304c01a487f934a00d2266c3590822133443f49a592560e3c460492b8ea22812466cb8b0c891d4649588c1006a269401885b70c8a1d444d0836b068623324d2c92b11821d4407789a09257275c01a892b089e0aba495c3430ea226844d789a516ba190c59f86b9125603d45db8954935f20fc41e84328ea31d4434188c08ea300bc1ae883f107a019c03083d306f2108c52086010ea201e4181475188460f4c1bc80f914e201dc56185a686070e7c1818750930b2c640748ac692c3002434a493584022a3a485ca190111232e121818a90a3069c107484f88be18e427e8519032d1db624981d0812b2a345158094898309ac12e81c88963261c2584417891a0ddc56f40fd8932100a01dc03b136a0d7420b884f10a226bc213839f0ea20ccc00380fd12160c0e1cf835d07a60de430a83910a1e0c0a07ec4c1119600ec4da84170c5624d407e85b70686) (ReplayFast.packedGroup 6 0x137c1bf84cd033a0d0c03786e30ca600cc51785b5036227b4333846108f5194e0f18bf712cd0dfe266819d00ea0dac1a18653115a207440c89730cfe25dc34988f104b20dfa349c8ad0d260dac1a1897914691a4e1bd8205115a078c24c8bb1055e2e0c23083230cce2c74594467f92e60d0c037895f11e113fe5c886e502fe1c0a266c68309990b7e015836b0686191432189e313da285449b8667067a2e440f984bb03ea024c0db82de84b300ac1b583430c8a190c32389e313da28b450a89370cce0cf401281a505de024c0db82590c22178c33e8463085a17bc1e6811c86ff25e41bf44cd80ea06740838b91036606dc2668abd103e10ca266c34306d619a432189ed067a191c51680230122278c32286330a3e18f452b88f1103225cc4bb802b142a24dc25d81f505bf17bc12c83cd15e5070631e8074833b01d454e84cd00ea08441b583430ffe200c45180290382017c473893b09fe16dc018819d12a62af44a881e9126a08a434a894b054606c40b28323180a0b7a0cec8030ffe01d410881c111ce0dac1a1819d16b9070603a806f12a613741bd81c10c65133603a8a9d10061ffc10883430cd2190c4f1863d11ce2c8c140c9370c6606941a18b91164a0a04266424184820472329ca5700e90dbe33f80548483178c32983a880eb0dac1a182410d26256c1b788a50d561a4c03a8a4f12911a4e5ce869300ea0dbc52788a28d270d0c349436f8d0601d2120c6a906de2bbc452807b80520d0c5a48b91048218bc3238173145a168c03d80228d532e741b7c07506de296c4a4436f80ea2bbc1a1869314b6228a03ac36b06861aa41b78075173a22944ad86ab83ce2b8203ac075114a30544ac407580ea19a432285b70d2e228c235c017172206c422b8a5480eb0dac1a188ad00ea2b821b7c6a906de2e744ad89590d5625744058807101a0d841a1810703ee11ac47446ab86862d743218b3f06462a6c00581c50d550dbe1b7894915ae2e421b7c6a90d660dbc53c880886df20141b746b3972219a40d886450c8628ac35986bf0d862cfc5de832314e62a6c4a546c3972206c456789528d7f2b3c4a846b3959e253a354caef0d661aa45ce834316d62292359caef0d520d0c56e8b6b11451aa64ac8b9d15ba253a349c137048119de1bf8671882a00ea1c1c551082a29941c1436f820e10ca0fbc36f03ed11ae1bd820b09320d6c1b08015141a275c2a4846a8c8304dc570462180be1b22306c3771515182e07b82a316dd181e1058621093226ea2fdc3cd0ce106be02b88a0835326f417d4011835206bc00845c186862b6a1cec35d06f20e722d9c245006d030615180f7018207522d3c667163a00ca0e2c1e50389165654d8322877f14a41df453985ee2ba2159c53905c60acc14e430f834e130410742bf85c60acc18742b9857e0ae22bac3010f39156e2ad80fe85e3162417842bd8e4a0af22b1c3530b4d10c65fa84308ab707844b4454d83d22f72094c1290a0113fe1a1803309db16dc49d44e3879a2f12259c4430abe12ca266c87f0bf606e20c2c001030909861308a28874b227c06c88d4873b0f4c1d2839d071512be24982a3092f125c0e94475824a2ab2226c41517f911062158b1116b910f630383ee87f328841c843bf8a460efa1fbc21706be0cd2193c6b3064d0f16122879311890bd61ef83790df10bce17a82f300a50b9e04782e70c150a1614284fe80ab214c02a43c1801e29ba1c5c99f15a10db61e283c10a622f02176c43d09c61102174c2ed0cd50b86096815c85a71e343c785950ef509c61cf83f8848b091413842cf92420fdc1cc856285971a5c13fc9e5085509c6077827101aa24fa138c271048a09fc07780d50ff61fe4023427f81aa03bc122892f04e22e7456e892884e30d0c06a824501de00bc2ad82710482079c54e892884e3091406a80ef16d224ba124ca6d16f9091607080d50646032c5b64217930e105a103c393173d07160ed800a8357076c0da86a8832f11142298af683232a0c259407580ea0abc0eb895102d204dc456801308ae2ee454f813b832e071422640b7816e170a03ac07512a206d45c8896c80f3073c0e8816f054a2aa203ac137115a05a40098079174601d203cc57502d2004c54d827104d606440e981cd03560d5c103813b00f213320c8c1690026115c0c8819680eb115c2ba81690026206c40f8211032e09240c881d3108a126c27e81cd00ca0824025807483230b4435c413783c204dc0ec89510322005c52a8b9312d906460ec81e1026e115c4a84137889e04da03ac075002104de249813706be12d209bc1d903ba0db409b894f07160654249854f0ac2159c10b8b8303220c8a10bc13703b207741b6838b129e06542b088050ace153c24980ef03220c8c15181d3001e05bc55a811503d600c42da89e30266239c024836f129906460778805079a2ca42da85bb13c227ec35383ef05360e4c0e9800f02de300209bc1d903ba0db41c58493005e08442e98ae9171204dc0858217032209fc1678245005e084403386d2848b00bc2e0847500ce1b2c36c86cd048a1b5213fc4af05c20a3c3f34217805e07640ee81e106da0e2c5c4810b15d20a9424985d305ee04dc10882d3059612bc03386d10dae1b3428182170d8e136c23a85850daa1b6413f82e887172b744a5436d86c6124c25a8bfb0aca))))) (q (q (q (ReplayFast.packedGroup 6 0xac1b586690c662b8432186470452147c4f1823713d107b61a1836b172219a4570864304262d0208ec093007a010c030811d11ba136c1aa411d899a04f41a1802b097200f433482291176136c37e4093812607b208ccaa906d902b62ac81868127032c3178343005612e401e84cd027a0474266813d09720464056809283db00f4021806103d907be554833083db2e3c1a1836b00ea0e140f6838106160d0c4bf8829104a24942768b2883db0d0c01584b9007a046408ec235116504661a184b9007a0dac3348b9d164618cc32286490c86226445c87b50f6207bc0f683110c7e278c2438489126e118c08c867d0cf2184435a811d117d0e1605683848617079c1858b20870b12e40494235846a2312049c3430cd2024c321438183c22b82185ca350b6e1a4a020c961008101de03b80c8807b0d0c01e42ef8b061352160c32d0dad00f601e84cc846b08a41c241d7855214da0d7c2a908e9024e4f189ed012500f6252803c8347288430a403d8d0600f20b3cb9d02cd041e24989c500f900f62668429007a041c4978b9d14e624a2083c03d020e068c0b3c06d005a0dac0b341a3834a07145ce815709fe26cc32689d6820f10a401e810715de251a083c03d15de26c40d2806d002a0d8401e82af01ae041c5398998820f06d42e081d7020d059e33486450c86191c319800313da28b419e8023014210bc0d1802d02ce08d432a867d08c62f0c1e783a8807b1334214803c8323090c36f85130dd102be10084990c4500f6539803c813b03c40eb8243030a075c1218698807b133401e8aef027a027449289310322238c0d780af001506463f98157048210cc499409d86c2064416088f51302015c0d7819d013a260a160c19102ae02bc00581af0fb2241c219819d121102be56283a3055a090c12980af00ae241c0f287528323064400581a582021ae20c8c0d9079a064201ec4cd034a0b041b0801505de015c01e42ef973a2382160c1a5099a2bbc5ce843f002a0d843eb87d511fa28340ce84e909e62b141c688fe853b094c1d18517153d02be0578ac4820f090c08385ac834b13340d2836b0702190c4f689e3088204f404941a5858211040d2829d0b5a0bba14ec1a508820dac2ed83110d4e14f414e85ab05df0bbc56d899a85df1bcc56d88370865069606c83cd08820dac0d242c186d6124c313429d93c627b450a853b03da10b423182c1091506961c08b230c8a190c0f681ef151a176c18889ed02b21a9c24484870a762d6c23186750cf6184c32b829d070e2cca08ec30b0afa1672049c937142a14ec5ad82ef034a024c08e84e50bc51a5648385c111f9167620a859c870b0e1401d469388262a0223cc37908f11a3e24c8b7a8b3b15442ce467f86ba0e7c5be833308a6001c1c884c88ccf2b6445d465395b2224230dc3d100760c24005460d87a60de41ad43a18aca0e822cac37717621184319417f8aa205fc57d455785462e3229bc937142a04540f583c187820322281c2a3028113fe4238432871b0ddc53f899f071913460008c0881ab081406a44cf86ee2d1c52f44cd971e01d2140cb5d0c862c8c4f18280896f0ddc2a1837e88cb119421a43d1860a29ea1bfc377099e27e41ad435586861bf21a4c1d7048615541644311805a2aba175c2a503a50b3615281d0848300ac1b58b5d033a2c8c322864303ea2f0c4f189ed079224dc19e8093048109661bb8a7e845b2f9456483108383137411640af815e1bba0cec61b16b9065e1b08af4832300ec2aa841515962d62083c5cf0be21a62059c353066902be1d1825280fb124c0c84075815e067403a836b068602cc03e81070d5612e410883430f5a1ea40fb8884820f01d40ce80af00fa0dec08381e704b1041e03a80b300fa0dec08381c106ba1ebc0cb8b7c83830dec1a188ab03820e1445841c18382190a12cc3550b4d07064f684b680fb02cc057819d0686070402f825905d600ac1a1839f16fa0b3437d843716ba17645c88b250c8a05cc03e42eb859a0d0c2d48b5d0f5a1ea416f88aa859b0dac1a186ab115d096647985a91109070605980af033a01d41b583430d561b8a059c075016613740e08a9b0d720c8c0168695126a05941668be3036201b44d341c186c213740e089348453190c11b864304b227b428f86668383183457a868c81ab149c26840b38d0602bc0ce807506d60d0c0e080b301aa2d7434785d9172218cc32286430c8e140c21c81b3036e147c4f68a2d067a008c048834904520bac0158b23178608dc0fa8389174102ce1b5834303ca03542428b5d172218cc32286430c8e06cc0db817f02e6147c51589e313da28b4251833d0046024411482eb00562c8c49b8bc3000608dc0fa8389016614dc16f83d085d723bc59f85948453258c40782df11d5035610883431042208c0fb88f2815f0dfc266819d00ea0dac1a184ff115a02bc4bb855700be194c45681e3126a08a415782a303620c8c06a82ea8aaf02bc4bb88ad06d60d0c2ab8653806628d42da85b90826192e4f68a2d067a29dc011455786ba0dec45681e3126a259453f82af054604541e38557064512de333835588c22ec2057c8ad068601bc47883550b6e00cc018875f055e00a43348b910c86192c0b989e30b4a24dc03480af096e0c8a27fc4ff137a0dfa27fc4cd033a01d4329805f09be113c27f465380ea) (ReplayFast.packedGroup 6 0x103a15dc4ab0bf2062a15cc5cb04810ade10880ff089e2ffc293852308ed0ad61dc8ac4855f0dd45874059892612cc02c4259956a003c12c422b84560abc2cc85910f350abe11587850b1a1e02063c0f7018d0aae509828d8a722142106c37b041a0bba08dc3ab0235041e1b1810684d313ec134425989ea096208dc37902350a0624e82ea84fb0d8c1d040518892014213cc3c306d9080e00b884e80f3080c03c426989e20fe212cc4ef0d5d093613e82e6848300ac134423f88260c0a11cc10b0471046e096811a84630a3c513422d898a00d2115c7910f1a163c3bd422984520adc15c8771056a1dd2114c30105760ada10dca050d7203d4032421790ba00da109c71f0b2e1c6a0fbc009066507d65218ab6830b24d43468a8a8113090c0768185011107be0998964836f151455a41b386c6094c28c856507f905fe0978520828f0c3420c814682bb0a1c0ae416b861a10643bd409d8b9e17c404e4157806a186c2cd8956803711ac00d413f83d2078400540b783d62e52049c1dd0435023e09f86cc81030d7457a4011802211a203dc555055d0146247816a807b124c5c14025816e24da00dc081007a014400d80250b2a22f2012c0250036020402884cd007a2f9c4434025807a006c02887b10f6a0d0c04082110501008e03680d70111006e01180930035008e00d802b06860dac4ba8023004a06dc0d986690c661914321851f13c627b411b8a15126e0cf40fa84bb011e17bc1c4865880370d0c0408051099a00f403d8157042203fc00d8425111e224c26e87891129055e1ae83d317ce00f412c889280f70d0c0408051099a00f40ab807b042203fc00d84250f46223c5808bff0746222c12982430ee6105444a407b807a0d0c10880ff003622445ae8b910c8a28ac03d4157868601442668081007a084407f801b0ca612145ae86451456047a049c081042200ac1a186330cd2147c321823703ed01ee44a888f02fe08b203ac1ef16f90146609807b00a2020410880ff00ea024c0ab836b010208441a18217005216d42db89ed046e0cfc28f893a82af0d0c0408211045207a4109807502ae2622109c241042508a61a180290066169c2da85b70a3e08dc49d41ef888a07ba028c081042203fc03a807b04520d0c049836b0456137c02882178d3e085a115c01b11f908a60498b67003607a447d88f717aa1da447042179066011c4cc41ef820a0b3a049c3430125013626f804c82af2f540ab405b8a6a134a028c5b50b7227b4516833f004a11840d8847a809b016c59c8c0703fe00341158051009a0c7c4e38123055507b612180ed0115055e122862e8127109c1b58b7d073e114c22283bf07ae286c06580310b6a192c2dc4081807a024c04081ed099a22cc0ab803d118a23240f788c7007a2c04212835f089e0cd400288c5027a1ef43dc86690c662e4416f84610362222423d847d17920de409683b1058507be1a1803d11922d745c88645145600ec0bf824c82af00f445988c9007a1efc0ab8b7d15b210dc2298445118e17641eb823f038907b6040809303de07b410b89b283df02040f681ef042e25fa0f7c08103da024c0f7836b045201d413c858b046109e61c789b0845307bc1148231068623345ae423186be113c19a80091602055c4238ae3007a18bc1e280ed16f2002a114c9b10686109401d84e10f11085e1a1836b0ce208c20f7c3430b5107b61c180810c560e7c1ae815706fe2df456c884b0666111400380090c2a0e4460d8a930491029e05480a7140102065ce8080833b217c3c54081810206741b583430c5e299c320862b048906761c1819d007a0dac1a1862f15c2077407782450d6224f44c4419d83da18bc07788fa82cf15644008278823b0f541fa4081973a00f426680811172199c3158166810300f41a186330cd211843228647151a28b408e849f1602113c1c98023172202940d8847d117e0ee414684150f0e1dcc17680810a0e19cc226854a823b00f42668093117a047444383430cd21914515863308c21edc3d988bb177a067445a8899167a182c18983e3139207ba08ec3430881024e1c08093023a08a41c2821707050e161bf8383982601d21bfc15706ba0e7c5be844508a610dc56c8427077e0f5c2ff83f5019604142a780310b422eca114c35d073e0ccc0028ad9007a270410b8067148a2e7447e42178de60d741cf8b7d088a114c56c8427077e0f5c2ff83f50196041401885b9145a1a541bd85430add04761c0809307061bcc10b8229023a0e3c03a4229908e24141c289b0823b1bcc08e8355120d085e049838107060e1c5ce86f3045210544ce883b082e085c1fb848d09b62c041af83dd00120e8c232837e870f1bcc5ce8999106623ec1c2c48d09b62c041af844f095a0dec1c2438393820dac1c18075071e0e1a1c1c36b07060e1e4bf81e70a190e0e1c38b2103ce16dc322838300750e1e1aa88f48703024c266803d07020d5444443858a860cd4554800908c90e065ce84cd007a221c1aac12d0c0d0c2e07c8bd50c05024e07e809282cf00f444c834302cd08d65358c0f0191075e1f181d684530dac597411d89b612341af844f095a0cc419a85110012119425b4093823a024c25c822903da2af44d8422986860dac0f68677071e0d0c015836b0c8a190c32382290b6e278c11b8a2d10520ffa109c38f0686)) (q (ReplayFast.packedGroup 6 0x14320e0c52d085904d61ef813480b712ac408822e808303f423b84ff08ca10ca019c03300b60c8c07e843f079a010455e848b0056080434483eb1642079c05d85b480b70104019802f0086020421f8abd0916243c01a80f30ab2044c15b4033808200cc1608035005e050c0e08abd081207a401b85b513c6084407f85050a1a016c1ff42c1808200cc160802f0383010c02f8aff163216d44f18a1503d60ff420c8b190b7228b4051802103822612204caff08590b0620482fd0581102610880ff06ee045408b850d07fe0d7421083d3073e185420485690756132217ec0cb019e0ffc1ae881285830dcc2b942b780be2af41604033808200bc021805f121e00d401980e907ca2af417e832d091a155415b42fd808200bc021805f121e00d401980e907ca2af42ac832d056d00ce0208abd121e00d4040846b03d200cc2de85b50c3e278c5f780e7806a2af423581e9005e1fc4231829b01cd010610880ff008212ac117c4330989010602082fd042203fc117850d08650bf6020856f0976045c55e84ef02b2278432e8b87096d010617e836106ee010217ec04300be2af4277856f07ca039448782fc8adf084407f80fd08ee13fc21945498a9228322b6c035073e0d74527833107d61ab421b82070486062c2b3c01f0ddd0bf608982fd00690b160f081e7027e1a3c4bf40278c3a009a073c0e705890ba6174841e8a970ca40ab86e083bf077c0ab854a838b00d40e281df07ed016e1e989e317de016a2b1c1db036a1adc0f586228aa70f3403680ae8a431d945118712837f04c4280405b86ee108402d85210a0206fa265c06d019a045c012449586520cb4398405b89ba278c49b811517ea0ddc1e98421081a016c204857f092a132c1d584fd0a6211fa02dc37313c627b449b8a15022a07ac02d454b806a0cb419483c10ec9085e0ec8217004114a601e82448557010c155409d813a14a21e0c5530ab2118a05dc06d017628f42cf410f85460f0203dc89d00f5037e08780df0d99051e0698b870cbe051a22ec5590dad063e5748a1302d2063c0d34289906a2eaa005c00b038a15640788243051212a2155c01708ba0aaa2a1c1f1026e068229ec9f10342170c0f385b716320f8a29dc5c7008914e601a811304861c2c5cd872888b30c442e18b0e830703942428551121a19943308a3b0ba22f9425181830115069e2498ae9142605a422c82f7034d14a60d28034868714a41a1408983c60222063c725018d0d26183834884d313d413443db82da2b9208dc3db02350d26078834886df0de41b741938a8615b209dc13b032514de5c183590aad14d60f38a528a4f292c51844e7890e0b2c235429f89ce0a7a268c22d0de200d2103c1e30ebe16f42dc85f70ba207b60f6820709a20c2a28fc1e9006d0b3e0da8a38831308bc20a408783ca090c04381888037006c167422d803608b20abc01b02ad0e9600d83a48287006c0a1441d8036107228cc01b10d5144e00d89d08a1b006c3fb4507803621b227fc01b10c900d600d803489f7006c3e144f180362362277c01b11ad13b600d896e89cb006c43a44db803621ba26ac01b0fc1134e00d8866899b006c43b44c5803622a225dc01b113d12de00d88da8967006c43c44af803621c2255c01b1029129600d87e2883f006c20f448f8036264a246c01b13a5122e00d896c8913006c4d64487803626a223dc01b108511de00d88d488d7006c4e544658036218a231c01b139d117e00d89cc88ab006c4ea444d8036255a220c01b12e110fe00d896a885f006c472442d8036250220bc01b1285105600d8926881f006c3fa43ff803624fa1fec01b12890fe600d892c87ef006c4be43f58036265a1f5c01b12990f8e00d899087b3006c45b43d7803626521eac01b10590f3e00d882e878b006c3e343c3803624521d4c01b11d90e8600d88f88723006c488438f80361f7a1c6c01b0fb90e2600d888c870f006c48943858036245a1c1c01b12050a3614d81eb0ed9063e168828d031d0c863a8832085430a8449a40f781ee300a152c281054a01e40b6898f05b90c8620683db06410db60d2880886430f741a142bb8486076c15d419b8c2e066c55442e780ae2c4a153c79502161aea127ca3707e9069e173824e807b2e2401e4055834e015203ecad3044a01f2090c36d054e29c40078423024a2ac407c83d302422b4c0fd8b1704e60c845d740bf954e02fc54c4381820a2d521bfc1e917ad0a2622a808a84930e7c1ae8a0d051209221b6c12516a10dae0f381e913190d0e00b845f066906be536833081eb03d40d742ef863e0bba19fc29b0de90bf62ac82c0856f044c36b425d8d4e0a6c60e81d0841f2b0403c41d389be0ada0e0c1b10602070205ec3eb0bae14fa020c935008202f453f40c18aae0d64060403d832a124c01e82a303a6003c0b6816f041e263c137825d05fa12bc55a83510ace285c25a41f9977a07c4345860503f10cf600d88c2863315642de85bb147627ec40086628617090c0768082857b0e4c30a4153884604945a882a70615031e08283d9018a0a8c0638b7b057a126c0a98562862714e45d54303863a0c6413942ef824a03dc0af42ab85562952176c01b1355021e000808685730ae421542eb83ba00ca173c25f041d0b7e4f6834082cf03cc0b342cf84862642161c0a311a1059e2558167086e) (ReplayFast.packedGroup 6 0xe7c21b844508a60efc0a284a880d701c41ba849f013216d44f189f103d616f451d82cb01fe121401a806b016629240f384a713be153c21b827109fe0e5c1d1839b041d02ce038803506ea127c04c85b513c6011408a89f103d6030408f801708ae02cc2e9411f893e01c404c85bd147616d4242802b082a047c27183e280d700d403581e700e20dd424f80990b6a278c022811513e207ac4f082cb018203dc1fc815d07ee2a8c35340f7953a0fd2035c07106ea127c04c85b513c627c40f58045022a00d40ab81f30b72174451682cb027a04d412a86290c4a17f4266802b046e04f401580f7049a095c0358021152206e20abc0c1048904d601a8071093e04d40ab815d89ce0d741cf838082af00d45b18723020a118a09ac03500e20dd424f80990b6a278c022811513e207ac06083fd093e01c404c85bf079a0902050c1e70d3e16e42e88a2d0b7a187c077855904860b2407b806b01420c2a07bc2e5042a0e52063c4df020d01c600e80710a26055c2dc85d10b7a17dc02184af16022b7452b839300f20f5c2448035036a0222038c01d095e01c434f837f164200c422f8035018e0f5a038c01d0b6a16e44f18373142a24dc08a80f7026a01c420b4135891207ac25784db005e18ac060814708be00d4116813507260c6209ac1bd14da0e5a07bc01d0b6a278c49b8115142a07ac1b985bd0c3e16e4038841707be18ac22f80ef095e136c54e80c107ae00d41b5855904860b1c14d80c9000e0672038c01d03d612bc26d802b00da168c0b280f708be0d741cf86150492151427a84e900e103de0f589e1026903164bd83e281331a7c165837f164200c407f80350196091431584e7063e13fc1f18b9501ee005c0b480c503f6091c04c4157957a1a7c22f897b0ec200d20a3c4e909e60aa412c413f80da1a9c2d785a2826b01b41e686a70536168c20d85ec825303bc21e4079832a124c1cd807902522aa422189c902de0a22094c4930746158414082a502da14bc128407989260d7c569807903ed031e0638244821f00a41e68b290b6a2f1456e838681cf01bc289408180de13c2031c06f09d9016e03382a68067123c0da8020803b2af400e806309de016c122842d00da0dcc015803308d60f3434f85b513c627842cf89f113ba1a8a019cabd10d2141c33f401d80660074073805b006a07a409f85b28067010c01980fd01ce016c00e802f0c120444087803503d216cc2da89e3084a2af41ff84150ab2090c0408936821f00d42128377157a005c30b8457066a0d4453081c3025205fc0cd81990afe101c19683c107661cd4387801f0e3d039e0738033003a00bc09a855b03c2079c1fb83cf021d04d600e805b026a16ca087c201021d04d609a813f8b6a278c015806d142a167c0f581650a5504d600e80e70066109407e805b081e14341ff8415048a1a7c0f383730dfe16d42dc81a1022a27b451681eb09322cac087863b07f215fc0da8aa50231043e5958499084a0a8416683db162e0462073c033008602b600b842506ee185c22b833506a229840e1812902fe066c0cc857f080e0ecc1d8847d08ce0c0c14c8272810304541968040803b0074031c0150066109402d80430d06070c21984ff0a1a2ac403680d9079a018a00ec05b09760f1427d801d0cfe11dc1e683a500da0cf41b984990102158c1ec408180b612ec23b83cd006613ec1e2842506ee005c0cd83e10afe0e943a8806d00c70454012401d803a00cc212805b09ba133c219867f08ee12ec1d2855280b72af4019862b00c6016c1bb84250f4e04941ef8ab1081a15fc040846b05da123434f85bd0c3e2f540cd80350692123a040c0810066010c031802f00b601843158abd17aa00d409f80ac810300cc315806300b60ddc21283df166e0494206857f07562ac43d382c506e606845368b2b03d62aa41cb4063832e00cc02d8377024a10941ef840d0afe298c3d3862b157a010c2778477067a018425b855103360f640ed8bd5030d016e019837707be04945318425026a10342bf8b37075606fc3d384dd165629b45e5848080831cb41258b9b02b900ce0208abd00c6122c019844d0d2e16d44f1813700b60c8c0158a1503d61264201843f079a02ea031c05b00822af41b980630d3610b2031c05b0066010455e806303c21f4c24c8403045e051a031caff07f1016e1ef8041005e00cc0218063157a0dcc02d848b089a04dc34b81a10b6a07ac4f18937022a039a02dc37307be010401780330086018c55e805b01d202042838869163215cc2da811513c628540eb81eb021e066c2d0854a8103010402d80e907ca0f7c01780330086018c55e808103c22ea437f85b5022a278c50a81eb021e00d40ab8329065a1872040c04100b603a41f2837307be00bc019804300c62af458c85730b6a04544f18a15007607ac2a8810f02ae1a4202dcabd00b60204235405b84da0dcc1ef804103c212642018697034216f42da81eb0c3e278c02d893684db00cc0408486845f0d2c1fe414788d6121c1ff82fd03c21caa073c10f0a95016e08a810f01cd010602d826d0082051c00a822e828f09b40198abd008213bc19e84bb022e051c25b426d832e00cc19e804300ca01041f280e5014609b434783d9036a00842d885eb013612da136c03502260c14366826d0d7508be1b9822f062e14b4207422f8a5a))) (q (q (ReplayFast.packedGroup 6 0x1dba041ca0b15da004c24985d315d2063c168821f153101fe52c806480bf2bbc01f4047828e29b201fc03d000e1314072801d09e20dd41f2802b014614b425d803f07262c0430b84ef07b2017c03f8021012a045402380830baa173451d859f02e605dc57e409586ea00ac49b853b0b860f9c5e1407f86ea00f426285ad0b56173c4f18763008a0454023405f805601fc02f80210b5a2f0c00183e907ce05ec0bc809480bf1214015818102fa05d42cf85a50d0227bc120403f807a00742788007098a0dd405180e5007e00f400e84f10086001c26283750a5a12ec051805f01ca0f1427d83e5008e02142e689e3004a27c40f5814714ae2a7405084ef07b200d40898539062a1172023c3df00d208d201fc1150a76106425b4025803a00f4278842b0679005e02e8101063e00fc0af816306a604bc1ed8b16800f109400e803d000e00942788485008e0cf40d580b705720f642bc83cd002e115c25d80b30669011e012803d008e2a741ec4047804a00f427d801d09e20dd41e28007084a0f940238125013e2f5401a822d0ab20794121809d01861a1c4f18a9513e20b1c0f5829b028e282423a81550231027e09283df084a0bbc1f28035045a15640f28243013a1a1c54a82c705920a6c18080c902c201a404f80e2813b00d404e84f081871a0404ec127096d011e012803d003a13c4003802b090a0dd425d83cd0c1e0c442e1834d0bbe011c1a989f103d604fa023c03d097613ec00e84f106ea0f14212802b00da1a9c0ac85a3053604540b289f103d607541ab8359093a131c1b483ab035d00962148a73000e009400a83610086070c02383cf07ee0ae450683cd01ea1052023c485002a0d8402189d7066610dc1c9836d006a07142ac80f1048612a434285d10be6242a012c01d091229cc1eb89d7036a10dc0d282bb0069001e00e803d000e13c45778512800f001c5778a73091e031400a8361085606d404e85c2800f00f402184ef000e295c030400786be113c19a8007007a2b741ec8b01074613ec1e28425003a0094061803504a6090c02380db807a0f64021833d03e206d436e830f0dd5009601e8add07b22c041e2801d07ca010c25d83a5079a01b452b833d059e009404f811500f21b3a062c42905d902de0f884c2816704943a8409982d209dc1548202806f078c06d803680eb0e4c256854f025101ae24281e913e501061cc81bc807b00740208099016602dc07080a3007a0f5c24481b5042d00f6020806b013202dc05180b306be007402180c507ee2bfc1fc803d00e90316020806b013202dc05180b308560b3c2e185b70d3e030656c83e2816f0074276844d06ea150a059c09900d6007415540a581460d7c56e83d7040e022204cca5700d502260e9803480d70104044848b025616d44f1806b02e2026409a82ec81330074215851280d70224035848f003a144c020848b025616e42e885b513c62bfc216837501de0f9401780a30ae627c408a81eb07be14dc01a811315ce0c2a044c06b01de0f9400e8041005e010c04484ed025616ec4fd805f0146029401a81130d7602641eb8b9b16bd029600e8455003a01042768aff082e04ac2dd89fb0b6a278c30c83450149026630b8393121a1152044c06b01120264020802f0d3e16d44f183e502160dd4052ca850143216429b409981120dd403580ef07ca010434f85b50b7e09044f183cd013200bc0218a9d0c42079c1f58415016e14f204cc375085615cc1fc82a317c10226035827b006901ae00e8041005e00ac035808908be10fc1ba84e701c204ac2da85b913c628b42e88a9d07c614f40518573055e07ac010811507fe0f7c2ab811315ce2a42044c35d073e0ccc0038b7d08a6111421b8041149e007404483d707d60f541e7837501c215cc08a8117049218540db841481130d741cf8333000e0104017804300be079c59085bd0b7228ec2fb85d1011202640508485160612a2050c01d095e306a04cc01d09b609fc07f408986ba00d42b680a303d901d6103803480e30e6c0de406b8082122c23580a3073e0d74283886916fa03dc1998445040e001c60d8034808301ac0208035011208440e980ff0a0e01c4235835d084e01d2038c089008200d403581d300e2141c10880ff06ea03bc34f85730b6a04544f189e113e207ac060825d08590226020803500d601c404480990856170c2db869f01ee2b74062408980d601c41ba808913ee0bb2044c07102e2010401a801d00862c0429480890856076455d408988f601e2020c06b005e010c15680b3023e16f42dc85f70ba2010403082ed01322c0456e835f0486078c1c983a303da02241298566808301c41ba806b0166047c2da89e3008a04544f881f303d616e42e885bd0c3e17dc050813d01fe0ab40a281710486078c52b851909a60104235835d084e2df40f684370d5a029443f818b0cd6007c20e87728083141c0f1824302e203b4156802f07ca155419682c70536109450480410222051c1ef8aa904f2032404f80690615051652b8135953a123a08fc69f0ebe026452b80f7891e293c23540b380e210ac4f282ea814301ac01d8a57091902661768add07ed01ae03882cb013201ac2a680f7007502660388485027a0b2c07f849f013216f451d806b03d202cc1ba85b513c627c42a681f30c3e118c11984cd014102ce1ae842716fa) (ReplayFast.packedGroup 6 0x9da04ec22905ba00d204cc245074902560a082fb05e9011e2c28139008d022e22b87c480eb115425b84850052279a02fc0751601017656e8aa10091011e17f805280832af402c400180022bbc0154039800200ac00383f3000e00044d1802a8003000453980488003021c0208023090a0074562808b072600e401a855903ca28140788c0909520174000868500be014201ccac50726007400a8041004600e402880e5008e0092045cac5072600742fa85f30aee1a1404580350ab20794254408b802a00e454d805114d201c2020c1b5010e0f9404580410069022e108836c810f1a0c003405f8ba2017a020c007177a1a1400e85f30081021628881928107154420c816b0e6e0b5c3c7407f8a9a00d2001c003021d01f600184d480e7000c2524071800610ba02cc0030785014600183a88093000c1d0404580060e3a021c003071900f600183888057000c1c3402580060e12011c0030705007621b89d6803718f455e813d00de0294278401785660d1c15f401381ca03341ff40078722000e00b8007003a117c00180250026005e34180030046007401e84f10356293c1ec4003802e1a0c001401781fe000c01e835d073e18541e28249066615142a08b4280070074003845f0006004e003803d08ed000e0098003000e03fc2438007004629cc1f1803503ca13fc09e801d06c2005435c8a05141a217c2798ac50036043414e83db01460aa4234871103a20ef4112821f08fd004e0038487085210fa001c00301fe001c24384ff087e109400b40039536001c1ff80030086004c01582af0b86171451685cf00da033458a809c8087001c1f14003855e170c2e28a2d0056028c01085cf00da033400181750ec501060f288ca804b008c00381ab14e60f8a011c051000e00f4038847709de0d8c011856b073e1852011c03d003a13c4011833d008200942e48a43098a07c45d38034808300f4003847704fa010c0118061003a13c40b8897b006a094c0224023800e00f423b8041098a13ec090803d009204540038477008213144bd8035048609f41b183c509f600ac25d806d00b2003c0b2816f0b3e09a427e85cd0abe0af4011405989260f6c2138363020e073c03e81fd16e9012601e800708ee010426284fb12f600d409084bb009205940634049803a00f42788375005601b406b85a30b8a1774024828d0169010601e84b7008212ec08b813d000e11dc1e98059006a0c240a18035000e00f423b8171008604240d982430e4e0c9c38b4059800e00f45fc84768083001c01e8477078a13ec020836309be0162038caef000e11ac0388b0b085901c600a800708d601b400e851306ea01443a786c1006a032c081824309162c3c3cb876280a3001c01e8071003a014423584ef0a26004c039848b10aa10b4157807100a2001c235803d09de004c42a842d00da0d9455380cb02d201cc24585c30b8a173c516809c80e701c401e805109de001c578846a80a30074003803d008601fc23b84fb078a0d8c2498073010601440438451096901462138a1315d20bdc0b484f900a211240428721062606b407c822504462f7a041c007007a01fc23b801d1426010c041805106fa0c4a041c07f007a001c23b8073078a13ec04384210105021e24985650abe233c27e8a210379020e57483631242021c154810880e705a41b183c509f615ac1408073034501fe00e804300fe020c01a407f9416004c00e8043055a01fc02e81a680ff282c021849306ce01fa043ca21023a288422d824e810b13cc24d8a2480e713e42758449092101c600380c1091d017e0518084808f149c4864027893e084409e83e5065a0ca430d8873004d00fe1ee854706b5001e003803e808b090c06d4007800e01c4022804700be1214191806d079a0dd401583110482183c2d185c30bc205944f8833f0d4d01c6023807100e6017a038c04500be028c0238ac5072629cc0c4818307f901160388045008d01c654d803500e2084407f801d09560d8400a83df00be281454e8a0d10be0a741f584f30552267c1ed824303ca11a424b80950ea6101419d875480e712141ba845880e301c401a8073000e010c0328071008e001c22683e50cb60114086407380e61a044f1842b008d01ce0238bbd00bd01c6021836c808f00740388047082d01c600e83cd000e132c2764069970e1152023c069003a001c01f8a9b006a017c24f83e5008e077c2444047803a00fc25784db00e22ee454c8517008d01c600e803f09b612bc0b48b9900e206f41ef81bb026201cc15483610c7101c601f801d02d22a6c009813b0a2a12bc26d804786c201c4560804680d3007401f8a9b006a017c2ac849f07ca0f5c0f28243053a0cb43ad404788960262022c05f013e00d40fc80ff01d6156401f80430436281456283a3072601c44eb8015006a0dd454e80690362087c21b80a3004216b42d585cf0be2278c0438045079e04540234069888a2a74038803507be007405180a1010a022c034824300220f3c5368ac105520f6c0e880c903fa08940988bc713fd028621b848516e6175204fca9b007d02760518b070ec5017e01f8a7300be123c00e805f0a260dd4003848b0382017c00e8513000e122c1ba850710d200fc54d803501d60d8400a8a0d10be0aa456280a304860e4c04585cd13c61a740e840958eae07443b582210562)) (q (ReplayFast.packedGroup 6 0x13740114025976a0002011c001004a084407f8205004612641068a8908ce0dba011c001038e0814113800106360de400d818480230044011403d800201bc1eb40238006008c07e84b708ee000c262803d09de006c25d8b870cba278401183cd01a6000400d84bb126a0a6c05c8964807b00040268abd15de008e04080008037000c0008023003600f41ae8b0b149e020401c83d7040e1c1c01a403d80de000201dc2d30076165c2c9878080771e0c2cc87988037006c011c1ef0001006e000802b003618f4000802300c60394040898b163211542dd8551083227ec1f883930c2e0f5c0f38097086e07fc19b800508f1006e00d80008073000405180628037006c031402b800210fc4c5845e804b000403780d5095d008e0738000802318f400040078002000c0a08c0f0c590006008800101fa001a000c0250086028c000803908322a6c03884bf0179000601c841900022af40158551007a03a41a58a7500460f344878070807300e40008abd07ca0cb409e802b004601941948872807300d41848001157a0f94196813d005615440518521157a00ac0f28689009100460008007002201640008039007a001c242835d073e022c30a80490a9e14d2008cad90055000602080250076000401e8043163203a42dd89fb121a0e4c008404380060142020c0590076000401e8a49004900ee0158001007a0f940018051163216e451685d115ba2c0402e80490726008c05181d309a100060008058801f04cc03b40098a1e0ce2001c03b008a00f4004800f006a2f5403880dd079a00a40218023006216f42da8a430006010402c802b015a078402480bb036a2ada001c0dd006216d41e6802900e612e45e28003005601e4580404380e203741e6802900da074c01580af00b22f142da85b3153a079c024400f8076003c0158a570076003c0158045007a00240798023006200942de830715ba290c10e8048801f00ec022803d001203cc28f85b513c216f430f8a3b0b7207a42ac8029008601f402a8023153a012412182c9058e0a6c171805f00b21264100813f03aa01c4007888080bf00a45e2806b07960f341e4843908760a7a02ac03b008a00f400481e90ab20844030805500760024022803d01e6147c2de8a3b0b7627ec0b34055855a0644024404580760114039800108660162008c6170091002601d8055000e021c00480fd00b1002601d803d004a0024015835d073e017a004c4b9007625ec509827d006a01240f1825304862b4c3b6800f001205bc0d4874d00221d7425e875680bf0e0403f405580aa07ac01d8007004a0f4c2118087007a017c03a8035020a17fa03ac03b0402016452b854d0055017e01d803d004a008c030805f02a600d403887d10b7a290c049405f8076108c1e9810512f60fec015854f03c2294c241848510ae016202ac03b069e0d441a98601000d00ee1aa8be7084a00ec292809f025a0de402a84f307ba00fc2a3858115be140427080a71402097c234832e80ab0d5401d82fb0a4a027c2c28a5d05fe00140068b3b141900ee0cf8055025a0d54212875117ce00ec2708aef00be11dc4fa835905ea2ac404f837906420f841f18099000a06d40ec84d7179207d42de405f80aa0d540cf842513ea0f7404f812d1562046c5f3803b09c2110c3a88aef08160e9c1e3835905ea0de419083e1035e0264002800907262aa45e4843503d6118402f807509760f641b8802d036a01b41a086310c6a18dc2e78a430aba086203ac3c7006216ec4fd83ef0a9e28da02fc455082e13c402f83d680ab0d540cf842513ea0f740968be7007613843a88aef08160e9c1ac82f5090e12241fc833d06e2027c09684251562046c221837907c206bc0048aa9086a11840508b2880770d540cf812d084a102c4fa83c706b20bd43a88ab117ce046c04f837900aa121c01d848907f200b403a83f7014a0bb45e2868107c22f9400a81e70679029604f812d084a2ac425889f480eb0f741a14055825a109420589f507ba1d4408d809f06860d540cf842505ea015420b812d0816117c22a89f507ba0f1c3a88ab10236027c1eb805f09e20b9c0028a0c80bf00b406e8b290b6a16e42e88a6d035e0e4c1d8806d0c9e27f4094854f047d01560cf842513ea0f1c1ac82f500ea01540da83e3082a00b405283d9165216d45e2805f091d029621289f506b204b43a88ab1013e0de4173800507c101d621289f507ba04b4205811b0ea2027c1a1405586aa04b4212840b075a01d40658055014a09ac05483b7086102a6065819f025a109420583ad05ea2ac404f815b05c2015c1818608814b01d4054812d084a102c1d68ab1013e0292054c0cb033e109417a812d0152056c1708057063a182202ac12d084a2ac45f3809f06f2130402a80a9051e0b8203ac355033e04b4212840b075a27d41ee83c715622f9c04f8379027a02c42608055052e280c1478057045612dc1fa81d906e201d4258848c81631cec3a2871d0e9602c43a482d90e7e02cc20f82e90cda1d0435282d50a3615c42988746816716342c887470e86142416d40b18b120bc45a7841e813f0d54096823b04b6099413384f7011a03fc3d385850422103c272842513ea0d6404f81c907aa06d439d87450e821d2c05885910b121c743a1874905ae0c9202ac05504e502961bc8a0081430b7c2da409f8476) (q (ReplayFast.packedGroup 6 0x1ff402581cc800700242594001800200140048003005e019c01e80070132042c36684410092028c14886ba800b0024005813d000a019c00a8361002e12cc2728a0c800b0004004800b08c6001457784b7163216e42e8800707fa306453440058012002c002813d140a12dc24681e1001e00f400c8011015614cc145800c801f0024002800b140a12dc24681e101461af2006c0090016001418286e70dbe2efc36d400b80061104004c001000600f4005800d00ce2bbc1b0801503260214004400b8006006c005802300ae003c1478089008e00c4029401b8082006c007801d08e606342388575005a1494002801b061a00340268811013a10cc17d401d93ae00b200dc00f001a007423889d70035007600e8005001e06c401d847313ae1e0c3be8051003e0004002846b02d6000c245401d882600741c983b9075e0eec0008777001e1e0c3c087790e2a0244010846b06761dfc23789d70efa014414289fd0d420f243284021800a06c419d877f08de275c3be8051003f128417c8696803b0034562801a801f000c007801d003e0034010803b011a019c5778061002a0d840154021801e007400f8525001a019c00a83610042009c1328a0c803f00342c3808d00ce2bbc030802508650076023800b001a019c009c01506c2005c506400f801a003c009814f0069004e000800d001e004c0a6804d02a2052c0218099003a00a400f82130e3100a638787090b2e1c3200ec7350e5e165c399401380820034009806706c20054019801c8027003c02280128037000c033400f801a000c01c80290a4600b400a89d706c2142c01982fb0036004c007826507be00fa019c07d005500b60018067001900a60018041006e004c00e805900fd00764eb846d0051004e0008003000a148c0068061003a004c1868067002a0d8400b804f00aa00b4019842c80ab0004086807b013d013e0008465141900b61b0802c80670ad4041402d879a0014051806d0136179c2f48a8d0b9e28b428e80bf006500760008061087e13b42458323090a154401683cd01b22f1439c86810216007425140418006003401ccaef00cd00de1ef8093076a00da01ac293012d00c60b48072804f006c24c8400803700842c24011809e0a52006c003003600345778005004e00e418680e5000200f4003810b00621b34156804900220a1c14986c70d960a0c36a4027801a2bbc000800701322e9200dc001001a0014001843f061a028c013800115de11dc21f80e1157a00140ee81d9006a0f8c5098b89021608e4366808104621f9a006c001003611ac0028a0508ee0784372800d00c1009e37080410d79006e5028005003613bc0018acd0915006e2a88a050006006c01c84c501de291c242800d09d9006e2a8800501ca10641a5830d0146009c4ed83cd014212ea006c01b001a01da028c00108ee1544277400b84c609bc02a40018d0610841e98003007a03f40288ad900c2019c000870106ba0e7c2ff81090016185416b87050b221bda028c05100061102028c0050d060d741cf8a4d096e0b0c1fa4049810e0152008c0870021011e12d826500a901060448291015500c609e803080571494015403f807a0e2a01cc095000900de01e8410805301bc01c400f87be003a010c03d007d005e01e899e80230a3c02a400b807e011a002c0050006017a002c005157a01ac010813d002e019c00c800b00e2303c03a400b80ca010458c85bb13f617ac2dc85d10b6a278409e806701ca028c008805d021602ac14885fb15662e1c353808f0015005e03180ff0865002e1e6814907da09d400b40058042019409e800b15de0d7c0208067163216e42e88b01089e0e4c19a8a69000a01e402e400b804201ac09e802900920084035806900ca028c0458051006e0e4c005805d005a0f3429f8bc50b99002e0348485004204f40058067000d002e01080650146275c07d8437001500a635c80690042019409e804100ce00a458c85b5000e138c02e404986c2019c003810a806f01a40358485004201940728ac50662010421b866e80431a0c03180ff006e0104024805d00da0334016835d025616e42e88a2d0b6a028c0108a91149a0142024c35d00b604f40248b0b00cd0126022803d00ea072c0244095826e1312000c0950001011e02380008143140c000400f801e000202dc60d00010046008805a813f004424a40978022287a005c0110015024e17a800081130044130408785e60002040c011107d013e027800080ff000400888a680fb111c00040198032000203ccbf1000101de522800080eb0504000407384120002038c62d0001019e00880668097012c000406f86f60002035c01105d901a6008848880cb00442434063802211ea030c01109c1017e008844c80bb00441fc40598416000202bc01106510156008832a80a700440e4405180220fda026c057000101260298000808b04cc000404382460002020c011067900f61bc8000807313640004037873a0002018c01106520f4406f40238022097c2bd401b8bca0002008c0030002004401180628023004400d80410046105a015c0010a922c12008c04100562af456e83d70112004401b85b90ba20342015c0230056004406780310b72174451685b5005200e403680211522293c01e402b8022033c0208513006216ec4fd8069005501064c580008047) (ReplayFast.packedGroup 0 0x9000212dc50280050006004a002c23b047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19892 : (runProg 6 (evenMask 217) (s19892,get4 s19892 0) p19892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h35 h38 h47 h56 h68 h74 h85 h86 h98 h104 h108 h111 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u3 := (R u35 (R u4 (R u1 Z92 1) 4) 35)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u100 := (R u116 (R u108 (R u98 Z1858 98) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19892 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6294,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1178 85),(R u111 Z2411 111),Z3546⟩,⟨⟨(R u10 Z471 10),(R Z6706 u128 128),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u27 Z1402 27),(R u116 (R Z2699 u100 100) 116),Z3810⟩,⟨⟨Z711,Z7107,Z711,Z711⟩,Z1606,(R u57 Z2950 57),(R (R Z4885 u8 8) u56 56)⟩,⟨⟨Z898,Z7509,Z898,Z898⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u111 Z3253 111),(R Z5747 u56 56)⟩⟩,⟨⟨⟨(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),Z6341,(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8)⟩,Z1235,(R u111 (R u108 Z2462 108) 111),Z3604⟩,⟨⟨(R u10 (R u4 Z567 4) 10),Z6926,(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,(R u85 Z1475 85),Z2771,Z3858⟩,⟨⟨Z751,Z7301,Z751,Z751⟩,Z1649,(R u57 (R u27 Z3015 27) 57),(R Z5089 u86 86)⟩,⟨⟨(R u27 Z947 27),Z7637,(R u27 Z947 27),(R u27 Z947 27)⟩,(R u108 Z2155 108),Z3319,Z6030⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),(R Z6462 u104 104),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1307,(R (R Z2567 u34 34) u52 52),Z3670⟩,⟨⟨(R Z665 u69 69),Z6971,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1516,(R Z2829 u56 56),(R Z4739 u8 8)⟩,⟨⟨Z796,(R Z7374 u104 104),Z796,Z796⟩,(R u35 (R (R Z1791 u3 3) u33 33) 35),(R u121 Z3136 121),(R Z5359 u56 56)⟩,⟨⟨Z1026,(R (R Z7711 u104 104) u128 128),Z1026,Z1026⟩,(R u108 (R Z2271 u100 100) 108),Z3382,Z6058⟩⟩,⟨⟨⟨(R (R Z402 u68 68) u104 104),Z6526,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,(R u91 Z1381 91),Z2594,Z3745⟩,⟨⟨(R u10 Z682 10),Z7054,(R u10 Z682 10),(R u10 Z682 10)⟩,(R Z1552 u86 86),(R (R Z2909 u104 104) u128 128),(R (R Z4802 u8 8) u86 86)⟩,⟨⟨Z828,(R Z7436 u104 104),Z828,Z828⟩,(R u101 (R u98 Z1938 98) 101),Z3193,(R Z5452 u86 86)⟩,⟨Z1111,(R u101 Z2320 101),Z3449,(R Z6139 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6302,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1188 85),(R u111 Z2430 111),Z3570⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z6889,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,(R u91 Z1422 91),(R u37 Z2708 37),Z3816⟩,⟨⟨(R Z718 u74 74),Z7116,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1622,(R u121 Z2973 121),Z4910⟩,⟨⟨(R Z908 u2 2),Z7516,(R Z908 u2 2),(R Z908 u2 2)⟩,(R u57 Z2076 57),Z3267,(R (R Z5770 u56 56) u100 100)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6355,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1250 u86 86),(R u57 Z2490 57),Z3616⟩,⟨⟨(R u108 Z610 108),(R Z6938 u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u85 Z1493 85),(R Z2778 u38 38),Z3866⟩,⟨⟨(R u111 Z757 111),Z7314,(R u111 Z757 111),(R u111 Z757 111)⟩,(R Z1656 u128 128),(R u121 (R u91 Z3041 91) 121),Z5118⟩,⟨⟨(R u91 Z977 91),(R Z7661 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2193 u44 44) u47 47),Z3341,Z6041⟩⟩,⟨⟨⟨(R Z326 u3 3),Z6482,(R Z326 u3 3),(R Z326 u3 3)⟩,Z1351,Z2574,Z3694⟩,⟨⟨(R Z670 u69 69),Z6980,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1526,Z2841,(R (R Z4753 u8 8) u86 86)⟩,⟨⟨(R Z803 u8 8),Z7399,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1881 37),(R u121 Z3143 121),(R Z5413 u56 56)⟩,⟨⟨(R Z1036 u68 68),(R Z7732 u128 128),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u37 Z2281 37),Z3388,Z6078⟩⟩,⟨⟨⟨Z406,(R Z6618 u104 104),Z406,Z406⟩,(R u91 Z1385 91),(R Z2646 u99 99),Z3756⟩,⟨⟨Z686,Z7070,Z686,Z686⟩,(R u27 Z1560 27),(R u121 Z2931 121),(R (R Z4811 u8 8) u86 86)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7443 u128 128),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1958,Z3203,Z5587⟩,⟨Z1115,Z2335,Z3471,Z6233⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6318 u104 104),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1201,(R u111 Z2434 111),Z3579⟩,⟨⟨(R u27 Z522 27),Z6898,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1426 91),(R u101 Z2734 101),Z3830⟩,⟨⟨(R Z722 u74 74),(R Z7146 u104 104),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1629,(R u121 Z2978 121),(R Z4953 u86 86)⟩,⟨⟨(R Z931 u86 86),(R Z7540 u104 104),(R Z931 u86 86),(R Z931 u86 86)⟩,(R Z2112 u97 97),Z3274,(R Z5849 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z6378,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,(R u57 (R u27 Z1258 27) 57),(R u121 Z2516 121),Z3644⟩,⟨⟨Z621,(R Z6945 u128 128),Z621,Z621⟩,Z1502,(R Z2802 u86 86),Z3880⟩,⟨⟨(R u111 Z763 111),Z7340,(R u111 Z763 111),(R u111 Z763 111)⟩,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R u116 (R u108 Z3092 108) 116),Z5146⟩,⟨⟨Z989,Z7675,Z989,Z989⟩,(R u108 Z2252 108),Z3355,Z6045⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z6492 u128 128),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1357 u74 74),(R u116 Z2580 116),Z3716⟩,⟨⟨Z674,Z6989,Z674,Z674⟩,Z1532,Z2854,(R Z4762 u8 8)⟩,⟨⟨Z812,Z7408,Z812,Z812⟩,(R u101 Z1891 101),Z3172,(R Z5432 u86 86)⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z7815 u104 104),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,(R Z2299 u47 47),Z3415,Z6106⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z6624 u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1390 91),(R u116 Z2686 116),Z3778⟩,⟨⟨(R u10 Z690 10),Z7079,(R u10 Z690 10),(R u10 Z690 10)⟩,(R u27 Z1572 27),(R u121 Z2937 121),(R Z4831 u8 8)⟩,⟨⟨Z883,(R (R Z7467 u104 104) u128 128),Z883,Z883⟩,(R u37 (R u35 Z1970 35) 37),(R Z3207 u128 128),Z5606⟩,⟨Z1158,(R Z2355 u38 38),Z3489,Z6246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z6337,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1224 u8 8) u56 56),Z2451,Z3598⟩,⟨⟨(R u91 Z550 91),Z6918,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1446,(R u101 (R u85 Z2742 85) 101),Z3839⟩,⟨⟨Z735,Z7293,Z735,Z735⟩,Z1635,(R u121 Z2982 121),Z5077⟩,⟨⟨(R Z935 u86 86),Z7554,(R Z935 u86 86),(R Z935 u86 86)⟩,(R u108 Z2144 108),Z3283,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R Z6398 u128 128),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R u121 (R u91 Z1284 91) 121),Z2548,Z3661⟩,⟨⟨Z642,Z6953,Z642,Z642⟩,Z1509,Z2806,Z3891⟩,⟨⟨(R u111 Z770 111),Z7347,(R u111 Z770 111),(R u111 Z770 111)⟩,(R u98 (R Z1763 u97 97) 98),(R u57 Z3112 57),(R Z5188 u56 56)⟩,⟨⟨(R Z1011 u52 52),(R Z7687 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z2261 108),Z3375,Z6053⟩⟩,⟨⟨⟨Z382,(R Z6504 u104 104),Z382,Z382⟩,(R u27 Z1377 27),(R u98 Z2584 98),Z3724⟩,⟨⟨(R u10 Z678 10),(R Z7014 u104 104),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1545,Z2858,(R Z4767 u8 8)⟩,⟨⟨Z818,Z7428,Z818,Z818⟩,(R u101 Z1901 101),Z3178,(R (R Z5439 u56 56) u86 86)⟩,⟨Z1107,(R u101 Z2311 101),Z3441,Z6124⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R Z6628 u104 104) u128 128),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u27 Z1398 27),(R u116 Z2695 116),Z3789⟩,⟨⟨Z701,(R Z7087 u104 104),Z701,Z701⟩,(R u91 Z1591 91),(R u121 Z2942 121),(R Z4857 u8 8)⟩,⟨⟨Z888,(R Z7487 u128 128),Z888,Z888⟩,(R u111 (R u101 Z1999 101) 111),Z3211,(R Z5728 u56 56)⟩,⟨(R Z1174 u21 21),Z2378,Z3496,Z6270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33),Z6295,(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33),(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33)⟩,Z1182,(R u111 Z2416 111),Z3550⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z6710 u128 128),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,(R u27 Z1403 27),Z2700,Z3811⟩,⟨⟨Z712,(R Z7110 u104 104),Z712,Z712⟩,Z1616,(R u57 Z2951 57),(R (R Z4890 u8 8) u56 56)⟩,⟨⟨Z901,Z7510,Z901,Z901⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u111 Z3257 111),(R Z5748 u56 56)⟩⟩,⟨⟨⟨(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8),Z6343,(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8)⟩,Z1236,(R u111 Z2465 111),Z3613⟩,⟨⟨(R u10 (R u4 Z576 4) 10),Z6932,(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,(R u85 Z1481 85),(R (R Z2774 u38 38) u56 56),Z3859⟩,⟨⟨Z752,Z7304,Z752,Z752⟩,Z1653,(R u121 (R u91 Z3029 91) 121),(R Z5091 u86 86)⟩,⟨⟨(R u27 Z951 27),Z7640,(R u27 Z951 27),(R u27 Z951 27)⟩,(R u108 (R u98 Z2157 98) 108),Z3321,Z6032⟩⟩,⟨⟨⟨Z300,(R Z6464 u104 104),Z300,Z300⟩,(R u10 Z1324 10),(R u116 Z2568 116),Z3689⟩,⟨⟨(R Z666 u69 69),(R Z6974 u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1518,(R Z2830 u56 56),(R Z4744 u8 8)⟩,⟨⟨(R Z798 u8 8),(R Z7375 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u35 (R u4 Z1825 4) 35),(R u121 Z3137 121),(R Z5369 u56 56)⟩,⟨⟨(R u116 Z1028 116),Z7720,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u108 Z2272 108),Z3384,(R Z6070 u104 104)⟩⟩,⟨⟨⟨(R Z403 u104 104),(R Z6606 u104 104),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u91 Z1382 91),(R Z2616 u52 52),Z3746⟩,⟨⟨(R u10 Z683 10),Z7056,(R u10 Z683 10),(R u10 Z683 10)⟩,(R u27 Z1554 27),(R u57 Z2916 57),(R (R (R Z4803 u8 8) u86 86) u100 100)⟩,⟨⟨Z829,Z7438,Z829,Z829⟩,(R u101 Z1939 101),Z3194,(R (R Z5460 u56 56) u86 86)⟩,⟨Z1112,(R u101 Z2322 101),Z3463,(R Z6140 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6303,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1190 85),(R u111 Z2431 111),Z3572⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z6890,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,(R u91 Z1423 91),(R Z2722 u21 21),Z3817⟩,⟨⟨(R Z719 u74 74),(R Z7117 u128 128),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1624,(R u121 Z2974 121),Z4912⟩,⟨⟨(R Z909 u2 2),Z7519,(R Z909 u2 2),(R Z909 u2 2)⟩,(R u57 Z2083 57),Z3268,Z5840⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6358,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R Z1251 u86 86),(R u57 Z2497 57),Z3619⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z6940,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,Z1496,(R (R Z2779 u38 38) u56 56),Z3868⟩,⟨⟨Z758,Z7332,Z758,Z758⟩,(R Z1657 u128 128),Z3052,(R Z5123 u56 56)⟩,⟨⟨(R u91 Z979 91),(R Z7664 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u111 (R u108 Z2197 108) 111),Z3351,Z6042⟩⟩,⟨⟨⟨Z332,Z6484,Z332,Z332⟩,(R Z1354 u74 74),(R u98 Z2577 98),Z3696⟩,⟨⟨Z671,(R Z6981 u128 128),Z671,Z671⟩,Z1527,Z2843,(R Z4755 u8 8)⟩,⟨⟨Z805,Z7400,Z805,Z805⟩,(R u37 Z1885 37),(R u121 Z3144 121),(R Z5414 u56 56)⟩,⟨⟨(R u85 Z1083 85),(R Z7805 u104 104),(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R u37 Z2284 37),Z3390,Z6090⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R Z6619 u104 104),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u91 Z1387 91),(R u116 Z2674 116),Z3758⟩,⟨⟨Z687,Z7071,Z687,Z687⟩,(R u27 Z1564 27),(R u121 Z2932 121),(R Z4813 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z7462 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 (R u35 Z1959 35) 37),Z3204,Z5593⟩,⟨Z1148,(R Z2351 u38 38),Z3472,Z6234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6319 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1202,Z2435,Z3591⟩,⟨⟨(R u27 Z531 27),Z6899,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1427 91),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨⟨(R Z723 u74 74),(R Z7149 u104 104),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1630,(R u121 Z2979 121),(R Z4964 u86 86)⟩,⟨⟨(R Z932 u86 86),(R Z7543 u104 104),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2117,Z3276,Z5860⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z6380,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,(R u57 (R u27 Z1267 27) 57),(R u121 Z2519 121),Z3645⟩,⟨⟨Z631,Z6947,Z631,Z631⟩,Z1504,(R Z2803 u86 86),Z3881⟩,⟨⟨(R u111 Z765 111),Z7341,(R u111 Z765 111),(R u111 Z765 111)⟩,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R u116 (R u108 Z3098 108) 116),(R Z5150 u100 100)⟩,⟨⟨(R u4 Z992 4),Z7676,(R u4 Z992 4),(R u4 Z992 4)⟩,(R u108 Z2253 108),Z3359,Z6046⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6501 u104 104),(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1358 u74 74),(R u116 (R u98 Z2581 98) 116),Z3719⟩,⟨⟨Z675,(R Z6991 u128 128),Z675,Z675⟩,Z1533,Z2855,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z813,Z7409,Z813,Z813⟩,(R u101 Z1892 101),Z3173,(R (R Z5433 u86 86) u100 100)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z7816 u104 104) u128 128),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,(R u111 (R u101 Z2304 101) 111),Z3417,Z6110⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z6625 u104 104) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1393 91),(R u116 Z2688 116),Z3783⟩,⟨⟨Z691,Z7080,Z691,Z691⟩,(R u91 Z1584 91),(R u121 Z2939 121),(R Z4838 u8 8)⟩,⟨⟨Z884,Z7476,Z884,Z884⟩,(R u37 (R u35 Z1971 35) 37),(R Z3208 u128 128),(R Z5610 u100 100)⟩,⟨Z1167,Z2374,Z3491,Z6248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z6338,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1225 u8 8) u56 56),Z2455,Z3601⟩,⟨⟨(R u91 Z554 91),Z6920,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1447,(R u101 (R u85 Z2745 85) 101),Z3840⟩,⟨⟨Z738,Z7295,Z738,Z738⟩,Z1643,(R u57 (R u27 Z3003 27) 57),Z5081⟩,⟨⟨(R u27 Z938 27),Z7564,(R u27 Z938 27),(R u27 Z938 27)⟩,(R u108 (R u98 Z2145 98) 108),(R Z3286 u56 56),(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6400 u128 128),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 (R u91 Z1293 91) 121),Z2559,Z3663⟩,⟨⟨Z643,Z6956,Z643,Z643⟩,Z1511,Z2819,(R Z4733 u8 8)⟩,⟨⟨Z771,Z7350,Z771,Z771⟩,(R u35 Z1773 35),(R u57 Z3118 57),(R Z5204 u56 56)⟩,⟨⟨Z1016,(R Z7706 u104 104),Z1016,Z1016⟩,(R u108 Z2262 108),Z3376,Z6054⟩⟩,⟨⟨⟨Z387,Z6510,Z387,Z387⟩,(R u91 Z1378 91),Z2585,Z3741⟩,⟨⟨Z679,(R (R Z7015 u104 104) u128 128),Z679,Z679⟩,(R Z1547 u86 86),(R u116 Z2886 116),(R (R Z4784 u8 8) u86 86)⟩,⟨⟨Z825,Z7431,Z825,Z825⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3180,(R Z5441 u86 86)⟩,⟨Z1108,(R u111 (R u101 Z2313 101) 111),Z3443,Z6126⟩⟩,⟨⟨⟨(R u10 Z460 10),Z6662,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u27 Z1399 27),(R u116 (R Z2696 u100 100) 116),Z3791⟩,⟨⟨Z705,Z7089,Z705,Z705⟩,(R u91 Z1592 91),(R u121 Z2944 121),(R (R Z4859 u8 8) u100 100)⟩,⟨⟨Z892,Z7501,Z892,Z892⟩,(R u101 Z2000 101),(R Z3234 u47 47),(R Z5734 u56 56)⟩,⟨(R u85 Z1175 85),Z2379,Z3508,Z6272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6296,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1184,(R u111 Z2426 111),Z3551⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z6886,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,(R u27 Z1404 27),(R u37 Z2703 37),Z3813⟩,⟨⟨Z713,Z7112,Z713,Z713⟩,Z1620,(R u57 Z2954 57),(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R Z904 u2 2),(R Z7511 u128 128),(R Z904 u2 2),(R Z904 u2 2)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z3259 u128 128),(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8),Z6353,(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8)⟩,Z1237,(R u111 (R u108 Z2468 108) 111),Z3614⟩,⟨⟨(R u10 (R u4 Z579 4) 10),Z6934,(R u10 (R u4 Z579 4) 10),(R u10 (R u4 Z579 4) 10)⟩,(R u85 Z1482 85),(R (R Z2776 u38 38) u56 56),Z3860⟩,⟨⟨(R u111 Z754 111),Z7308,(R u111 Z754 111),(R u111 Z754 111)⟩,(R Z1654 u128 128),(R u121 (R u91 Z3038 91) 121),(R Z5093 u86 86)⟩,⟨⟨(R u27 Z954 27),Z7641,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u98 Z2160 98),Z3327,Z6038⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),Z6470,(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,Z1329,(R u116 (R u98 Z2570 98) 116),Z3690⟩,⟨⟨(R Z668 u69 69),Z6976,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1524,Z2834,(R Z4751 u8 8)⟩,⟨⟨(R Z799 u8 8),(R (R Z7376 u104 104) u128 128),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1879 37),(R u121 Z3138 121),(R Z5399 u56 56)⟩,⟨⟨(R u116 Z1030 116),(R Z7722 u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 (R Z2275 u100 100) 108),Z3385,(R Z6071 u104 104)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),(R Z6608 u104 104),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,(R u91 Z1383 91),(R u116 Z2621 116),Z3747⟩,⟨⟨(R u10 Z684 10),(R Z7060 u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u27 Z1558 27),(R u57 Z2926 57),(R (R (R Z4809 u8 8) u56 56) u86 86)⟩,⟨⟨Z830,Z7441,Z830,Z830⟩,(R u101 Z1940 101),Z3201,(R Z5462 u86 86)⟩,⟨Z1113,Z2329,Z3469,Z6158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6304,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1194,(R u111 Z2432 111),Z3574⟩,⟨⟨(R u27 Z515 27),(R Z6893 u104 104),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u91 Z1424 91),(R u101 Z2729 101),Z3823⟩,⟨⟨(R Z720 u74 74),(R Z7120 u104 104),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1626,(R u121 Z2976 121),Z4914⟩,⟨⟨Z924,Z7520,Z924,Z924⟩,(R u121 Z2096 121),Z3270,(R Z5847 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6370 u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1252,(R u57 Z2499 57),Z3620⟩,⟨⟨Z618,Z6943,Z618,Z618⟩,Z1500,Z2800,Z3875⟩,⟨⟨(R u111 Z759 111),(R Z7335 u104 104),(R u111 Z759 111),(R u111 Z759 111)⟩,(R Z1658 u128 128),(R Z3074 u52 52),Z5125⟩,⟨⟨(R u91 Z980 91),(R Z7665 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u111 (R u108 Z2203 108) 111),Z3352,Z6043⟩⟩,⟨⟨⟨(R Z347 u69 69),Z6486,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1355,(R u116 Z2578 116),Z3707⟩,⟨⟨(R u10 Z672 10),(R Z6984 u104 104),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1529,Z2847,(R Z4757 u8 8)⟩,⟨⟨Z808,(R Z7403 u104 104),Z808,Z808⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u121 Z3150 121),(R Z5418 u86 86)⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z7806 u104 104),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,(R u37 Z2285 37),Z3412,Z6094⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R Z6620 u104 104),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1388 91),(R u116 Z2675 116),Z3760⟩,⟨⟨(R u10 Z688 10),(R Z7074 u104 104),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u27 Z1566 27),(R u121 Z2934 121),(R Z4827 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7465 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1961 37),(R Z3205 u128 128),Z5596⟩,⟨Z1154,(R Z2353 u38 38),Z3483,Z6235⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z6320 u104 104),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1206,Z2449,Z3593⟩,⟨⟨(R u91 Z544 91),(R Z6900 u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1428 91),(R u101 Z2738 101),Z3835⟩,⟨⟨Z724,(R Z7150 u104 104),Z724,Z724⟩,Z1631,(R u121 Z2980 121),(R Z5008 u56 56)⟩,⟨⟨Z933,(R Z7544 u104 104),Z933,Z933⟩,(R u10 Z2124 10),Z3277,Z5861⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6390,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u57 (R u27 Z1269 27) 57),(R Z2537 u97 97),Z3649⟩,⟨⟨Z639,Z6948,Z639,Z639⟩,Z1505,(R Z2804 u86 86),Z3884⟩,⟨⟨(R u111 Z766 111),(R Z7342 u128 128),(R u111 Z766 111),(R u111 Z766 111)⟩,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R u57 Z3106 57),(R Z5155 u100 100)⟩,⟨⟨(R u4 Z1001 4),(R Z7677 u128 128),(R u4 Z1001 4),(R u4 Z1001 4)⟩,(R u108 Z2255 108),Z3372,Z6047⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z6502 u104 104),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1363 27),(R u116 Z2582 116),Z3721⟩,⟨⟨(R u10 Z676 10),(R Z7010 u104 104),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1536,Z2856,(R Z4765 u8 8)⟩,⟨⟨Z814,Z7423,Z814,Z814⟩,(R u101 Z1895 101),Z3174,(R Z5435 u86 86)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7817 u104 104) u128 128),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2307 101),Z3418,Z6114⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z6626 u104 104) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u27 Z1395 27),(R u116 Z2691 116),Z3786⟩,⟨⟨Z699,Z7083,Z699,Z699⟩,(R u91 Z1585 91),(R u121 Z2940 121),(R Z4842 u8 8)⟩,⟨⟨Z885,(R Z7478 u128 128),Z885,Z885⟩,(R u37 Z1974 37),Z3209,Z5661⟩,⟨Z1168,Z2376,Z3493,(R Z6262 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u99 99),Z6339,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,(R (R Z1227 u8 8) u56 56),(R (R Z2457 u44 44) u47 47),Z3602⟩,⟨⟨(R u91 Z555 91),Z6921,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1469 u21 21),(R u101 (R u85 Z2746 85) 101),Z3841⟩,⟨⟨(R Z747 u47 47),Z7296,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1644,(R u57 (R u27 Z3012 27) 57),(R Z5084 u56 56)⟩,⟨⟨(R u27 Z941 27),(R Z7565 u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u98 Z2148 98),(R Z3288 u56 56),(R Z5871 u56 56)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z6450,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2564 u34 34) u52 52),Z3665⟩,⟨⟨Z654,Z6957,Z654,Z654⟩,Z1513,Z2824,(R (R Z4736 u8 8) u86 86)⟩,⟨⟨Z777,(R Z7352 u128 128),Z777,Z777⟩,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u57 Z3123 57),(R (R Z5323 u56 56) u86 86)⟩,⟨⟨(R u116 Z1019 116),(R Z7709 u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u108 Z2265 108),Z3378,Z6055⟩⟩,⟨⟨⟨Z393,Z6512,Z393,Z393⟩,(R u91 Z1379 91),(R u98 Z2586 98),Z3742⟩,⟨⟨Z680,Z7024,Z680,Z680⟩,(R Z1548 u86 86),(R u116 Z2892 116),(R Z4786 u8 8)⟩,⟨⟨Z826,Z7432,Z826,Z826⟩,(R u101 (R u98 Z1936 98) 101),Z3181,(R Z5442 u86 86)⟩,⟨Z1109,(R u111 (R u101 Z2316 101) 111),Z3445,(R Z6137 u104 104)⟩⟩,⟨⟨⟨(R u10 Z463 10),(R Z6670 u128 128),(R u10 Z463 10),(R u10 Z463 10)⟩,(R u27 Z1400 27),(R u116 (R Z2697 u100 100) 116),Z3792⟩,⟨⟨Z706,Z7092,Z706,Z706⟩,(R u91 Z1596 91),(R u121 Z2945 121),(R (R (R Z4864 u8 8) u56 56) u100 100)⟩,⟨⟨Z894,(R Z7504 u104 104),Z894,Z894⟩,(R (R Z2032 u38 38) u56 56),(R Z3237 u47 47),(R Z5739 u56 56)⟩,⟨(R u85 Z1176 85),Z2380,Z3510,Z6282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6301,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1186 85),(R u111 Z2429 111),Z3564⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z6887,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,(R u91 Z1421 91),(R u37 Z2706 37),Z3814⟩,⟨⟨Z717,Z7115,Z717,Z717⟩,Z1621,(R u57 Z2955 57),(R Z4906 u86 86)⟩,⟨⟨(R Z906 u2 2),(R Z7514 u104 104),(R Z906 u2 2),(R Z906 u2 2)⟩,(R u57 Z2067 57),Z3265,(R Z5768 u100 100)⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z6354,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,(R Z1249 u86 86),(R u108 Z2474 108),Z3615⟩,⟨⟨(R u108 Z598 108),Z6935,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u85 Z1487 85),(R (R Z2777 u38 38) u56 56),Z3861⟩,⟨⟨Z755,(R Z7312 u104 104),Z755,Z755⟩,(R Z1655 u128 128),(R u121 (R u91 Z3040 91) 121),Z5116⟩,⟨⟨(R u91 Z967 91),(R Z7642 u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2170,Z3339,Z6040⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z6472,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,Z1344,(R u116 Z2571 116),Z3691⟩,⟨⟨(R Z669 u69 69),Z6979,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1525,Z2840,(R Z4752 u8 8)⟩,⟨⟨(R Z801 u8 8),Z7385,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1880 37),(R u121 Z3142 121),(R Z5412 u56 56)⟩,⟨⟨(R u116 Z1033 116),(R Z7731 u128 128),(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z2276,Z3386,(R Z6072 u104 104)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u104 104),(R Z6617 u104 104),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,(R u91 Z1384 91),(R u116 Z2627 116),Z3749⟩,⟨⟨Z685,Z7068,Z685,Z685⟩,(R u27 Z1559 27),(R u57 Z2929 57),(R (R Z4810 u8 8) u86 86)⟩,⟨⟨(R Z852 u21 21),Z7442,(R Z852 u21 21),(R Z852 u21 21)⟩,(R u101 Z1941 101),Z3202,(R Z5463 u86 86)⟩,⟨Z1114,Z2330,Z3470,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6305,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1199,(R u111 Z2433 111),Z3575⟩,⟨⟨(R u27 Z518 27),Z6895,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1425 91),(R u101 Z2732 101),Z3824⟩,⟨⟨Z721,(R Z7127 u128 128),Z721,Z721⟩,Z1628,(R u121 Z2977 121),Z4919⟩,⟨⟨(R Z930 u86 86),(R Z7521 u128 128),(R Z930 u86 86),(R Z930 u86 86)⟩,(R u121 Z2106 121),Z3271,(R Z5848 u56 56)⟩⟩,⟨⟨⟨Z247,(R Z6372 u104 104),Z247,Z247⟩,Z1254,(R u57 Z2503 57),Z3642⟩,⟨⟨Z619,Z6944,Z619,Z619⟩,Z1501,(R Z2801 u86 86),Z3879⟩,⟨⟨(R u111 Z760 111),Z7337,(R u111 Z760 111),(R u111 Z760 111)⟩,(R u98 Z1755 98),(R (R Z3076 u44 44) u52 52),(R Z5138 u100 100)⟩,⟨⟨(R u91 Z982 91),(R (R Z7666 u104 104) u128 128),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2250 108),Z3353,Z6044⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z6490 u128 128),(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1356 u74 74),(R u116 (R u98 Z2579 98) 116),Z3713⟩,⟨⟨Z673,Z6986,Z673,Z673⟩,Z1530,Z2853,(R (R Z4758 u8 8) u100 100)⟩,⟨⟨Z811,Z7405,Z811,Z811⟩,(R u101 Z1889 101),Z3158,(R Z5431 u86 86)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R Z7807 u104 104) u128 128),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,(R u37 Z2294 37),Z3413,(R Z6098 u128 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R Z6622 u104 104),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u91 Z1389 91),(R u116 Z2677 116),Z3763⟩,⟨⟨(R u10 Z689 10),Z7076,(R u10 Z689 10),(R u10 Z689 10)⟩,(R u27 Z1570 27),(R u121 Z2935 121),(R (R Z4828 u8 8) u100 100)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z7466 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1962 37),(R Z3206 u128 128),Z5603⟩,⟨Z1156,(R Z2354 u38 38),Z3486,Z6236⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6326,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1212,Z2450,Z3596⟩,⟨⟨(R u91 Z546 91),Z6917,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1429 91),(R u101 Z2740 101),Z3837⟩,⟨⟨Z726,(R (R Z7151 u104 104) u128 128),Z726,Z726⟩,Z1632,(R u121 Z2981 121),Z5060⟩,⟨⟨(R Z934 u86 86),(R (R Z7545 u104 104) u128 128),(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R Z2138 u34 34) u44 44),Z3280,Z5862⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z6392,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u57 (R u27 Z1270 27) 57),Z2541,Z3651⟩,⟨⟨Z640,(R Z6951 u104 104),Z640,Z640⟩,Z1507,(R Z2805 u86 86),Z3888⟩,⟨⟨(R u111 Z768 111),(R Z7345 u104 104),(R u111 Z768 111),(R u111 Z768 111)⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R u57 Z3111 57),(R Z5174 u56 56)⟩,⟨⟨(R u4 Z1003 4),(R Z7686 u128 128),(R u4 Z1003 4),(R u4 Z1003 4)⟩,(R u108 Z2259 108),Z3373,Z6048⟩⟩,⟨⟨⟨Z381,(R Z6503 u104 104),Z381,Z381⟩,(R u27 Z1365 27),(R u116 (R u98 Z2583 98) 116),Z3722⟩,⟨⟨(R u10 Z677 10),(R Z7013 u104 104),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1542,Z2857,(R Z4766 u8 8)⟩,⟨⟨Z817,(R Z7426 u104 104),Z817,Z817⟩,(R u101 Z1896 101),Z3175,(R Z5438 u86 86)⟩,⟨Z1106,(R u101 Z2310 101),Z3420,Z6116⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6627 u104 104) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1396 27),(R u116 (R Z2694 u100 100) 116),Z3787⟩,⟨⟨Z700,Z7084,Z700,Z700⟩,(R u91 Z1590 91),(R u121 Z2941 121),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z887,Z7486,Z887,Z887⟩,(R u111 (R u101 Z1998 101) 111),(R Z3210 u128 128),(R (R Z5713 u56 56) u100 100)⟩,⟨(R Z1170 u21 21),Z2377,Z3495,(R Z6264 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z6340,(R u4 Z161 4),(R u4 Z161 4)⟩,Z1233,(R (R Z2460 u44 44) u47 47),Z3603⟩,⟨⟨Z565,(R Z6924 u104 104),Z565,Z565⟩,(R Z1473 u21 21),Z2753,Z3854⟩,⟨⟨(R Z750 u47 47),(R Z7299 u104 104),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1646,(R u57 (R u27 Z3014 27) 57),Z5086⟩,⟨⟨(R u27 Z945 27),(R Z7635 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 (R u98 Z2154 98) 108),Z3317,Z5879⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z6452,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,(R u121 (R u91 Z1296 91) 121),(R (R Z2565 u34 34) u52 52),Z3666⟩,⟨⟨Z660,(R Z6958 u128 128),Z660,Z660⟩,Z1515,(R Z2827 u56 56),(R Z4738 u8 8)⟩,⟨⟨Z787,(R Z7371 u104 104),Z787,Z787⟩,(R u35 (R (R Z1788 u3 3) u33 33) 35),(R u121 Z3132 121),(R Z5348 u56 56)⟩,⟨⟨(R u116 Z1022 116),(R Z7710 u104 104),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u108 (R Z2270 u100 100) 108),Z3380,Z6056⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u104 104),Z6522,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,(R u91 Z1380 91),(R u98 Z2587 98),Z3743⟩,⟨⟨Z681,Z7053,Z681,Z681⟩,(R Z1550 u86 86),(R u116 Z2898 116),(R (R Z4800 u8 8) u86 86)⟩,⟨⟨Z827,(R Z7433 u128 128),Z827,Z827⟩,(R u101 (R u98 Z1937 98) 101),Z3192,(R Z5443 u86 86)⟩,⟨Z1110,(R u111 (R u101 Z2317 101) 111),Z3446,(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R u10 Z469 10),Z6702,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u27 Z1401 27),(R u116 (R Z2698 u100 100) 116),Z3805⟩,⟨⟨Z707,Z7093,Z707,Z707⟩,(R u91 Z1597 91),(R u57 Z2948 57),(R (R Z4866 u8 8) u100 100)⟩,⟨⟨Z896,Z7506,Z896,Z896⟩,(R (R Z2033 u8 8) u38 38),(R u111 Z3251 111),(R Z5743 u56 56)⟩,⟨(R u85 Z1177 85),Z2381,Z3539,Z6293⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19892 ok19892)
