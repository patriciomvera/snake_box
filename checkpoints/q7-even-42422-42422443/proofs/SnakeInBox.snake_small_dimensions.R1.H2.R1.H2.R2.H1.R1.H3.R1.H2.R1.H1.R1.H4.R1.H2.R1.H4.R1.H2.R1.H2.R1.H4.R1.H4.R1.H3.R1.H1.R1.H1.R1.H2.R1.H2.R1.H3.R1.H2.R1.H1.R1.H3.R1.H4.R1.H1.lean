import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s40650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 105564660170816) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 7896107289032050409536) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441600868452) (lf 8191291192222633558024) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 110512261111943) (lf 107214061830190) (lf 110512261111943) (lf 110512261111943)) (node (lf 855780697969049742) (lf 7379481339386699038744) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107603027) (lf 98415418540040) (lf 6107603027) (lf 6107603027)) (node (lf 7852564565) (lf 7305604288900155785236) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 1008913530189774888) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 9371909845535072895004) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 1062947929356861476) (lf 8255135771) (lf 8255135771)) (node (lf 70927023841377) (lf 8707745992987516633114) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4093878299) (lf 963886881576763476) (lf 4093878299) (lf 4093878299)) (node (lf 12953575599) (lf 864793394579767354) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520133) (lf 135804585246814) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195173) (lf 1062957271447273532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 954862086713409588) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 9150666030031676768320) (lf 745551) (lf 745551)) (node (lf 7584145455) (lf 6051225688587089690638) (lf 7584145455) (lf 7584145455))) (node (node (lf 11611119761) (lf 878300893584719896) (lf 11611119761) (lf 11611119761)) (node (lf 97318524526737) (lf 9371900836136794882072) (lf 97318524526737) (lf 97318524526737)) (node (lf 1745093) (lf 891811142040076302) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 8191147083631627206676) (lf 974951) (lf 974951))) (node (node (lf 7822230220957885309074) (lf 126456924831846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 8855220868584682405918) (lf 4362543129) (lf 4362543129)) (node (lf 16980287645) (lf 1112518862144634928) (lf 16980287645) (lf 16980287645)) (node (lf 70926620958785) (lf 8191147092427720228900) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882915343) (lf 1080987068958376032) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543153) (lf 1080987067414872160) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 6051198663690790535176) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 8191291225207982391364) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3211631) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 1144024266179592264) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 9150593984532266614870) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186161) (lf 738668412804562958) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 96217938911367) (lf 878304192388087836) (lf 96217938911367) (lf 96217938911367)) (node (lf 8855301943827497320616) (lf 954857689472204828) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430036119) (lf 936830094340128788) (lf 14430036119) (lf 14430036119)) (node (lf 8523833435) (lf 8707754996888236507156) (lf 8523833435) (lf 8523833435))) (node (node (lf 1677910037) (lf 1080971125033140276) (lf 1677910037) (lf 1677910037)) (node (lf 4094124059) (lf 783720904437121064) (lf 4094124059) (lf 4094124059)) (node (lf 69825364418591) (lf 135805524607036) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 8707755005684329529380) (lf 3211529) (lf 3211529))) (node (node (lf 6509813785) (lf 1135043458626453624) (lf 6509813785) (lf 6509813785)) (node (lf 1613893) (lf 8412580084404233699374) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 8707556831907562078216) (lf 16711999717) (lf 16711999717)) (lf 3522875))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 11879686309) (lf 8412417942723020161048) (lf 11879686309) (lf 11879686309)) (node (lf 1513271053890756686) (lf 806241099449761800) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023651) (lf 8191237152325639897102) (lf 2023651) (lf 2023651))) (node (node (lf 936845489248256136) (lf 954870333990141982) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 33538661720085) (lf 7379562406379015110684) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711852185) (lf 1112503467505221658) (lf 16711852185) (lf 16711852185)) (node (lf 68727329366077) (lf 792718200839471130) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50031738707987) (lf 1008913531800387648) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860061) (lf 9371810772940340330536) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 1112518863486812228) (lf 6510338129) (lf 6510338129)) (node (lf 3293461) (lf 8191237171017337569328) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 900805697045331996) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 9150449850652492824628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711753897) (lf 792708309798223880) (lf 16711753897) (lf 16711753897)) (lf 3211591)))) (node (node (node (node (lf 286727) (lf 3539285) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 837765197866680366) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 9298059838636526469184) (lf 13490512009) (lf 13490512009)) (node (lf 130307900350637) (lf 999873892657643528) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 92919001391241) (lf 109964250185800) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697969049742) (lf 8855247886883911794712) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 666610818162524174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 693635715065659412) (lf 16712114405) (lf 16712114405))) (node (node (lf 83417800140907063963435012) (lf 1116999921246863400) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564823) (lf 8855464061865049227292) (lf 1564823) (lf 1564823)) (node (lf 2056411) (lf 98418102337584) (lf 2056411) (lf 2056411)) (node (lf 70927023808577) (lf 8707755000186771390490) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10537361557) (lf 1080980471888609364) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 1135009372222488634) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918501) (lf 5460875831733246869512) (lf 64328745918501) (lf 64328745918501)) (node (lf 3326245) (lf 1062958370958917692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 864793392700719162) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 9372062987713613070400) (lf 1925327) (lf 1925327)) (node (lf 1648386740367179854) (lf 7305604285601620901902) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 11544002704) (lf 954870333587488792) (lf 11544002704) (lf 11544002704)) (node (lf 106114751783057) (lf 7084261378811794538524) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295802005) (lf 999897533097164814) (lf 14295802005) (lf 14295802005)) (node (lf 2023655) (lf 891794094777925652) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 7084387480700872769566) (lf 8120639513) (lf 8120639513)) (node (lf 138553096568988) (lf 135801498239024) (lf 138553096568988) (lf 138553096568988)) (node (lf 116061638501487749844697152) (lf 891802890870947876) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 122608365592731) (lf 1035953271707844708) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624272048) (lf 1144050656337707128) (lf 106115624272048) (lf 106115624272048)) (node (lf 134706081079493) (lf 7305577260705321746440) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326257) (lf 999906878006476868) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 1080987065535823968) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448519) (lf 9298276037806919712880) (lf 14027448519) (lf 14027448519)) (node (lf 16175177905) (lf 7674638246268285353998) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837191354318991) (lf 963877533110681628) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8855301943827363070096) (lf 7379481341585722294300) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868629) (lf 98416223846420) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 936830094944108564) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410057) (lf 878307492936286266) (lf 3825410057) (lf 3825410057)) (node (lf 8254906427) (lf 6641611585233067819048) (lf 8254906427) (lf 8254906427)) (node (lf 105785658228184424395685918) (lf 16576938044) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326217) (lf 936838891037130788) (lf 3326217) (lf 3326217))) (node (node (lf 6510092317) (lf 711652313672171544) (lf 6510092317) (lf 6510092317)) (node (lf 97926681115941660810297348) (lf 9371846805035894243374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175128745) (lf 7231862342004387381256) (lf 16175128745) (lf 16175128745)) (lf 3309885))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 129754184655012) (lf 7084261376612771282968) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709085573265) (lf 74774777135112) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859795) (lf 8191246159524894654478) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 1080950779504255006) (lf 5570207763) (lf 5570207763)) (node (lf 93091568007182266614972436) (lf 8412580074508629049372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711753881) (lf 98416626499610) (lf 16711753881) (lf 16711753881)) (node (lf 139105000128748) (lf 8191147086930162090010) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10404369013426366930962) (lf 1116999922857476160) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570810909) (lf 900815594529030190) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 1062958375723958342) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 8191246178216592326704) (lf 3195163) (lf 3195163))) (node (node (lf 1017911383462019235) (lf 783713206245113886) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486430125394151096454) (lf 8855446060660679245876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117019166727536808) (lf 999873890375663624) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3162443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 1026916382216585262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646789) (lf 8855401031261475225664) (lf 1646789) (lf 1646789)) (node (lf 139104396091565) (lf 6493920524759159963662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6198790635083801870468) (lf 126456924602470) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62125695688745) (lf 9371783742546483036184) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531287650685304900) (lf 806234502782550030) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549845) (lf 7674584206371291693076) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371454885892) (lf 107214464712756) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023575) (lf 864785697058848798) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 1112496871911751728) (lf 14967070875) (lf 14967070875)) (node (lf 70926889590897) (lf 936833393478991898) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 2080595991) (lf 1008923977362178134) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 1026926279700283456) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426148) (lf 639585917903945736) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522857) (lf 114357799878716) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3539303) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 1008911879311720512) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491869890) (lf 9150593976835685220424) (lf 128657491869890) (lf 128657491869890)) (node (lf 1974385) (lf 693632416530776078) (lf 1974385) (lf 1974385))) (node (node (lf 1216014782356905990) (lf 1116999920173121560) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132503030833321) (lf 6420223628153316507676) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 738671706172063764) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 81372450881556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671562903) (lf 1116999921649516590) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 8412580075608140677150) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 108863664209980) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 90168543903780) (lf 3260675) (lf 3260675))) (node (node (lf 999886538786652302) (lf 1144039662764933220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953518256) (lf 8264952088618760306734) (lf 12953518256) (lf 12953518256)) (node (lf 1892455) (lf 666607520231620616) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 936857582734803014) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3506547) (lf 2617319431) (lf 2617319431)) (node (lf 11879653513) (lf 6198808653873847435288) (lf 11879653513) (lf 11879653513)) (node (lf 13893165199) (lf 806222407751811080) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 882783596854083598) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 1116999920441557020) (lf 14026940559) (lf 14026940559)) (node (lf 417811) (lf 7822230220953321111580) (lf 417811) (lf 417811)) (node (lf 16711868617) (lf 806241100657721370) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 6493992588950267789338) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268876937) (lf 1026927929907249210) (lf 10268876937) (lf 10268876937)) (node (lf 137451705688242) (lf 6862999535715749363752) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862815) (lf 936856480001851443) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 882802288551755824) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207314882584) (lf 837753103238774808) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 954873085387358340) (lf 9298276001523035996206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175112393) (lf 8707601867903835865096) (lf 16175112393) (lf 16175112393)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3211649) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719375) (lf 8412471985918548705304) (lf 3288719375) (lf 3288719375)) (node (lf 132505178546321) (lf 891811141637423112) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007157) (lf 8707800029585975410702) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 107213927809064) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 9371810766343270563868) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117010369560772760) (lf 1112496871106445348) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023595583) (lf 891797393312808986) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 120407194837147) (lf 963880284506996808) (lf 120407194837147) (lf 120407194837147)) (node (lf 11658900736126696718364) (lf 837768498280611892) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6778806307) (lf 1062963868517138483) (lf 6778806307) (lf 6778806307)) (node (lf 3326235) (lf 8707800048277673082928) (lf 3326235) (lf 3326235))) (node (node (lf 55528894275619) (lf 783718703803252776) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 8855301948771138011194) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 7674728314962298044424) (lf 16846266603) (lf 16846266603)) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1144009972528431150) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 9298167925027583557696) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399415980) (lf 7674512145478718750734) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7379454317793767399558) (lf 139651064135806) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369155862660497448) (lf 8412580072309605793816) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1531287650685190164) (lf 1112485874513608718) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443416757) (lf 792714902304587796) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 109964250415176) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 6862972508620426952734) (lf 3825639465) (lf 3825639465)) (node (lf 15101288605) (lf 936845487502917680) (lf 15101288605) (lf 15101288605)) (node (lf 70926889525313) (lf 792723698397610020) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4228112399) (lf 1135024766928781398) (lf 4228112399) (lf 4228112399)) (node (lf 4362592305) (lf 1144019870012129344) (lf 4362592305) (lf 4362592305)) (node (lf 15369789637) (lf 8190993954647226564616) (lf 15369789637) (lf 15369789637)) (node (lf 3260715) (lf 7674737355146901635140) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3260781) (lf 10000343173) (lf 10000343173)) (node (lf 10920724719606218145828) (lf 1144019868133081152) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 663631) (lf 9371981927318366765128) (lf 663631) (lf 663631)) (node (lf 8657969233) (lf 7305649321597894688782) (lf 8657969233) (lf 8657969233))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 810742501396086812) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 1112496870032703508) (lf 14967038163) (lf 14967038163)) (node (lf 2056315) (lf 8707745989688981749780) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 900827139937992756) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 9371810767442782191646) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 135803645329468) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 8707745998485074772004) (lf 3514795) (lf 3514795))) (node (node (lf 2080612377) (lf 1144040762276560998) (lf 2080612377) (lf 2080612377)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 15504007367) (lf 7231817306008113594376) (lf 15504007367) (lf 15504007367)) (node (lf 3424567) (lf 8707863116264642429008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 19998818338) (lf 7084252369413516525592) (lf 19998818338) (lf 19998818338)) (node (lf 62128917192777) (lf 666607519627640840) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 1062927584633257998) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 107213927727134) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 9150395794262824747036) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 891811142845382682) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 7674584209669826576410) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 1144021520219095098) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 9297996775047603634216) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 999906881429028932) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178773) (lf 1062946276330930224) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 783712106733486108) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 15369576617) (lf 7305703361494888349704) (lf 15369576617) (lf 15369576617)) (lf 3260741))) (node (node (node (lf 79791760605869319544422404) (lf 107212853870620) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 516143) (lf 864785696656195608) (lf 516143) (lf 516143)) (node (lf 1080978823360086160) (lf 999873890375589896) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121131061) (lf 1062927585975828494) (lf 8121131061) (lf 8121131061))) (node (node (lf 29138736029715) (lf 878307491728326696) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564857) (lf 9371846795140289593372) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 936847139790258212) (lf 6376087635) (lf 6376087635)) (node (lf 1148555360443547838) (lf 84670985764890) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981886983818403986) (lf 1080973874818842696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592287) (lf 1008905284121002036) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 114361222824016) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 1062946277673500720) (lf 3277089) (lf 3277089))) (node (node (lf 10773348927598900822020) (lf 1080956279210246184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614661) (lf 8855446063959214129210) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441600868452) (lf 7674737322161552801800) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 109962706681928) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091627) (lf 8707800026287440527368) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84122371432581) (lf 107214464483380) (lf 84122371432581) (lf 84122371432581)) (node (lf 104465417232550) (lf 7084360455804573614104) (lf 104465417232550) (lf 104465417232550)) (node (lf 6107619411) (lf 135798813884424) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 7674539170375017906196) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 1026927928699289640) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 8412724189696705167388) (lf 1466535) (lf 1466535)) (node (lf 12765696389844703002650) (lf 1112518861339328548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70927023841345) (lf 882790197950447642) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 33537051025429) (lf 1008922877850550356) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575583) (lf 900822191598796858) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520101) (lf 129750962896947) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227941) (lf 107760730013756) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1008905282241953844) (lf 11745435815) (lf 11745435815)) (node (lf 181425459019842) (lf 9298239982621621616704) (lf 181425459019842) (lf 181425459019842)) (node (lf 8523751471) (lf 6493947546356924235790) (lf 8523751471) (lf 8523751471))) (node (node (lf 94568470151300) (lf 878304192119652376) (lf 94568470151300) (lf 94568470151300)) (node (lf 132503030849709) (lf 9150593950447406153752) (lf 132503030849709) (lf 132503030849709)) (node (lf 2007253) (lf 891790799531458574) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 8707655917696434176020) (lf 974935) (lf 974935))) (node (node (lf 7822230218758660702340) (lf 131954482970736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 9371729702649489375262) (lf 8120705081) (lf 8120705081)) (node (lf 138553499271380) (lf 96765613596720) (lf 138553499271380) (lf 138553499271380)) (node (lf 70926084087873) (lf 8707655926492527198244) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 87421577519247) (lf 1117015865977405536) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575985) (lf 1117015864433901664) (lf 8657575985) (lf 8657575985)) (node (lf 15906676901) (lf 6493920521460625080328) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 8707800059272789360708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 11342766217) (lf 1008922874427998292) (lf 11342766217) (lf 11342766217)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 62129722499121) (lf 792711603769704462) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 783713206245908614) (lf 878307490923020316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8855234388183685070992) (lf 1026915283510263836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 1112503467102568468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 891794098670321684) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910025) (lf 1116999922052169780) (lf 1677910025) (lf 1677910025)) (node (lf 8254890043) (lf 837764099965665320) (lf 8254890043) (lf 8254890043)) (node (lf 69825364353055) (lf 8590426163) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227913) (lf 891802894763343908) (lf 3227913) (lf 3227913))) (node (node (lf 6510092319) (lf 1144050657881211000) (lf 6510092319) (lf 6510092319)) (node (lf 55531042054213) (lf 8486367060699206123566) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 693629117995892744) (lf 15504023753) (lf 15504023753)) (lf 3178813))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 8855139800492854706200) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756680) (lf 1112485874110955528) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056419) (lf 8707745986390446866446) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 963877533244899358) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 7822284264148849655836) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950537) (lf 999897533902471194) (lf 16711950537) (lf 16711950537)) (node (lf 14020102025499227619388) (lf 7231916395095520575514) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10404224882845128286226) (lf 1026927930309902400) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977629) (lf 9371846801737359360040) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 936857586157355078) (lf 8657838175) (lf 8657838175)) (node (lf 3375385) (lf 8707746005082144538672) (lf 3375385) (lf 3375385))) (node (node (lf 811043) (lf 954848892573876252) (lf 811043) (lf 811043)) (node (lf 98531217785703672605851654) (lf 9298023803242437673012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664420122824) (lf 882780298319200264) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 864786795630952494) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 9371846814931498893376) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639725) (lf 1062924287440945160) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110511187435657) (lf 116561319952468) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465350049934) (lf 9150395792063801491480) (lf 104465350049934) (lf 104465350049934)) (node (lf 1744981) (lf 693632411363393550) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 6493992585651732906004) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980732527781374738436) (lf 1135014319756378152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023615) (lf 9150611967044938924060) (lf 2023615) (lf 2023615)) (node (lf 1794203) (lf 96765009690672) (lf 1794203) (lf 1794203)) (node (lf 70927023743073) (lf 891797397205205018) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1286299) (lf 1117009268907638868) (lf 1286299) (lf 1286299)) (node (lf 17114325179) (lf 900825490133680192) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 5682236760618164142088) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375401) (lf 108860241657916) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 1008908580776837178) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 9372081002112122585152) (lf 1794243) (lf 1794243)) (node (lf 1648379043114500142) (lf 7674539167076483022862) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 11544002692) (lf 1008913529116033048) (lf 11544002692) (lf 11544002692)) (node (lf 132504104607919) (lf 7379409283991684235292) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416773) (lf 1062947927880466446) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 936830091722719252) (lf 2023639) (lf 2023639))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 7379562407478526738462) (lf 12953526453) (lf 12953526453)) (node (lf 138553499222172) (lf 107756703416371) (lf 138553499222172) (lf 138553499222172)) (node (lf 3162371) (lf 936838887815741476) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 1080989267981631588) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953567416) (lf 1144052855360962684) (lf 12953567416) (lf 12953567416)) (node (lf 130307497435301) (lf 7674512142180183867400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 1062957272789778500) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 1035953268285292644) (lf 12416524453) (lf 12416524453)) (node (lf 14966989007) (lf 9372063014101892137072) (lf 14966989007) (lf 14966989007)) (node (lf 132507057660081) (lf 8191147080333092323342) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 927837191354310790) (lf 1008913529384468508) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 434227) (lf 8855220867485170778140) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 135799619190804) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 8707863083279293595668) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428896601853558792) (lf 900827140340645946) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8254873627) (lf 7084333443002902364200) (lf 8254873627) (lf 8254873627)) (node (lf 105785658223678075989245982) (lf 891820483057057843) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 8707863092075386617892) (lf 3162383) (lf 3162383))) (node (node (lf 6510092313) (lf 94568201715736) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910645915652) (lf 9150593962542034059310) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711999657) (lf 7305649318299359805448) (lf 16711999657) (lf 16711999657)) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 8264852997332330070040) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 135798813327368) (lf 132505178595473) (lf 132505178595473)) (node (lf 1859763) (lf 8707754993589701623822) (lf 1859763) (lf 1859763))) (node (node (lf 82814444134824463330082835) (lf 1080971123556745246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253227720) (lf 806241101328810020) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2089087) (lf 8707655920994969059354) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148690) (lf 1135014321366990912) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11658630518499585720348) (lf 954858790057574446) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101321425) (lf 108863664685126) (lf 15101321425) (lf 15101321425)) (node (lf 3244315) (lf 8707755012281399296048) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 837756401773658142) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664419893416) (lf 1062924286098374664) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1035923581471342638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 666610814203101198) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379382255801213173892) (lf 131954482741360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446959) (lf 7379562404179991855128) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531270608053633044) (lf 792711603165724686) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549813) (lf 8191093040436098662420) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371656237060) (lf 102266124656698) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361316282518) (lf 900814494077878302) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 891811144321777712) (lf 14698569883) (lf 14698569883)) (node (lf 70926889590881) (lf 8707863086577828479002) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 2080595983) (lf 1026938375871692886) (lf 2080595983) (lf 2080595983)) (node (lf 9371810785588751483038) (lf 1080969475228827712) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 7231763262812585050120) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162411) (lf 1062971565098647612) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 1026926277821235264) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9298167929425630068808) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 6493992582353198022670) (lf 8657969261) (lf 8657969261))) (node (node (lf 1216014783430647814) (lf 1135014318682636312) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751766673) (lf 6862945485923151052828) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 806241100255068180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583224) (lf 7305793440084505690132) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10268893319) (lf 1135014320159031342) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 8855301933377975222302) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 114354578489395) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 1080990367493259366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 9150395804158429397038) (lf 1597507) (lf 1597507)) (node (lf 6913024071) (lf 6051225685288554807304) (lf 6913024071) (lf 6913024071)) (node (lf 3522869) (lf 8707863110767084290118) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3539315) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 6420169582758764707864) (lf 12416524425) (lf 12416524425)) (node (lf 14966972559) (lf 1112467182413004808) (lf 14966972559) (lf 14966972559)) (node (lf 811091) (lf 891790796243042318) (lf 811091) (lf 811091))) (node (node (lf 97316511015049) (lf 1135014318951071772) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482931) (lf 8264952078723155656732) (lf 1482931) (lf 1482931)) (node (lf 14430052505) (lf 98416625942554) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 738675005310926874) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393353) (lf 1080971125435793466) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078618) (lf 7084360464600666636328) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 936856486645727300) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293455) (lf 891809487940714544) (lf 3293455) (lf 3293455))) (node (node (lf 1297089473536049180) (lf 864774701003046936) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1026930679425286276) (lf 8264979113515059462196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175112361) (lf 738665114269679624) (lf 16175112361) (lf 16175112361)) (lf 3178821))) (node (node (node (lf 9740061028098481635332) (lf 3277185) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436111) (lf 783720903363379224) (lf 3154436111) (lf 3154436111)) (node (lf 132506252353681) (lf 1112497968739041288) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389599349) (lf 936826796409225230) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 878297596123529256) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 8265042150715703230492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867253129368) (lf 891802890870874148) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 115457138711704186634616894) (lf 936833390257602586) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 837756402579759250) (lf 1008916280780783688) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564735) (lf 864790096044884020) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 1062963873282097232) (lf 6913024035) (lf 6913024035)) (node (lf 3178785) (lf 936845488106897456) (lf 3178785) (lf 3178785))) (node (node (lf 55528894308389) (lf 837761899331797032) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 9150449853951027707962) (lf 40136939708425) (lf 40136939708425)) (node (lf 137454793089250) (lf 8191237149027105013768) (lf 137454793089250) (lf 137454793089250)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3293535) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 837768496401563700) (lf 3154452519) (lf 3154452519)) (node (lf 14027399305) (lf 9371954901322555981888) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598572) (lf 8191020979543525720078) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7379454317793767399556) (lf 878287699444989976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369155863667154990) (lf 8855301930079440338968) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1745107) (lf 98415820636174) (lf 1745107) (lf 1745107)) (node (lf 9298276040562678857908) (lf 7231916391796985692180) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136348821) (lf 116561320181844) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 7084333437505344225310) (lf 3825639449) (lf 3825639449)) (node (lf 16980386005) (lf 1112503468981616688) (lf 16980386005) (lf 16980386005)) (node (lf 70926889394241) (lf 7231916400593078714404) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6375596047) (lf 1144031966183538774) (lf 6375596047) (lf 6375596047)) (node (lf 4362575921) (lf 1080973873275338824) (lf 4362575921) (lf 4362575921)) (node (lf 130307497681093) (lf 8707502788712033533960) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309867) (lf 8191246189211708604484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 1008916277358231624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436465167) (lf 9372026963314640552008) (lf 5436465167) (lf 5436465167)) (node (lf 8657969201) (lf 7674584203072756809742) (lf 8657969201) (lf 8657969201))) (node (node (lf 96216999387271) (lf 878294296783290396) (lf 96216999387271) (lf 96216999387271)) (node (lf 132504104607913) (lf 837764099160358940) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134471) (lf 891811142442729492) (lf 14430134471) (lf 14430134471)) (node (lf 8523849851) (lf 882786899415564308) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546503) (lf 954870335466537012) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 8265042151815214858270) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 122057803939900) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 882795695508586532) (lf 3547567) (lf 3547567))) (node (node (lf 4362330141) (lf 1117024662070427760) (lf 4362330141) (lf 4362330141)) (node (lf 1630403) (lf 9297996778346138517550) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7305604282303086018568) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 999913475076243536) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 19998916654) (lf 7379400274593406222360) (lf 19998916654) (lf 19998916654)) (node (lf 12396716473473078771784) (lf 806229004821676040) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007267) (lf 78073915998222) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 878300893987373086) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 7084387479601361141788) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 936833390257528858) (lf 15101239449) (lf 15101239449)) (node (lf 70926889607277) (lf 8191093043734633545754) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 32437539397651) (lf 900827140743299136) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723839311931) (lf 8265006128515753967656) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 1062957271447273523) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195157) (lf 96765613670448) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 810733704497758236) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 8265006135112823734324) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081609) (lf 7674638242969750470664) (lf 16712081609) (lf 16712081609)) (lf 3293509))) (node (node (node (lf 9740205152083657170950) (lf 107212988088350) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 385039) (lf 900814493675225112) (lf 385039) (lf 385039)) (node (lf 1080987069898670224) (lf 999897532694511624) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389566565) (lf 6051225691885624573972) (lf 8389566565) (lf 8389566565))) (node (node (lf 46730922074131) (lf 900827139132686376) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515687) (lf 8265096193911231774748) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 936838890433151012) (lf 8255168603) (lf 8255168603)) (node (lf 140204243140798) (lf 7305793443383040573466) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981886983952621714) (lf 1117002671837872200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523358271) (lf 1080962878159061044) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 135803645722704) (lf 15772442787) (lf 15772442787)) (node (lf 3293473) (lf 891820483057057852) (lf 3293473) (lf 3293473))) (node (node (lf 95119098552483) (lf 95669055520814) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512069) (lf 9298167921729048674362) (lf 13490512069) (lf 13490512069)) (node (lf 200118633341028) (lf 8191246156226359771144) (lf 200118633341028) (lf 200118633341028)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 123156846215264) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646791) (lf 8855337980866691924032) (lf 1646791) (lf 1646791)) (node (lf 132507057873069) (lf 936823497874341896) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110510650499205) (lf 107214867136570) (lf 110510650499205) (lf 110510650499205)) (node (lf 96768768655502) (lf 7379508360984463310872) (lf 96768768655502) (lf 96768768655502)) (node (lf 14430150867) (lf 666610813599121422) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 8191048004439824875540) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 1035935127954047016) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466519) (lf 8855446047466539712540) (lf 1466519) (lf 1466519)) (node (lf 1827035) (lf 98417297588260) (lf 1827035) (lf 1827035)) (node (lf 70927023808625) (lf 7674737332057157451802) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 4093878293) (lf 1026937276360065108) (lf 4093878293) (lf 4093878293)) (node (lf 17114341567) (lf 1008908582655885370) (lf 17114341567) (lf 17114341567)) (node (lf 55531981545509) (lf 129754385612908) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260709) (lf 936857579513495612) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 1080962876280012852) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 9372026958916594040896) (lf 1695939) (lf 1695939)) (node (lf 8523669583) (lf 693632411967373326) (lf 8523669583) (lf 8523669583))) (node (node (lf 10470162564) (lf 878307490654584856) (lf 10470162564) (lf 10470162564)) (node (lf 106114751783081) (lf 6420178592157042720796) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745045) (lf 1112497969141694478) (lf 1745045) (lf 1745045)) (node (lf 2040055) (lf 792714906867990548) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957683957892) (lf 136352529481848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825541145) (lf 6862999530218191224862) (lf 3825541145) (lf 3825541145)) (node (lf 123159933780124) (lf 98418102894640) (lf 123159933780124) (lf 123159933780124)) (node (lf 116061638510497148122693696) (lf 792723702961012772) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788228421268288241712) (lf 1144046258291196016) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 666607515668217864) (lf 16443547845) (lf 16443547845)) (node (lf 3260721) (lf 936856483223175236) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 1026938372449140822) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989263) (lf 9372026976508780085344) (lf 6375989263) (lf 6375989263)) (node (lf 70926083956785) (lf 7231916388498450808846) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 927828394321764486) (lf 900827138327379996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8855301943827497320592) (lf 1116987276057837596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255893) (lf 1062930883168067604) (lf 15101255893) (lf 15101255893)) (node (lf 17114833147) (lf 8191291198819703324692) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677893641) (lf 1135014320561684532) (lf 1677893641) (lf 1677893641)) (node (lf 67624059232283) (lf 864785697729937448) (lf 67624059232283) (lf 67624059232283)) (node (lf 105784551419033653416149022) (lf 12013535292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 8191291207615796346916) (lf 3260681) (lf 3260681))) (node (node (lf 4362313753) (lf 1144052856904466556) (lf 4362313753) (lf 4362313753)) (node (lf 11953868501719538221060) (lf 8855301942174068244526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712081639) (lf 6493992579054663139336) (lf 16712081639) (lf 16712081639)) (lf 3195197))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 9150287705672744402968) (lf 15906250925) (lf 15906250925)) (node (lf 114912858284177) (lf 74770817638408) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056403) (lf 882783600880680974) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1008913529518686238) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7896071240443822080028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101141145) (lf 1062947928685772826) (lf 15101141145) (lf 15101141145)) (node (lf 16980599021) (lf 7305703371390492999706) (lf 16980599021) (lf 16980599021))) (node (node (lf 10404368998033204142098) (lf 1035935129564659776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311925) (lf 810743601981456430) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 1112503470458011718) (lf 8657838161) (lf 8657838161)) (node (lf 3408153) (lf 882802292578353200) (lf 3408153) (lf 3408153))) (node (node (lf 11208532131) (lf 1026906486611935260) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 9371810779537410097204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664420122792) (lf 891787497708158984) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 900815592649981998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 8265096213702441074752) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091621) (lf 5682263785514463297550) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261177481) (lf 123158389719136) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 8264979098121896673304) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 806229005224329230) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 738671706776043540) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371656237074) (lf 1144021519011135528) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1368215) (lf 783720903766032414) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 135801497681968) (lf 14967070931) (lf 14967070931)) (node (lf 70927023743041) (lf 8191291202118238208026) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1286293) (lf 1135023667417153620) (lf 1286293) (lf 1286293)) (node (lf 12819226783) (lf 954868685662224448) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 6051171642093026263048) (lf 64328208785445) (lf 64328208785445)) (node (lf 3408169) (lf 999913472794427452) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 1135009370343440442) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 9371900862525073948744) (lf 1925315) (lf 1925315)) (node (lf 1648386740366983214) (lf 8191048001141289992206) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 1171471) (lf 1026927927625547800) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 8264852999531353325596) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 98415821193230) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 999880487445430292) (lf 2039929) (lf 2039929))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 7822284265248361283614) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 107764152565820) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 999889283538452516) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953567408) (lf 6862999539014284247086) (lf 12953567408) (lf 12953567408)) (node (lf 134705543946405) (lf 8191020976244990836744) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391797) (lf 8191291226307494019142) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3391859) (lf 1006706695) (lf 1006706695)) (node (lf 11342749833) (lf 1144039659342381156) (lf 11342749833) (lf 11342749833)) (node (lf 14027448463) (lf 9372081028500401651824) (lf 14027448463) (lf 14027448463)) (node (lf 16174948529) (lf 8707655914397899292686) (lf 16174948529) (lf 16174948529))) (node (node (lf 9731956873) (lf 1026927927893983260) (lf 9731956873) (lf 9731956873)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 806234503587856410) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 999880489727410196) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893321) (lf 954870335869190202) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 9150368779262130241576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 891820490371940420) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211535) (lf 999889285820432420) (lf 3211535) (lf 3211535))) (node (node (lf 1297071879068287000) (lf 783709907710230552) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 125908377215173) (lf 9150620984139798331438) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503794345) (lf 7674584199774221926408) (lf 15503794345) (lf 15503794345)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 774711505085333528) (lf 3288719375) (lf 3288719375)) (node (lf 132506252353737) (lf 882803942382665736) (lf 132506252353737) (lf 132506252353737)) (node (lf 1728691) (lf 891790800135438350) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 9150449837458353291292) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008923978503880856) (lf 98417297031204) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8658083935) (lf 792718205402873882) (lf 8658083935) (lf 8658083935))) (node (node (lf 87421711769747) (lf 1144021520621748288) (lf 87421711769747) (lf 87421711769747)) (node (lf 11658900736126696767540) (lf 1008901985586118702) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1843409) (lf 135802974634054) (lf 1843409) (lf 1843409)) (node (lf 3277083) (lf 891809491833110576) (lf 3277083) (lf 3277083))) (node (node (lf 29139809902627) (lf 864777999537930270) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486466157489704943750) (lf 9372026952319524274228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664285675688) (lf 74775381114888) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1080959577745129518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 8855446067257749012544) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399416036) (lf 7231790287708884205582) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379454313395251101828) (lf 136352529252472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446953) (lf 7822284261949826400280) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531287650685304852) (lf 806241099852414990) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443547861) (lf 8707601874500905631764) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626131) (lf 107214867365946) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 1135001674701570078) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 936845484885434416) (lf 16846119067) (lf 16846119067)) (node (lf 70926889590849) (lf 999883788262293530) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4228112411) (lf 1080981571400237142) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1116998272247857216) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382180388) (lf 7305550239107557474312) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195179) (lf 122054381387836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 1080969473349779520) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465223) (lf 9371954905720602493000) (lf 5436465223) (lf 5436465223)) (node (lf 7584194641) (lf 738668408241160206) (lf 7584194641) (lf 7584194641))) (node (node (lf 1216014783430770703) (lf 1144021517937393688) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132504104607917) (lf 7084306414808068325404) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104419007622332438) (lf 98416223289364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053))) (node (node (lf 14429659287) (lf 878304193998700596) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 9150449838557864919070) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 114361222430780) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326211) (lf 7674728330355460833316) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552459918) (lf 1117019164512288870) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 9297969756748374245422) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 6493947543058389352456) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 999907977518104646) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 6641530511643681980440) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378695822) (lf 666607515064238088) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111830139851395718072385586) (lf 936826793187835918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 114908697059465) (lf 1144021518205829148) (lf 114908697059465) (lf 114908697059465)) (node (lf 1532083) (lf 8412526031313100505116) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 882803943590625306) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 7231862351899992031258) (lf 16846119099) (lf 16846119099))) (node (node (lf 828746454143238280) (lf 1116999922454822970) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 137451504287898) (lf 9297969753449839362088) (lf 137451504287898) (lf 137451504287898)) (node (lf 9371954918371161194702) (lf 936856482619195460) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326223) (lf 936845484885508144) (lf 3326223) (lf 3326223))) (node (node (lf 1297089473536049176) (lf 1080947483117223960) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8412670170696942895236) (lf 8855274923874838855732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983305) (lf 792708305234821128) (lf 16711983305) (lf 16711983305)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 3309953) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 385063) (lf 810742501127651352) (lf 385063) (lf 385063)) (node (lf 1080987069898670280) (lf 936847137911209992) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121131109) (lf 8707863079980758712334) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 878300894658461736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123072213014) (lf 9150485866255372320796) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867118911640) (lf 891811143516471332) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140204511772894) (lf 999883785980313626) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 981871590655615122) (lf 1026930679290298440) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592315) (lf 900818893063913524) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1062963869255565392) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 8707863098672456384560) (lf 3211553) (lf 3211553))) (node (node (lf 10773132748219717271556) (lf 864783497096069160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535120453641) (lf 9371810782835944980538) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 8707745983091911983112) (lf 1941613) (lf 1941613)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 864790094165835828) (lf 6912548903) (lf 6912548903)) (node (lf 1646729) (lf 9298194946625347829824) (lf 1646729) (lf 1646729)) (node (lf 1135039063399366828) (lf 8707529813608332689422) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10537279621) (lf 878294296514854936) (lf 10537279621) (lf 10537279621)) (node (lf 1369155863667154984) (lf 8855337958876459368472) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14295916741) (lf 882803942785318926) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 7305703368091958116372) (lf 991351) (lf 991351))) (node (node (lf 6641530511650192507012) (lf 123158389948512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 7822203200455068467230) (lf 8120639541) (lf 8120639541)) (node (lf 15101239453) (lf 999897535378866224) (lf 15101239453) (lf 15101239453)) (node (lf 70926621089889) (lf 7305703376888051138596) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 6375858207) (lf 1026943873429831776) (lf 6375858207) (lf 6375858207)) (node (lf 70922862567473) (lf 1144024268058640456) (lf 70922862567473) (lf 70922862567473)) (node (lf 125909316706469) (lf 639585922467348488) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326251) (lf 8707755023276515573828) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 1026930675867746376) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989319) (lf 9372062992111659581512) (lf 6375989319) (lf 6375989319)) (node (lf 7583965233) (lf 8191093037137563779086) (lf 7583965233) (lf 7583965233))) (node (node (lf 96217938927759) (lf 878297595318222876) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030800529) (lf 864785696924631068) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038151) (lf 936830091722645524) (lf 14967038151) (lf 14967038151)) (node (lf 8389615707) (lf 7674737328758622568468) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429708439) (lf 1008913530995081268) (lf 14429708439) (lf 14429708439)) (node (lf 4228358203) (lf 9371846796239801221150) (lf 4228358203) (lf 4228358203)) (node (lf 52232909938719) (lf 135804584968252) (lf 52232909938719) (lf 52232909938719)) (node (lf 3383707) (lf 7674737337554715590692) (lf 3383707) (lf 3383707))) (node (node (lf 6509813789) (lf 1135039060579942512) (lf 6509813789) (lf 6509813789)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 1108012517094375590) (lf 7674539163777948139528) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522871) (lf 1062963869859545168) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 19998916642) (lf 7822122132363240767512) (lf 19998916642) (lf 19998916642)) (node (lf 1513262256791076936) (lf 806234502379896840) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 7305793436785970806798) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 837756396606275614) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 7822257242551085383708) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711852233) (lf 936847139119169562) (lf 16711852233) (lf 16711852233)) (node (lf 68727732019261) (lf 8707601877799440515098) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738724379) (lf 954870336271843392) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504349) (lf 9150449844055423057960) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1062957276212330564) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 7305793455477668479024) (lf 3227925) (lf 3227925))) (node (node (lf 303139) (lf 837755302262030364) (lf 303139) (lf 303139)) (node (lf 47833655336967) (lf 8412580087702768582708) (lf 47833655336967) (lf 47833655336967)) (node (lf 16712081577) (lf 8191147077034557440008) (lf 16712081577) (lf 16712081577)) (lf 3342661))) (node (node (node (lf 9740205152083657170948) (lf 107213659177000) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 1008900884732313624) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898621072) (lf 999873892053663752) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389566549) (lf 6493947549655459119124) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004465171) (lf 954870334661230632) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515671) (lf 8265105201110486532124) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 1112503468176310308) (lf 6376087579) (lf 6376087579)) (node (lf 70927023841401) (lf 7674728324857902694426) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 1116991675178090548) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 1062971569863491678) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326241) (lf 936856480001851452) (lf 3326241) (lf 3326241))) (node (node (lf 99517413499043) (lf 98967590404148) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 9372026955618059157562) (lf 13490512069) (lf 13490512069)) (node (lf 200119438671981) (lf 8707754990291166740488) (lf 200119438671981) (lf 200119438671981)) (lf 3293521))))) (node (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 810743600102408238) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 9150485886046581620800) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639781) (lf 8707863076682223829000) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 92919001325701) (lf 107215269789760) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465417232526) (lf 8412526029114077249560) (lf 104465417232526) (lf 104465417232526)) (node (lf 14430134419) (lf 806225706689396750) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 8707556838504631844884) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801187861) (lf 1080971124227833896) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564839) (lf 9150593952646429409308) (lf 1564839) (lf 1564839)) (node (lf 1794259) (lf 96761050193968) (lf 1794259) (lf 1794259)) (node (lf 70927023808609) (lf 8191246166121964421146) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10537361557) (lf 1035944475614822484) (lf 10537361557) (lf 10537361557)) (node (lf 12819325103) (lf 1116994973712973882) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 129750962987116) (lf 64328745918533) (lf 64328745918533)) (node (lf 3309861) (lf 999907975236206652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 1135006071808557108) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 9298276011418640646208) (lf 1794255) (lf 1794255)) (node (lf 8523669551) (lf 7231817309306648477710) (lf 8523669551) (lf 8523669551))) (node (node (lf 11543904388) (lf 900827138058944536) (lf 11543904388) (lf 11543904388)) (node (lf 132503030849705) (lf 6862900449926877265948) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 936847138313863182) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 882786895388966932) (lf 2089207) (lf 2089207))) (node (node (lf 7822230220957885309060) (lf 138551552737404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639529) (lf 7084360459103108497438) (lf 8120639529) (lf 8120639529)) (node (lf 138553499271324) (lf 96765614153776) (lf 138553499271324) (lf 138553499271324)) (node (lf 116061638510494949099438144) (lf 882795691481989156) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 122606218076303) (lf 1144037463741677664) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624272048) (lf 1135043457082949752) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 7231790284410349322248) (lf 15369543845) (lf 15369543845)) (node (lf 3309873) (lf 8707863109667572662340) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 11879653541) (lf 1026943870007279712) (lf 11879653541) (lf 11879653541)) (node (lf 647183) (lf 9372063005305799114848) (lf 647183) (lf 647183)) (node (lf 16175177937) (lf 7305703364793423233038) (lf 16175177937) (lf 16175177937))) (node (node (lf 927837190414786694) (lf 954870333855924252) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855301943827497287824) (lf 7084333436405832597532) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150857) (lf 1062930883906732052) (lf 14430150857) (lf 14430150857)) (node (lf 16980599019) (lf 8707800032884510294036) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410069) (lf 1144021519816441908) (lf 3825410069) (lf 3825410069)) (node (lf 4228341787) (lf 1008900885806055464) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 8590909500) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 8707800041680603316260) (lf 3293449) (lf 3293449))) (node (node (lf 6509797401) (lf 702645114417414168) (lf 6509797401) (lf 6509797401)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128777) (lf 738665109706276872) (lf 16175128777) (lf 16175128777)) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 9371648634557661675544) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353743) (lf 98415417982984) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056371) (lf 7674737325460087685134) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1026927928028200990) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 8265006121918684200988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950489) (lf 1112518860668239898) (lf 16711950489) (lf 16711950489)) (node (lf 16980549869) (lf 7674638252865355120666) (lf 16980549869) (lf 16980549869))) (node (node (lf 10404369013426501156891) (lf 1080971125838446656) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311901) (lf 864786797510000686) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 999907980940656710) (lf 1843423) (lf 1843423)) (node (lf 3162395) (lf 7674737344151785357360) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 756691608480841758) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 9371846808334429126708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080990369708572840) (lf 936823494652952584) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (node (lf 8412526040113757855906) (lf 963865987433283630) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455598217) (lf 8265105220901695832128) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 6051198666989325418510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261243017) (lf 125357412974692) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 8855274908481676066840) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 693632415926796302) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 7231862348601457147924) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 107214062059566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2023591) (lf 837764099294576670) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 882803945067020336) (lf 16846151899) (lf 16846151899)) (node (lf 70927023611969) (lf 8707800036183045177370) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1008911881190768704) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426180) (lf 6493893499862860808200) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457321) (lf 1062963868517138492) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 900825488254632000) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925339) (lf 8855446071655795523656) (lf 1925339) (lf 1925339)) (node (lf 1648386739695894574) (lf 8707556835206096961550) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 1215997190170861574) (lf 1080971123154092056) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318390276241) (lf 774711505353768988) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416725) (lf 806229005626982420) (lf 16443416725) (lf 16443416725)) (node (lf 1693423836756623476) (lf 1062930883168141332) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10268893331) (lf 1008913530592428078) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 8265006123018195828766) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 135802839924796) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 1062939679261163556) (lf 3227907) (lf 3227907))) (node (node (lf 855771350710796430) (lf 1135032463510175844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624272048) (lf 7084360467899201519662) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 8707529810309797806088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 8707800060372300988486) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1543577607) (lf 3473779) (lf 1543577607) (lf 1543577607)) (node (lf 12416589993) (lf 5829873772398985314328) (lf 12416589993) (lf 12416589993)) (node (lf 14966972615) (lf 9372081032898448162936) (lf 14966972615) (lf 14966972615)) (node (lf 132506990543024) (lf 792711608333107214) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 11879456911) (lf 1080971123422527516) (lf 11879456911) (lf 11879456911)) (node (lf 417827) (lf 7379508363183486566428) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 1112479278249050138) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 1062930884510711828) (lf 17114816731) (lf 17114816731))) (node (node (lf 101715094446217) (lf 1008913531397734458) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466155454618) (lf 9297942731852075089960) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025097375) (lf 1112497972765573188) (lf 123710025097375) (lf 123710025097375)) (node (lf 3244303) (lf 1062939680603734052) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471254331416) (lf 810731505474502680) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1026937276696404162) (lf 9298194936729743179822) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16712081637) (lf 8191093033839028895752) (lf 16712081637) (lf 16712081637)) (lf 3522881))) (node (node (node (lf 22541666164743) (lf 3441023) (lf 22541666164743) (lf 22541666164743)) (node (lf 401455) (lf 6641584554839210524696) (lf 401455) (lf 401455)) (node (lf 123709085524113) (lf 891787497708085256) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056518695862450) (lf 8191291195521168441358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 9298023790048298139676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867253227672) (lf 882803944261713956) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8658083903) (lf 882790193923850266) (lf 8658083903) (lf 8658083903))) (node (node (lf 102815008792731) (lf 954873085252239432) (lf 102815008792731) (lf 102815008792731)) (node (lf 11658900736126696767516) (lf 1026916384095633454) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6913040483) (lf 999913478498795600) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 8191291214212866113584) (lf 3293467) (lf 3293467))) (node (node (lf 55528088969251) (lf 900806796556959774) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 7305793433487435923464) (lf 15906726115) (lf 15906726115)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1116988374764159022) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712329) (lf 9150593972437638709312) (lf 1712329) (lf 1712329)) (node (lf 1080994218402152620) (lf 7305577264003856629774) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454317793297612932) (lf 138551552508028) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 8265006119719660945432) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308434414017740820) (lf 792711607729127438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 738671711339446292) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 107215270019136) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 1144008873956327454) (lf 4362543157) (lf 4362543157)) (node (lf 16980386011) (lf 936847140595564592) (lf 16980386011) (lf 16980386011)) (node (lf 70926889525345) (lf 1062934183045595162) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6375596059) (lf 1117010368419266646) (lf 6375596059) (lf 6375596059)) (node (lf 4362592317) (lf 1135012670757371968) (lf 4362592317) (lf 4362592317)) (node (lf 15906676963) (lf 7674485120582419595272) (lf 15906676963) (lf 15906676963)) (node (lf 3244331) (lf 129750962896956) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 31339370061833) (lf 1135012668878323776) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376005711) (lf 9371972920119112007752) (lf 6376005711) (lf 6376005711)) (node (lf 7584194609) (lf 7231862345302922264590) (lf 7584194609) (lf 7584194609))) (node (node (lf 9961593105864873598982) (lf 711654507528044572) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030833297) (lf 7895963154052764991516) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248573974) (lf 882803943187972116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039993) (lf 8191237155624174780436) (lf 2039993) (lf 2039993))) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 9298023791147809767454) (lf 16711688377) (lf 16711688377)) (node (lf 53332689936415) (lf 114357195898940) (lf 53332689936415) (lf 53332689936415)) (node (lf 3416479) (lf 8191237164420267802660) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552427150) (lf 1135033563021803622) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 7084387489496965791790) (lf 581699) (lf 581699)) (node (lf 13208400238163494748198) (lf 693629113432489992) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408183) (lf 1062958372301406278) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 163831125229602) (lf 6862891440528599253016) (lf 163831125229602) (lf 163831125229602)) (node (lf 1712209) (lf 806225706286743560) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 999877188910546958) (lf 2023669) (lf 2023669))) (node (node (lf 114910844559503) (lf 878294296917508126) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466531) (lf 8855247889082935050268) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 1112496870435356698) (lf 15101239497) (lf 15101239497)) (node (lf 9372081034554964132026) (lf 7305649328194964455450) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 7084387486198430908456) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 1112503470323793988) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391763) (lf 999895880608219184) (lf 3391763) (lf 3391763))) (node (node (lf 1297089473536032792) (lf 756690508969213980) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1026937276495052932) (lf 7379562419573154644020) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983273) (lf 7231916385199915925512) (lf 16711983273) (lf 16711983273)) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 107212585435160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243471) (lf 837764098891923480) (lf 4228243471) (lf 4228243471)) (node (lf 1008921229322158224) (lf 1112503466297262088) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131093) (lf 999877191192526862) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 878304193193394216) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 9298059818845317169180) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 936838887815667748) (lf 1794139) (lf 1794139)) (node (lf 140204511772862) (lf 1062934181703024666) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 981886983952629915) (lf 1035937878545055816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592303) (lf 954862088592457780) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 1112518864292118608) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 999895882890199088) (lf 3244321) (lf 3244321))) (node (node (lf 10773348921001831055364) (lf 1008898685172187176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 9371846811632964010042) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 882780302345797640) (lf 68727060930661) (lf 68727060930661)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 3154436131) (lf 900818891184865332) (lf 3154436131) (lf 3154436131)) (node (lf 647235) (lf 9371981922920320254016) (lf 647235) (lf 647235)) (node (lf 8523751527) (lf 666610818766503950) (lf 8523751527) (lf 8523751527))) (node (node (lf 11611021445) (lf 107213927677976) (lf 11611021445) (lf 11611021445)) (node (lf 106114751783085) (lf 9371846792941266337816) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 891790796242968590) (lf 14295916693) (lf 14295916693)) (node (lf 1040503) (lf 7674638249566820237332) (lf 1040503) (lf 1040503))) (node (node (lf 7822122132367603810436) (lf 125357413204068) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 8486285987109820284958) (lf 4362543145) (lf 4362543145)) (node (lf 16980385949) (lf 1062947930162167856) (lf 16980385949) (lf 16980385949)) (node (lf 70926621089857) (lf 7674638258362913259556) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 34636696870927) (lf 1035951072684589152) (lf 34636696870927) (lf 34636696870927)) (node (lf 8657575997) (lf 1026943871886327904) (lf 8657575997) (lf 8657575997)) (node (lf 16443613413) (lf 5682263782215928414216) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 891820486949388356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1220741) (lf 3162479) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 1080973871396290632) (lf 92919941079177) (lf 92919941079177)) (node (lf 647239) (lf 9372081006510169096264) (lf 647239) (lf 647239)) (node (lf 70926084186193) (lf 8707601871202370748430) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 113810124972175) (lf 878300893853155356) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607889) (lf 900814493943660572) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038103) (lf 936847138716516372) (lf 14967038103) (lf 14967038103)) (node (lf 8389615675) (lf 8191246162823429537812) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 1026927929504596020) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 9371954882630858309662) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451359) (lf 129754385449020) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178761) (lf 8191246171619522560036) (lf 3178761) (lf 3178761))) (node (node (lf 4362330137) (lf 1144046259834699888) (lf 4362330137) (lf 4362330137)) (node (lf 1859779) (lf 8265006131814288850990) (lf 1859779) (lf 1859779)) (node (lf 16175128805) (lf 8191047997842755108872) (lf 16175128805) (lf 16175128805)) (node (lf 3359035) (lf 1062971566440939614) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 163831125229602) (lf 8264843990133075312664) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513271052884099144) (lf 1112479277041090568) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007219) (lf 7674728318260832927758) (lf 2007219) (lf 2007219))) (node (node (lf 114910844559497) (lf 878307491057238046) (lf 114910844559497) (lf 114910844559497)) (node (lf 33538930286613) (lf 8264979100320919928860) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295834777) (lf 936833392875012122) (lf 14295834777) (lf 14295834777)) (node (lf 70926889492541) (lf 738675009874329626) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 50031738740763) (lf 963877535526600768) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 9298023796645367906344) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 1062957272185798724) (lf 70925010329681) (lf 70925010329681)) (node (lf 3277077) (lf 7674728336952530599984) (lf 3277077) (lf 3277077))) (node (node (lf 6644080675) (lf 864776900026302492) (lf 6644080675) (lf 6644080675)) (node (lf 56629748359175) (lf 8855301945472603127860) (lf 56629748359175) (lf 56629748359175)) (node (lf 16174882985) (lf 8707655911099364409352) (lf 16174882985) (lf 16174882985)) (lf 3162439))) (node (node (node (lf 110510650499207) (lf 13087637648) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015240155279) (lf 7084333434206809341976) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1062947927477813256) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 7231817312605183361044) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801122323) (lf 963877533915988008) (lf 46732801122323) (lf 46732801122323)) (node (lf 2023609) (lf 8855401011470265925660) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 999889283538378788) (lf 6107586587) (lf 6107586587)) (node (lf 70927023841393) (lf 8191237158922709663770) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1946378261) (lf 1144024269602144328) (lf 1946378261) (lf 1946378261)) (node (lf 12953575611) (lf 1135006073687605300) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 122057804218462) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 999906875724562492) (lf 3178789) (lf 3178789))) (node (node (lf 125906229436579) (lf 102266125287482) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 7822320312737077985344) (lf 14027399367) (lf 14027399367)) (node (lf 200119438647396) (lf 891787501600555016) (lf 200119438647396) (lf 200119438647396)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p40650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4354068839b084242e486085fd21d2074c3ba88650ed20594073900f1d8143561cd8faf0bfa20d441c90b910ca210c78287750f8e07340e9836f0aba0cec0c5850b0a4a05e425280151d7a02940a290e6a1a30e6c21c843321aa034406280c9002609ac052829b0f42219441a87950bfa43440c58f08a1ab43542198faf0bfa20d441c90dd10ca210c78287a10f8e0a6c14e837106de09ac116823305b60cec06480cb1e7a006c009801d02e6028410650ed84d60962874c5631f6d438e21c843321c605f48748f8501a2405c0528ea9002605fc06281a71de143a6871817d087243a40d390eb01a2405c0c081851d0143ae0c08f04a1d3438c0be8439086606040c290e901a2031400980a4a1d33c148638ebca1c710e48718f8501a23e2421985fd1066218c3c990e91de2069c28880c50192006c135817b0676096a874d0e31f1217f441a88650f4220cc431876708723e14068843308423e2c1d1829b04d6403c0648ea9031e4212871c4390866438c0c781ad034e0e6c8748f091e0a17f4068883510ca1dd40e9855d212d43a61cd8439051a42e42fe8faf01a20ec41a083ad1451439e06680d11bf1438e1cd84390866438c87385fd1ad23ebc78480d10a220314064801b003e05ec21883870da60d42873c8351072219442187a10f8e0a6c1b7826b0676032406580d100363c14872c51102f5435621990cb1bf237f406885fd0192435441a50e3886643742fe8faf01a20324135829b0f4221943e290daa1c320e41b790df90861f1a86ec83910861f1c86dc34106dd43662508524a1af210c3bc50d590ca09ac3d0829aa1a71e4c431879ea173108485c8832905f20bc42d886ea1a309ac867c34104b5433634886e8a197016c06680c4a1930ee402185a707a5431e076901ca18b03b4861c51102e943062fe8fb2a17f1e9c3fe50bd8d561a9c2aa50bb85b6084a3b6c8430ed942e643187670682059a85bc4a901da011c08f50b585b20b5c01350b3846607d2858c22d053942be36c85fca15b0d044ff47a7903a1e9a855c0150155053e129814f012d42a602384ad07a1429e40e883aa14b10a42178556a07b1a9c1c5903c8df31a9c37c434f8d961ba2177c2d505e20bbc1a7804503fa03b401350a3807a104c1ea50a185a6045c19782f0a1330b5484c509f80ea42763a588630e7d1fce3f98422a1371f543fb509987120d3a84bc41708ed1d0e42a8742a12b122c29150938e9a42464328834a11f0e1419b83ae869b0b340ac834ca11b0b341a6508b85fa0be40d7508989fa06840b2508786120eba842c0e702c9420e3a687d590ca1f52840c4a50a4941fe0a8809290db041417347bf90da1efa83ec38d050141a61c69068a0cf1a7483347ad8612055239bc7370f5a0b9a83dc5970cdd41e6096847f096941de82582e6a0eb1a9c2a686f90612130a39cc7b10e72201c24842878d4e0e141435073882e11d2838c2cb209b19e4826506f897a155a836c49b0cdd41ae1c183aea0d3088c140504d8d3a0c7482650518d1e414282bc333070a0aec1d4504f8d3a19dc7e686b31017415c4054fe184720bd47f0878a8f671a74827473b8e761eca173c2cb05cd417e353905ea0cf11fc3599065892a418e42c906190d6200a82fc6c50de941762b381b0a0b70b4c195869305e1415e43688568f6b0c9c34e90568f1f21243c7473d85ea1ed439e88570d650bce16982f2a0830b5482050598d8a1ba282bc23d0d6641563c7884910b9414e30886e8a0a31834374504f8f5a1cdc42c86b2a09b1acc172904ba07e2162824c391035d06d62528124836306c418481b4a08f11fc39c880709291f3e39d87cea08b0e141d750438ada1492820c37f069d1d96435876490971cf442586548ec7408c3b1503f90d61eb281ec6d10df140ee39e87b505e91bee35386faa0731b1437bc6a70ded40de1f88c70a06b1a9c1c786faa06715b423a503189420f42817c2d50d4e1b44337502d88fe1242815c2d305dd40a62398526a04f054404b5025883a0252811c86d10150a1e36286f6850b0a141838286a043042c80fc7d90ebf210c3af501d8a1605d2176c2d305d9406e55a8b5306ba2d5a544c2d50d960d52531ca9b15120d8c53143b185aa0d3a1d6c3b105f20eb2622cc1b188a1c7c6234c49984231243818c4aa0330e1437c5017807e029280ac4bd07cd404e1338041014d404641b87d790aa1f5a25bc6a3096d403e01f818d0149403602183d287d30eec1f4500b8086029a804c261014d401e06280c7012a024c09e838d1f930ce47e4500590c61e4a801c3b50b160f1a3cdc3b50b1600d41e347338e661e6a800c035076a0f1c0fc8fff8fb61e1e40e87869ffb11341454ffb90ca1e527fcc27101653fde0598fd39fa61e527fac44d08f13fce01a823307e63fc602980769fdf09bc12c4fed84a202527f5c335075d3fa62598655101a3f9e435884c8fbf218c3ef4fe58c6e17ea7f1c2e505ea1eac7f0c86d0f693f7e02c80b29fbb093404a4fdb87221b147e54fd990c61d2a7ebc8630ecd3f563b48fd390ca1d323c1c8550f053f4622680c69f9f19f43714fcd88fe12ca7e5c6a70aa21be27e4c6a9044a0c4a7e3c38b0da20d4a7e2c6a71f8708a42de4fc1898604d427a4241849e0904189420380ce0fb20fdc1fb0406009a357c69d0d5d2a2e18b83211515) (ReplayFast.packedGroup 6 0x12ce35184b290431a8c7e646b18d3a1ac2359c69d0d6512d635184b48de71a7c37943e3876e0f8a172c2cb05c90ba616582e887c30edc1f047d185aa43c23e6c453226d1f063e887c08f231f443c8475790b61d5a39ac7cd0e691f2e3e687ca8f3b1f343ce47898f9a1e223b8c7cd0ee11d563e687548f7721943dd472d90ca1cb23c0c8650f01140e41085029023208440848079042201a413c849104d20fe435884c81d721ac075482590d621a240ec86b1049205640e88748f9320743e44813908621ca397c8550e5d1f8e42a87e28f6f218c3db472b90c61caa3f8c863107d1fbe43188148cab214c32a47ed90a219523f5c84f0ca9140e409850288471fbc21147e98fda108a3ddc7eb08451ee63f884228f6f1fa421142f58f760bd23abc7b905e91cc63db82f481d71d5c07540118e620042396c72d00211cd639a80108e5f1cbc008472b8e5600427efc4411fbd45a601e83d2a1470ee485150198d4e40621f6c3bb07d90f961dd83e484070eec10146f58d4e1bd2545c32315150d5616a835489130ef424440f585b203d2178c2d305e13f0e3548fc28b7b1aa42de43eb87760faa1f3c3bb07cd15f61df857c879f0ee41e743d787720f5a1eac3b907a90f4e1dc83d283d30b5c0f444c38d56130a255c3b9095542a61dc90a8a21b1134886500d8772403240cc8431031459e3ea87408e97218c3a5916584f602ca2d6c57f048e0842255c049095616b41eb514b8a12452a8b1c3bb07f642a28b0c44f20dd457e2138524a2bb09f41894845903a21122d2c5990b4a19ba8adc3b909420f5a8acc6ed0c59455e0228210a2ab16c42f34fe1864a3f828a9c6d909ee148a8a8c3c7229f40442fd47498f9a1d2241dc3f508bd026e40e883b0c01026604c8013013545363638fe78d1e1ba210bc41709e5083e17a86551fce1eda00bc217002e083a8a5c5070cdd200e21f8802a2931074049425384a60c4a8a3c25b228b1ccc3b74a2b85c204423dec2f50fa21ef23bcc34114551da64328768883f107c3bc4fc989ea17b47e485e28aeb17b42f585750b79450e34386e8a2830db421f9140a0630ee420a803d2061450631b84391f5d0f461dc83d0a26f14440d39136a27f0ef4218513d877201241e94fc785aa3f1a89dc96112da1c1c4b451398a0a149289bc1752227006c0624793a2261e4a89ad0f10a4d44ae1c1912b036d421e19a908702a944c61cd913086a70b541c48352a26723c448b828f121d44c61a08a28a25f0284443512d85aa0d4a895c2fd074d44a686b81cc8ecf1d9c08588630eb1449e1cd829a86db10fc1b651258b4e084a3d4c7cd0f5142062b39080a2470e8c7c8484d909a1952890c169001a097288fc03f030e03b4092511d868236f288dc3411e21446600e8210a22b3f5c3e1510f8302436a885c3b9082a42a286ec181030a3a0a84bc57f0bf5107e421874486db425c1b684471ca50db684b836d0db2437420f84431f0d107e219841f0ad21414293852302fa122c068818d031611dc7548ef107de443c0c787c70ece218c3e984a11ef600cc1e250f7803e10c241ac83510ca1fda873c48b0a51437684b84391f091d6e3a0807d90ca1d6a03dc07d000201ea84bd0dd212e110c7d950dd86da425c36f90dca12f43dc1b686d9086615a4282852702fa425c0c6818b222a39ac7608f0903260e6c8858dfd01b6439a88ac5690db21414293818b031a148c245817d08661b7c1cd8e6d1d863c2c0c9910b1bfe036c23b83ef081e44523aec8550eb9445e0738168a22b107c7858f9f1d8600cc3e383c50ece444e43187d2a12f10cc87b856901a2425a888c2230505443e263855686a30b541a8510d80b60354062510b828a1f1c884c1cd220f1d9c4318772a20b016c06680c6a207016c01b80cd012944060eb90ff8ffe1df63e6877ca1fb0e6c0e950fb86b6096a87cc3b9007a104c1e950f786da10e47d786df1f61200e21c84431f591d963b288028f8b09bc14d454385b608521b6c43906da3e142a18e531f121f1443190f5906617f2860c0e702111f162228f870a0a15a4219874b0ece1f1429385250d2243040c7826d015e01348748de4a183141482c85588f8b05f40c6818b1d523bc40c987c68f2b04fc08f436d8f8a06140c0839b02fa150c1b6844504da0a6c3d08865106a1e542fe90c104b63c247608511067643ce0768178a1e31b2c1a850ef886243ae1df866e86db39ac714836d1c2d43a601b80db01491f1613787c4a1cf106423b47c58736150c14d90cf0f421e7c4328863106a1e543e2874b0bfa0dbc7358f090676111412c90c100121444057818f031605da871c26d053543762218fb496b321943e24b5596b20d5c5aa50cf8682433c86ac36f0f26218c3e150b986660ea2842d00510651f1e21090848a8710e414690e30f8e3e1c7c48f8501a217f441a88650eea21c42a1817d21a1150e7c583a30ac61c942a181d28f8f10e414690b902fa0e6c86a818502fa3ebc8758ebd06db17f401f80ed0a1620e40bc884306761f1c1b682db0369435606890d1814a02a40208268a17310e4871839b21a2063c86a80d12172437443288350f8a17f41b78f090676062c28580a5002a05e286ec0d10eea1e840e681d3053609ac7e8801300b6029486e856303163c2a86ecdfb1e0e05140c38ebea17310e487190d1031e)) (q (ReplayFast.packedGroup 6 0x1f7c21f83e109621d0403e81ed08a614149478ef30316069c0bb838b0ab54a3e28281ed08a63aac6f3814524d23df401980e70216122c2b3928d8a46155c2aa928b835a40e20f6cde703da005400980191caa111c72a928b1f0a0134755814524d23df40198d351a724a34779818b0a1640740bc818f071245ac3a787510e86435c03a81cf07de157442185250a4e06dc24d84a30d96130433785b907d54a3675580e7032649c48b583ef0e9a1da442190891f194a2e0268eab24d23df4019844107e649c48ee8ef30e7e062c944cfd9203a063c8b55287871205e20f6d289250e3e146f38e55009a111c0f68ef30316029405580e104c23cac8dac27b1fef3fdc8ba41eda4d23df41f7804d1d56051401983b501ce064c8b5874d0e9e1d4403e87690e5a1d0c86b810b021242240ec8073039e122c16d8f8d045a07b42ae844f236a12f479584eb0b82084a944cde71caa013475592691efa00cc93891dd1de61d040c587d5014a02ac070826504c23e3c8018f2aa50f379c72a804d1d5649a47be8033076a11041f9927123ba3bcc2cdc7410e7e3f648b5818f1bce3954026818b014a02ac80e80e101c609842cd872ca50b0364941c265014d4a0620f81cea4ff09ec8d0527d834e144406280c90862006c13f924f02f549ee13d91751fa63f7a93cc193088e02d493bc62b24eb21143a95273809a1f1a938c02b009a47743a0873f0ed23f643e3514d8da6497c06543cd877210c425083d107ae14a41e6914ca4df064c8b5526d81c60cec0bc526b89420fec1e851a5876e01640c9872d234949a602184a108220f42933c07305b608b41065265844e15e40f452638b163f92129c5670a45090e121825282a7054c0a68312a1df14142b385250a4e128c24d86e523f243ba8aec0c522ba031a930c32f05e11456065851524bf0e1c1a8525d8786258a92dc02703b23fba92cc1c10215127e24f91f8a4af159c292515d871a457292ac26b018d43ce0c490f2a4a70694928c43102f2493e3698350a49b14142914599839a063c065449d87a20f4c2cc849ca497038c006812505b607e20ffc1ff004d06760a2810900f60c6417287ab0f5e40ec3c7819d04720e640e65249832e491e27e81648a97110c0cb84fd0a961bb47c8524582f206943e8524389fe140424a9241900e1fb291fc50b242703b48b784a502f20694909523d88fe12cc24a906110191ade34686b7205548ee25483d0a20f441c0e75239a0761e2c11e52379fa602d291ac19b242d48ce91481cf2463435c3a8520b8326482c90a50278072409a917c147039a0c5c084522d9fb2485a034c06906251f1e0c987c7016148ae073810aa453111c0cd80b0a44f03b4912c039244712940a8811ea4430e241a8521f8c92185a90ec4b90911486e25083d0a43318842fd521784f602d2257c6e7095e14a290ac18f0326431c77952138fa214a2908c52902f2483e1c487d0a41b013403a51dd828a01d28edd1db0162063c0c991dca417062477952098b4240321a5c26d23350d1e1a3834b041d481e8f7874ca40b099c02080aaa4073e3413891fea40312c424584f0a3ff11140d080b4a3fb047434c811ea3f70e041d451f98be247de2f7866ea3eb047408f8699205547ce34b82f2a3e3063c80e51ef9ff645d60ee9174824f049c0fa51eda29619bc2f88430a3d715fc1e351e9845a01da8f3d1c1213a01ca8edc5050a163e34779844523b5455e01082108b53455c178412785b6048609380150241166e0ee8f2a879b166c2d483cd229614a4303c6070861479630a91e38dce44fe372914b227e19ba2bec57d0b620f8a8f0c59f0b2e452c29385250dca41b28efc3870fa147768b78ef2a3b70684058515b8092456a8ecc5a122d1475e2d0919ca3ab0ff41e951d3809216ac1eb507b8b3e41ea8e8c38f0ded473e2028842a39b3f648e051cb888e21a28e4c4290c2d471e3998feea2b716ac8ad51c59fb2470e13d8fdea383111c42951bf8eda108a8ded167078946e68dc84a78be217bc24ec49d094e19ba8ddc7df0e7d46e632485a10c2d46de30d852107ad46d61f7918ea36700fc09251b18082098405151af8b1607742ff908504b10d4e36a8352a35b04dc8d5c13b004d46a67ec80b0a34f1db43a880b0a34b1d3405851a38db217fa07fc3b50f021f5439681f901fe0f2a8d0c0b71fa609628cfc5a7233b010c8ad519b83ba09628ccc0fd03e9104e20983d0a32f122c1eb519580be009a8c9c6310bf5464632085fca31f12f41f2518d84da46248c5c74d016546267fd826d0f76461e0078258a30b459c1e35183823e1a5c104832f205546061368ff7202945fe13d917d83ba162c12c90850bf545ee3ce87f2a2f3010c0525177883a13d28bac27b04b145ce20883cea2e32114315516f81da05d28b6c047095a0f5a8b5c04d016144de02680b2a26b114403280caa1e33f6483c44f38b8a13ca83cc26d01694056136825aa00f093404b4fcd8ab20e2e368838b06a13f060d09089000e02c243ac2710c5921ce20283e890d7114403280c490d301348b2486584da02cc431c00904b1216e7ec885584da3f7a429c04d1ff1214616a9134909f016c803484d8d563f0241dc4351075053e01c814e90931a8c83c4843889e40522dbc6a10b6d0f161da83c487930ed41e443cb876a0f2a1e3c3b5078d) (q (ReplayFast.packedGroup 6 0x6340ce52bd84de4af2962c15122914b0e2bf900ca57b1fcc3b8879d25793ffe7ff81f6822b009c08a8214a58308b416152bf887e1eea0d5c1ab01894af69548164a577156c2658558a57300d42c583caa56b016422080b0a54713041f35215805e0f1403a848b0f29480e95a819d007e39549018ef3030e029406c8f5501da142c80e81790712111c95c875121ae067490a92a310a14ae60c3921520f1480e0ce92971f1a00fc0c692030e9a1da484480e32445480e0ce900f01b23d5494b9202a56f107404c52b5a34e3df41da8e55033a00fc6f3802f009a4a5c7c692290e9a1e043ea92b51de6061c05280ab01c209841328f2b1f1e07742c5872d0796492e245924aa56b39548d38f7d1bce013494b8f8d25671114958d2290e9a4a9627e83b50f754a5e0ce90818a0a06348405279861a06da8c1c0ed223e460c055523b841240aa917c41523b1469e0ce86ef807e15ce208923a833b1bbc0ce8d391a6a016c01b857307de033404a8093029a090c87680a5252e062c77950eda1960e34882485b88a606b486546ef9caa1bbc7c292791f1a11140cd922f1eaa43b4779818b0a1609c405a874d0ea23fec86b92a510b600248d3485b90b600348d052798dde3e14957819ca1db067475592691efa0ed49578f8d088a43b2917c19d00be15cc1f7803701b23fb28d3c26d04b11bbe3778e5500b2067401b818b0a16029406c8f55245e3e340cd92290e9a1d4486b92a30a4a149c24591a6a45f067401b818b014a03647aa850b0ace495c293929f0e9a469e42d80e3162705e4907817490b7067401b8eab24d23df401983b500fa1f5439681110796076491746ef9caa3bcc42d86ef1f19216e0c98eab088201648d392908ddf3aac77980e724d23df472a844100b2067401b80330a0a159c5898f5510b646943ac87d303b21bbc08883cb245f0b6c0f8857f1e56093410946ef9caa3bcc0c98eab01ce01649348f7d0a0a159c5898f550066216c3b98759245e123c37750958746245a377c19301ce016422080b10e9a1da40b2850109fe1d4c4228d331a6e09c47c8863b074649e431681cd0b6a16cc3778141041d2c4e2b983ef033a00dc75592691efa00cc1da80d9250a40241288f8f1e5602642c5813f03ba1cac41987590bfe042c36c90948ae7067401b8d350ae63e1458980cd254f101c427c45100be0fa442783e6962739549538b12a55f017c1dd840710854a9e0ce80370316142c05280d91eaa4abc7c68445033641e40ce8037014a03647aa8eab24d23df401992a6a55f067401b818b014a03647aa850b1d5649a47be803324ae0f143ed87d30e664ab67ec82712557218c94f52a9801a096294fc4471ff12c4e72a819d0ae63e1402f83bb1de6064c203884303622aac4f780a1162515ce0ce80370ae64a7c72a80cd14cd4a9e3a687510faa435c1e292a589164a9292bc48b24ad4a7e2b9850b0316067494f80d91eaa3aac9348f7d006609c47ef874d0faa0f1424585290a4a10742b38f9120be3e343768af8a54b1494951c55d2246074a950c31d0d614a7e2b9819d253b00dc533c18b014915ce77985731caa299c94bd2691efa0ed4755843308a63e34876d29109fa46fa533c19d0ae6395486580cd00b600dc53381312291299e8659105071a033402d80371a6a34e420e8243012915ce7558ef324d23df46998d370a97064c220805901ce00cc8d280b10e9a1d3c3a8807d0ed21f543f190d7245e4a440b283e307c213fc2808573078a123c41f8655101a1cec259814102120774172419d833a43b20f6c57707d906760ce8019002600540f68eab1bce05149348f7d1a6a34e41f783f31f0a210c2288f8d07d20f9c2dc84bb0a963bcc0c5850b203a05e4218929b034a1b4c26786f914ce3e422a5c19d002649a47be8de707e63e141f781ed08a20f9c258801910863e3475592910ed2205c2a550ed833a006400a81ed252e3e1422890ed1de6062c2859253a4a64072927c1a5249d43b60f692971f0a11440ce80411e56004c7558de7028a49a47be8033253a3e34948876f0ed61ccc3a1807500f60024876529da52e3e140ce8013239d4a5e0ce80151d56379c0a292691efa00cc02991dd0e821d143ea90d7253a3bcc0c5850b203a063c0e7855d252d4a763a08de700a606740208f2b1d5649a47be8033076a039c94cc1dd0e594a3e3ec87dd0ebe1d24564d299021506760f6928f00ca11441dd8eab1bce051469a8d39033a3bcc0c5850b086245340d38f8d15920fbc1f483e70b7212ec94d84c5099e14a47c8905f14cf1bb4533529b8a4e149434886c70cdd4a660038074959307b40ce8ef303160294947850b08a20eec218914d017a02940678f55080a09bc564514d80ca11448a68176a4bf1b4c92f419d9d56039c0f6928f00ca114494c8f8d25221dbc3b58fd70ed21ccc3a1875d0ee6205c0ce83ef07ce12c42a5419da4d23df475580331bce0514085848f03da4a3c03284511a6634dc03a807b0012013c028819d21db08cc7aa90ed019e031a94cc1ed251e4a4e03291cf8776473a947cf8525264a3c7c65293a4d23df46f383f31d56014c01991dd0e8a435c3a087d50ed207b40a292911de6062c28580a5019e3d5494992978a4a4a5624583c4a527157489181d6a523039c924528f9bce014c9348f7d07e63aac01991dd0e7e) (ReplayFast.packedGroup 6 0x1f4848817f1de6142c02c8137076e09b45408f7d00662a847c792051e5607741a34aa184da142c1f785f5202a0964134833b001a076412681790036025c09f8aa109160f0c8d18528954300cc1e5810f0afe42ea540c0fd1bce06740be8037014a03640558f850afa04dc1f7900d23b2169c134457d81fa379c01b819d02fa033405241379caa110402c80fd1bce04dc755920b0a2a3cac0ee900f01b23d5413691a08a2b03f46f3819d02fa145477980ed150215f47aa4a8181b246c22bed181231a0cec27b81788a2b06740be80fd1bce403c06c91db1eaa1d348c0815d23110dce1048120826f395402c83b701fa379c01b819d02fa05fc779850b014a03647aa826d10aa1d347fd81371e560774018834784ae49b439641379caa0164220819d02fa03f46f38037014a03647aa88550e9e1f8c1f0874d0faa3fec136817f1de6142c6998d37240a3e3c0f48259067600140f1817902ee04dc9348f7d078e46341e2858709061b0c92b8655036e1f041b9908c83d311048c040ff8faa0f1207ec3471efa14541f98f8507760fbc07f806510863e34221845107d216e42dd85b1033a05f407e9017019e3d5401f857d1f1e481479581e9004e03b469a8ef28afb09bc01f83bb076a18dc540862b1de621040768ffb24b5145607f857d08a201941dd819d02fa03f480b80cf1eaa0d1c7be8aa11de603b428a81a524a213dc891917b1e55448e1a38f7d15423bcc0ce817d0afa0eec07f80fd01da00fc0558065004e076480b80cf1eaa00bc0fe911f09160f1469cd1c70fb52a862be8aa11e5603fc0ce817d01fa405c0678f5500ca0d1c7be90811f1a34d627e917a9543067407f857d08a201940be80fd202e033c7aa83471efa0ed49028f8f150342042028f8d07d213f42d884430c6e4b322bec19d02fa03f407f857d247e3bca2becf8500a603fc0ce817d01fa405c0678f55007e0d1c7be802f076a15f494a8f2a8afb3e1402980ff033a05f407e9017019e3d5401f80ab068e3df401783b51a6a34e49028f8f22822a8403a813f094a2a04090842f09ee082417581fd0f76452c3f0857c95430ed43a08ffb0f760574543c26f04b52a060ce817d210212947c6852909fa1b643dc8f91214e464207ec0ff068e3df40ce817d1a6a34e4755817f028a3bcc28580fd07760194228843115020fbc1f383e9097616e4421929b1f1a131426785291f22417c36386ed0cde2a8434786930786041c5434a8181fe03f422883bb033a3aac0bf8ef31502142c218819d02fa0054927901c95030674755817f1de603fc07e850b02fa0eec2288431229a029405e80cf1eaa01940a283bb086206740be8d351a7210141f383e9097616e4137929b099e2a0207ec19d1d5605fc77980ff02fa448c00a901d034a01042858179068e3df47c283f300a6051401783b523ba1d04795819d1d5605fc779850b02fa0d443e881dd0cb214a4293872d05e6135c26d80fd1509448e1a38f7d1f0a0fcc02980ff005e0ed40ce817d014a033c8ee8f550e821e048918f2b046607748cc872ca2473e1402983471efa0fcc01791dd0e8a435c39f87df0e821f543a480ff019e3d540ce817f1de6142c0a283b502fa48148a083e1078a1fcc24592570a4a3e342ae853d2246075207fc3471efa00bc1da806d033a05f472a804d01fe00fc80b920b0156038413282611f1e3cac2c581dd088e45ac3a687810faa1cb492592b8a34f1d543f95083805e11041f9916b21060f1a07fce55009a0d1c7be802f00da3aac8d38ffb01fe010479591751ca903fe0ce817d014a02ac070826504c23e3c79581dd0b1603fa8d3c74d2395460e2d082688a2b03b48b7851502e5166e21380bf22dd15ce0219182879b1a5c91d434780da06740be9179068e038402183cd0ae63aaa1e6c043033a05f405591791a6a34e40bf8ef30942142c29483d7079a1a3c30980bf069e05da1a3c0430b323e141a383ef24351666021926a868f010c0ce85731d5605fc779819d02fa45e40678e5508820edc02180ab04c23cac016804d00da166c8ee419d833a480c96383471bce033480b43478b323e3c0ce803f258e480c05280cf1eaa4814795834700ca469c7be921322f707741da91cf1f1a110c8bd8feea59f07741e3879304b116668d38f7d24060d1c2288065076a4b1c0ce803f014a033c7aa859907de0f9c1f484bd0b623e3431b844324064b1c0ce803f014a033c7aa9213259b09bc8b8d1710f714a5e00480768b33480c963819d007e02940678f550156469c7be85f5068e114403283bb005e09a494b8ef301da009c0ec81fd024a0474245813f078a1f6c3ec87dd0e66435c3a4825900f609ac1478598a57b063c0e65297a426469c7be9203258e067401f80a5019e3d541a38065076a473c7c68443032e4af2927d24f02f10d1e8d38f7d005e0ed49639203033a00fc7c2805307e60d1c7c79205014a3cac0678f55252b08cc7f981dd0e821cfc39587810faa038c0fa82db252a049290ad1bf02d10d1e7c292cd1eaa17d48a092cd1eaa469c7be83f300a600bc1da92c7033a00fc6998d3724261fa43f987430fae1f8c3b8807700ea0f1c90a83c507c208dc11881430b02161c07180ed08fe3bcc1a38168a4274b1c901819d09ee4a5c7c684fd24263bca966d203033a4b2e067900ea5930d443698430a58f)))) (q (q (ReplayFast.packedGroup 6 0x3ef4043808f07aa3eac04481511d9e061452392af1f7e1584521851f13c2278c1e189e4948f3edc1f88a1f05c209347a74a439476290c1e18a46a65715b427584770896112442653298aa24c9e1c886fa957b190c31f8f5a940b281422c8a0295772aec9938ab906ae2af2993cabb06b20d745b95185809a45ec03b4b8985a60b640da487380ca21ca55dcabb16e20d8c5c04b7fa30a2e5c5bf8357171146168c28b8106be2dca8c2c35b06ca2dc2099c02f230a4c92097c133025e009a992c3f7005e01d2991c43b0165427e21d804d213e02ca8d9c2d305b246ca990c02f005a33ba98fc7f508bd4c763fa84609f833f5c7ec84451f814c6e3b687faa6331fdc22f53178b2e452a98ac43b016902de02c8441016d4c4e21d845ea62300cc1e252a18cf24a82987c43508bd4c3602c804d1bb14c2e0268076a613190c7aa4aa185360db43d38aa0a60f039c982d1ff26073f54844530188721eda97fc64308c14bf60c784b10a914bee0c78556a5f3157429552f780b20f8a97ac38d05054bce06880a4a4e305fc9384223812602541118152a02b069c80a801f01894a1601b9284a5e3113423b52ef8dda151a976cfd702c54bae02c83e0a5d30d043f9879d04b54b9e02983e0a5cb426c1e25273828a05fc073810b0eb23f647eb9272a41f006c285818b02f240749078526a5c700dc05252e18f1e1faa96fc407012e13541f352dd843a08ea96dc54d20314b6628881768d931b1c3648430a5af004c00e8214a5ab0fc422e52d3877210c2955c6790d6549b61bf912ca40701948d3c451018d454633e832106ca21b287ac05f07ce133c049508d871e40e2801c64310753d5621d845f1f0a02ca685c6c50df131a606e80a898cb191c23a4a49834213f48d380b08a9734dc41d40eb87de03f484680eb1bca37542a58029006600d46d28dc7031a1fa613080aa8a9737542a587d70ff210d43f4454b878e15fc21a854b1b8e400c6f582650c9218746f685650c72117452487f5019e3f648e18d908a9731a4632804104c2058405580cf02fa062c0c68d911b6e152c6d24d07891245323f4c45d0aca37b2075c43907de03ac7a9802f0fd23ca46838f891a1615fc1e387d70ff24aac22e4d0b8c92099430e8f8b0aca18e422e87f51fb2292406788691ca52926054851f1491341e1da858b24da45423f4c04104c23d54055818d1d511f9e0c580a88f1b149429584f70db20d263db90f482c3010480440eb80a600bc1f780eb078e0f143c686811a0e342c0b0845d0fee1fd43fc8ffb0fbe1d0c1f183e1247601d403b856f08fe12540a18149043a2004425903b069209e412d41618aca3d6a075c053005e0ed43ed87d30fba1f5c39987df0e921fe41f183e1247601d403b845d1076050c0a4821d0ac218843f484830966203c406878f04720774395825f05a20584075478d80a600bc1da83c7078a15fc340878d0fce1fdc3fa87f90fbe1d0c1f183e1247601d403b86a10ade11fc24a8143029208744028807247a1e3c11c92bf03ba13ec39582d10fd91f9e245805308ba20ec2ae85610aca18c490187e70e7e1f7c1f084b1257e13dc2918f9704ca1b9430b8f9525a310a4966d0a50aaa0e4437b47e780a648ec03a8143038248f41f087e70eaa45ac758900f2102033c72b520380a61d043f0923b00ea0f840a1923c8f1b00bc1e380530b02480c3fb87f50ff21f7c3a183e307c201d403b86a1043a1e32963c1e1044209623c6c32502560f1423f83c70d020ed480187bb04721e2c3c6902320c2208424a84fb01f620fc167872ca55715947c547af8f1e1eba943d28722dd4a562b78149249708e49258590a4fb48440ba526d8c7e3e2a69ac5051a69496e2178616a49f142c292524b903a1e32901c6351075423684683ef01fa10447bd92031ea148fe01f818d0155480e0298435240648ec753900f2102033c7bf8e510ac248a47c2845ca47700ac8ee5203886a1d0c3fc9202a3b7192402182650b42476a909c18722dd482e02185a7048e0f5c1308017023602aa901c45d0aca3e0a8fbce5508b9476e05583d70a4218728d1c50b02f1466636c8526a31b0edc95f517ba3521cfa8a6c61d0c2e1b1c8fb512383ba0972846c4111bc54056229927c821f42ec0874f8da3521fd27c2c7550ffd3df63db87f49eab402413080cf0156394c0be927103163bc2795c0e723493bce0c980b09d57379c3c4c789107939563a487fe9bcf07740fb4d378fc61fe269ac4530aad34ce84885fa95431ff422f419d80561d0c8ee41379fb21e7a07ec0fd1bce00dc0ce817d014a03640668f551caa09b409b8f8f240a3cac2239175200a1ccc3cf8753016a06ec14d863b1f211f06222819b016904de07e8de7033a05f401b80a501b23d540668e5504da49a47be813707b2111c31b8a8110661e7c2fd8299053616040dd8399016a1d4c3a688450e66462431590150d8608742db815d211a1f044184a8184da3f6480292aa8f2700d43c990028afb3fec7f74515875a2ef212bc01b012d04de09b8eab01fa379c7c2857d15023df40a88e550882016428a8f2b006a077490583b7006e06740be80a501b202c47aa874d04da3fec396825701c6056c19d91f51de605e40b982fd05f20d1e28881b6826f03f46f3819d02fa00dc05280d91eaa02ac7c2857d1caa470c3a687d51ff6) (q (ReplayFast.packedGroup 6 0x41949554b7587460e7c6f58f590bda0fdc0178631056e118c00b87f70ff23cbc3ea8743078e01ec0f98b749b072b8457183c315d1290e19a83aa810713941e740218116020c044813f0aba00846c18a4301fa11cc2f64d839b06036c07e4d838302061406d8ac39d8e447c78740218aba2b0c6c1839f030206140418089027e036406680ab004204947438ea31c3a4074322843b031e118487f81d4804300846c3c21304d1360e06c80cd1eb239641d18ad58c8a10ec23087fd15a31e9c8714ac38116020c044813f0aba290c56181d7039e0e8c7ac80d31cb2066c2b38f929587435c3fd80d9019a3d6472c864508761182521c39f03ae1dd45ac8a43156a0eb4523c2bf0bd9290e5218ae915ba2b0a521c9cf06e20c640558add15c22bb457183c30b2a288e35989e1903a21624ebc0171e71273e0f98370810f1b9c3478687010e273c4eb8e0b15a21b9c4eb8e0b13c2147c97149d793c2273c04386e70d261a4434786870cb2288c28f86d90ada275c7de4a23805200bc1eb8faa93af157409f8a231cf2360c6c38f972662275c0678f79075a0e6c9978acd15da2ad43ba8777063208c45ac87432542428c42b804f20760cf41b74a23809a10ec85187430ff245cc7d589e587ee11724ebca4713ca276c4eb81f31e9d27864e7813f010e1b9c7cb86930d221a3c32c89e11c162b548079331148e3b3c3d68f4f00560b844ed8a1d1486288c0c581c30eb23c5c7eb933f81ce023a995c44b08ed46a632685eca2ef10e431e845ea1474c9403a8fab07de0f3a56ace0b027e3e5c9988ad51d9e45dc7de87ad21460e6c7bc80cf1cf24cac29285050a163efc0d88f17032e158455650a3a2ee3ef47cb93312352033c73c932b21451eb619a87ad07554cae0c5809d1e2e0f5c93883f71f5546a68bb8fbd1f2e4cc47bc83ad23523d3c00b80a10a4a2b9c28285611f7d46a6170823316a545de0158f972662034406e8e791ef20eb41cd90a30142062c04e80171e2e0f5c7a7927124e63eac5eec2e107862f72851c5250a0a142c7df81b11e2e065c5544ad5a66200fc0c6911f0a4a049478b850501c63efc92481971fae1dcc0e681cf073615847bc80dd1f7927864e786e713c2054476749e1883a2782523ca471f2d278637386910d1e2784343868f0dce1a4c04389cf15a204fc7cb8033006e029404a817d03160074025805b00be3c5c1098e791f6e039c0c98f4f08820b8408491a90eb12b4604585ed01b2036c3274a578736438a4e7c6e71f2e1a4c348868f22ee04847678185139e2b4452a8ad5028a382c851841d1f560f0c56749cf8dce3e5c348869322ee04847678185139e021c34786870cb219c417082df1e9e005c52b8e0b028a294453286b115ba217452c878f073608e47bc821b0542294a56ec2b30759295e7cb81211d9e0b847a7803b0426008452b850b02f248840ba4a579f2e3c5c1aa834115ba041452b51778dce273c34986910d0e147c9958f4f22ee0634767532d8326058a8bbd1771f2e0b840508a74a657273c04386930d1e44c605080169443008410949e3828a07324e7c6e71f2e1a4c34886870cb2403c7679131201e3b3c51089cf0206278c28f917789ea10740a28e0a811f0d040b140878dce1a4c348868f0d0e1964043808f265600dc8bb80a4a657023c70591731f56403c767802b1f2e4cc40a2932d0e8201f499551778a3e45da99ec4b1266b110497549e3938e276c08289e2811f023c705808d1f2e03647bc83ad26620e6c99a83d51d9d4cd699a933b94b22b3499cc10515c5023e7cb91731f560ed4017808f0e821cfc03e876907aa3b3c0a281852672147c050809d03163c5c073929102123efc1708f4f09de085425e81d91f6e014c39553399f2e29541708f4f008202ac1578f79075a0e6c52c533788761172047c22d265a023c99b81451d9d4cde09093358a3e13d2047c02f07de023c03b43d5831a0482047c053080a3eda043c6e70d261a443478687010e0f5404791731f55023e7cb9331011d4cce0d0916aa66306140c08ecf223e3c5a047c13f1c164cb43a187f90e8a435c39f8fd906723e5c04783ef26623ef406880dd08ca11bc73c8f79009a0e6c91481cd1f7e063c28284d30aad4cc67059331019e39e4026843b016248a422e81931f7e157478b850503161492998c457027e3de4070839b265e075c0e6851f031a15840c781551f7e04d469a532f8736075c2ae85610a4a14147df408f9c1604fc99687430ff21d1486b873f1fb20ce499793331f7a4cc40479334a6631d0c3fc873f1fb20ae40678e79009a10ec058845d03864cc299acfbd1f2e3de41d6839b18062b842b0818d1f7e055425f84eaa6673e5c06880dd075a39e47bc839b039a4cc6570819303163c5a997c3f71f7a034406e8e7923823de2996c02f045a01ec03983ef07ee0fcc0258fbd1f6e15b422483e90b9211d21eac6e7010e382c09f822d0d261a4434786870cb219741ea83ef00f61d0403e91731f5600bc8078ecf027e3e5c0c2932b9f2e290c898c2e11e9e291e0b080411ef202940c583ad1e2e0d548984a4393b604240c580e71e2d0f561ea89e1879e3eaa1eac3d526563ef21eace0b067204fc11683f700f61d0c3fc808f09d604d48078154811f15742b3845d086e3efa043c6e71f2e1a4c348868f0d0e197404780892656) (ReplayFast.packedGroup 6 0x2b5627a84eb026a3f242f682f901120552562cc1307863032426c3ef0c9a213423a49d787de13d4275813501b23e041f780f70f5a055419c89d723523e8a4ebc39f07de15945ed85ed05c20adc4eb4ac1875a2dca54ac0171e8e0b845bb4a838a0a113c2aa4a7d81ba3eba532c04d087629568fb807485bb3e1423042af8042021c34986e70d221a3c34382dd055e2a540c685630aca02840c58ecb14aa3a1c52380dd01b603447608ea31b5e38741f9802f032611048c2822d0466005c74a4a4787fe2a0a426c44908962134275435380a60fcc03a42af85ba1b9c1a9808700420b741cf8a650d0e1a3c34886e70d26021c01082dd148e0e7c3388a7d051a2b1456e82af05422f6c60b8c1316b62efc18d8ac0958b1a1c34786910dce1a4c043802105ba291c1cf8671158a29f2569c247002d2b161468b8f16f22e8c5cf82a905720c6c5b68b471583086c0f98ab7847241543594a7d94fa0e7c54b4a7d95ba29f2523ca47152b02740c683d71d71291e09f835302fa0e7c0eb90d70ff6291c52a80dd14c92a0e25e84ea94cb0eb4530c0a1171d291e52383ad181a304c1e184630c8a06347514a47948e0fdc0c680d91b5d29560c68ec6948f117421d80cf031a38721a9c18d1d5d0b7601080870d261b9c348868f14ca04fc29285050a1629848b68a8305ba3e4c77b8563032e2a5401f80ab15ba0d4c59781d5181a304c0d890d707864bcc3fd8a5501f90d4e52880d901ba37ac52380fc85bb1a4c348868f05ba2a4c1a9839f17b62b745bc43538cb219c41b1835d156e30346098bef07860d4c81e8c03165e306c2699345181d2ade56e926d17092a4e34986870cb22a4c55b8ac103922f82560cadd16f92ade1b1835d156e2b749368b86956f2fcc1a981bd16692a4e34986590e421c1c38e8a9306ba2adc1d6905f17ea0d4c0de8b38956f2adc560903d17e20adc5c04ac1984a0adc5cc4ab7948649b415f838517f92a4e54983ad14860afc1c28bec95272f946858391037a2c9a16ec6930d0e2a5416e8ad90e421c745668a9915ad0b76348868f0d0e0b741cf86870ce22a4c5768add15892a4e18e82e9207e2a4a16ecad305ba2b041f783c30e422adc6c14ad396161c8438e8ae916122a6615f83ac85bb0b7433881f315821c8455f84d315312afe5708add157d2b065628add073e2bb254cc7210e0e1c74359885920c22a6424a8ae3156f2b74560449588fe125254ccab715ca2c0482b8afe952b1a4c348868f0d0e19c45838b0315f62b4c18e83c315e6134c57e847f20c92a4e42c92aa95073e047d38f0117fe0e7c2b1819715ce2ab41c18a4294cb04842928a619d5e0e7c282850b1d963a1c2b18181032e2b9c5568729870606cc17e83aa8043021c34986e70d22157428f80210e52298406c81211d5e3a8c1cf80db019a3b1c56a8e1c94c303641d6859514c229461d18f588b2b4cec2ca810314a129860c2839f267529761708ab88e531a443498021010e1b9c34786870ce21ca252ac43708b9294e322846294a304045ec45958b2a2962394c51f0a2e1b648b9872893c30b8452a472982421ca44f0855d1506295452e8a6114ca0b2c5288f811bd60f0c2b6856701fa3e4c21b845d0ff21d0c03d81f32099294652a831d073e0b8452c83ad05520ae41468a5314a2086c955905504712a0e2ae81451bd637d41cf856d0ace380c703843715261fdc5418b5915ba4ce41b84a9388ba11841f786310c8a360c8718dde95071fdc3ff87690efa4a440e98dc1031e298e0558015203927862ae8eaf1d7236bc1cf856d0ace3b1c76583f7086e11743fb87ff16b21df40e9818f032e3a1c0bb833b06dd1ca6090855d010627847578daf0e52298c06e80cf1d8e2a0c70e4a6382423abc1cf83ad1d462a6454a83c3152611bc76386450c9e298a394c39f198a331c2ae8143037205242b685671d8e3b2c1fb843708ba1ff43fa87a7102a3f648b58e1d019e3a8c32287250e521bc414e8b7584621cf2541c3f7150527862ae81851bd605144f083ef08de03f45238595075a033c72c8a83809a10ec8fb9324948f0e8c0dd8f59019e3964026843b22d6427499249e1830a37ac0a28033148e16541d181bb1eb2037406780fd1cb22dd41fb843b045a46122caca83020e2a52041cf81030a3ae2010c51f010e1a4c37386910d1e1a1c338808300423e041cf84e5148e16540c28bff1d7116568318acd15da2ba417082df255627842ca4a47875a0ae45235063959a2bb4571831d2556418c24c4bff8302447c780402189ca0082561c56f041d0086343868f0dce1a4c043851f0ce21b643488021027e15742b68567099e2b0c1cf80fd1bd63e4c5ba83f7086e08b422e8e5500f52b0e09f8bff1f1e380c7dc802f21462b0c3b987771fb21d0c91480751ce20fcc7d78c0180ca3002561c1d503ae065c0c28ac2a147012c02680531ce230047d74bff827e2ffc6f58f9307ee10dc22e87f90e864c94025804d00a639647c48c0188a20f9a5ffc13f0ce2428c318934108c61ff43ff88150efa1c940ea81d7030a4d0c1d68c0117fe4d162a0812d24794d0e15f82b717154d061fb8e07086e11843fe881526631bb439250a38cb219c485183f71c0e17b437a86390dda3094997c2b90759428e85183ad21c70ae42f650a39b0630046038bd717fe061423f831d20cb))) (q (ReplayFast.packedGroup 6 0xaea421c0a31ec618c48938f808577077414c82a78f423fec12c40d383ba18ac5ff825881470aec05183ef0c9a3e8c15388431f3a0fd46fa80d3198d210e3268fa30776028c1f782bb00ca210c7d3843708a20fa42d88631213e3eac376846121cf1ff43a5c8450c510aee3268fa30c62398c15d8df5213e1d2a871c44f231d303e60780b2a14712f4541474b88761184026874b0fe9427e3268fc99f1e3e8a15dc2bb1cc521a602f80948577028c1f7864d1f460a9c31880d9006e025402f8f9d1f56159421d8461238a1fd2051c64d1f4610e4318845f1f560aec4348df5014619347d18fc90ffe1df47c08565073e075c0a2818d1d71028e7c08fc90c9a3e8c31880a3056a277c1cf8faaa0cb039c03e876916b20424831c163037e0daa434c41d10d1028e0518015005200dc01f8df51d7202a40678e630876013493891dd1e024a2439f4fc99f92020a82bc52909ae149a7e4c6310c9a05f47d1803f01460adc80740a39f92028a826d0c71e0121a63268fa30c6221a47e4c0cf1cc610ec22f82bb819e398c3fa87f91fb21d0c15d486990d219347d18a3b1f1f15947d54d8382a20262662c68d214131068bd807490d319347d182a70c62157423187f50ff23f643a18c411cc621a47318fa308720aee06c8df5009a45ac914923b031e064c15d8fa71d72431478048698aba118c3fa8fd9087233144348df4998b157423187f51fb210e4662804b22c9310615380cf188237d4663c05b198b00dc04a4c41819e3eac6208a2f073e3e02620c55d0c9a3e8c3188463019e1fd43ef87fd108a10e41558a0d24063e7402983e30c4e2904620838508a61bea620ca4126520324135862c8577013491d82ba973f111c0cd86ed173e48a2603c70f180d304e0099118981f1d4c422862c981b10fc5624bff8f3a211a201c4490806017c1f44ad588922b525fec0790eb604225f6c43b009a117c5eece5500ed0aee75c819317b90a9e3268fa30c6208b415e82a7056209446fa8bed1cc610ec15d82471f563ce42b2802d08c201343fa87f91fb21d0c8b58073032605140df81b91e023ae40c389de97db029c009803f234e031c0618eb91f3a114c0c7814507ea02a47d3807b02fa15849404bdd830e3c025ecc05b1fa12e8e01b80a6973f1d4c3a888451032152425886290b620f925c8c76f08431ccc12e40af8326074c3ba87730ed23f6405a80af0842001c0b24b8d865a0bb25c3c45301892e1621b846096fb09ec84f4b79859a0df43de4b77843a2d6e2b785b6968f10e431a846095cb11045724b278c8e11e2585c43908bd21be43786f296130d0421187b90eda1ccc8904b0787360a72581c0dd02c12c062b5932a94fb106401b80db089243d453e4413806e104a57fc64308c22bf641a85fa95f700bc1fb83c495e7016c0668ae9a20a43b41114ae58fbe3f6402c92eb016212c497d4ae3885e180c2944ad9889215b456ac3ff08ed2b1602983e295831b648734aa38b461872549c3f907a129f620180db08ed29461dd83fb1085275e03286518776210a24cc3fd2279124e24c8651092501a60338068939f062c92740218dce021c09a82af00411dde044833902a90abe157839d14a10abe1cf8f5880430fbc01086910d0e13d4347813522e60abc1d68777139e02846c149cf971a0f0c5c847778d1e1a443738087004204d48b982af02fa1494282850b0d221a3c1d68ac51526158c7c9441f8dda18a2157c135055e008404386930dce1a447b18f81073a3e0436c841f0eee3ce402089cf01560eb40c58f0115120d045c049cf8142149427b850b1e02039c1a0836f222a05a23bbc41f1f020b8456080a10cbb0eb4566441f81ee020a09ac2af010e1b9c348868f0cba04d43bb89cf22e600ac07b8f81019e020c73181450aca0e7c02681d7083e47724e7d17301ba3e8a3bbc0d922e637d209ac65d055e008404386e70d221a1c09a8777139e036421c80cf1b3615941cf818508ba1fd43ff87df0efa075c0e9813f033613bc70384b1097a4bac6fe49cf81b237aa3bbc0dd01b2380a259c343041d04d625989d70cba0abc01080870dce0e7c0c281450eee075c0e68563031e04d42198a7d088203747dc8aa30a0a155a09ac6870d221b9c01082af0cba275c2598185028a021c1cf877703ae01b407b86930d1e196409a84ef0f5a273a3bbc7770e8648ec0268a7c939f13ac0c2839f139e1c745f08ad515d9273e27589cf030a2f7c5758ad585c2105c7a382472261273e23882b7057a005c7a382e116e504d61cf806d01ee273c27a87ad026a300c60381550e0e0be437b8c0a939f273c53e4aa39f7212f47d74a7d81ba033c73849cf896200cc02691dd0e7e3f643ef922907c229f41ff84bd1f7112ce4eb82af0cba0a3401080870d0e1b64019839f030a05142b281d721ae1dd43fd87d90e8a01f45ac845d078e0f1491d807b086e1234003804f00a2273c08482df04721e2c3c8902310c212cc9558c411862134c5514a9590c21aca4ebc65d055e021c37380dd1f1e00cc0a2856514ca21360678e588cbb0abc07b8021010e1a4c37386910d1e1a1c32f83ef079e275c32e80d91bd60fdc07e864d15a91976043839f0cba1a1c3488021109a1a1c34786910dce1a4c0438021055e0fbc1e789d70cbe0fbc07b8ad5056e0af415f8017158a159454a8bdd1e8d) (q (ReplayFast.packedGroup 6 0x475c13446bd87f64034021857f07f203f48eb8f9720123cc40ee86350bf620cc802825922ea4d5a1fdc3fb07de402c8eb8f9707f203f41e0806d1f16014c21a93531eb6400c3fb87f521221f7c56283e101fa3e5c55e8f8b086a0edc6a18d4704d207ac3db85fb0bfa1af4241867b0ade1fac9b2c8270b254d4e14680ea87f310349b28f5b01ba4d4c7c5864d07f14d4e9b28f5b01ba010c8048f3100a6193423c844d26a6481c72d43f988920fe423c5369881640329b3c0531f154d969b2840d26b64034798857f005a08cc1378de705321e0c3d15365a3ae18dc7cb5363889240ca528c06514a14d8621c935f8c6a117a9aec1451d614d6e20690c8a58309ac960535784d6480c72d5353889a112c72d92291f294ac620583d0a2330ff407543d3808610342d083d2879f16841e747c7828a1f1c72d80d1019e03f47ad83f7223245da8eec57f02fa02740c58ef901ce1cac08481d905b607c410a8f30a2330fdc01787f70ff201f43ea8743078e01ec992857f045a08cc0038f310082005c05582db02fa04223e3c145005e01343e38f9524521d3c3a18073264a47741168f9107de0fcc06e8f8b1eb611249a99357256212c47988c1307cd1f1e02681450f8e1f4c3ee8fd90e924c947c880dd23823d6a3e3c145005e1f1c7ad80dd01fa0fdc57d8a6524e2122c2ae89cf1df11f1e02680ad028a00bc036828d26ae0384798844b008202ac3e3807323ba105c11683f31f16463c88c91ce8f8f05f402687410e7e1da47ec87c726b3062c77c5357809a00bc8f3c23323cd3ffe7ff83c6869708cc026802d06954d4e026844524523f643fa935301fa0fdc9aac56108b94d4e026935108920ffc7ad864d20654d462b692290e9e1f8c3a98845088a105c90d8f8325d63e2c22490330c6211241da844504e218ac52485b11df2483c1f452eb87e64baa90dc04324354ac69a883e90026019472d84450ada49ac9078f8325623be29a8c5bf2065463e2b5918f0b7e11d29a7c40b21514d3622280b094c7062c5315233846601341a5c0770e823fec1a549e7833648ca421c0db006e106c4f380991086024a4f3c0db083635146a480370146396c22389e704a22c0c32680951e6211e402581dd04f6112c8d0819b1f29279e4f393491f2a35146a4803701b64b8c20d80a31cb605f402592290e9a05443b4818b1d624a4477c49e79eb6106c06d803713cd4d2606d8bd988362c024f3c095045a279a421c04b1a8a352401b80db0836028c72d822d04a209347ad8f3104e24d2494f8f950ea6112c3d3884308f1279e01b8d491a8a279c72d80a380b644340518bd893cf279c1268f3116024d247ca534b81ce35829a4c271198f066c60749e7806e35246a28099198e025472d805d02a62c047ca819b04e2279c1c689f0a6574cac82592a0a42b0d0490a53478d7e1b8a9a2c68305cd046634c811924c14d0e33a9341864e1ac299dc4a505e11efe270811c8f571efc3d5533980e208f2999c6730d614cae33c82e4a63f0cac97dc69320554a2612282108d771aec37952819cb606847ca5237a00a096a607c447246e45d23abc447181d015602a80570ead49b61c183aaa4470cc417851af906a17f26adc27b235d11b61c383b08447223401340a3871a088a047cd5b011e37d40518e6301aa113423640a381463d8c7d583a31ab6023c6fa80ad04da036c1d6828514152e8e06d8ba2a3ef1294276507f807241fa6b0c1a121123f5405b446d9aba358401b91f708da2bca8fbcd5b011e37d420c92f0a35300e412b9222a34f02d409b829aa30b0e8c23090bf053545ee2ae8558a2cb0a6418f829aa2a707747f751318a0a112c898513d80ca009a060c0c1004d44c62b48558a23f3f647fc5115830e405a421c6310531023e0478e6301463d8c8e082710ea61e9c42150f5831602aa876c2330ff7470413887faa09b3fe47ec931e9f9311149994f8f84da21467fc87fb826e0a621b6c145220107de0d280ed24a1023e04781f70ada3e8a0fbc0a308ae193a047cfc903ee063c0688fa301463d8c0478f810ff60db40c08f010a160694076885102f10db60518f631f020e6c1b647fb81463d8c7c0839b01060db67d583ad0aca2b9a047c17d031a062c7c08eb91e020e6c0a280e7039a1dd43b4808e83ef3f240688fa303ee01040518f630c623e3c055817d031a062c7c08eb91e020e6c0a2836d03ae1dd486b87690ff64a442318fa707ea4a4c7ce436d9f46028c7b186310ac23e9c9498d351f3a0db4258805307ea0f848dd923a9f1f03447d180a1209a3e3c876504d9f0206048268082a1db028c7b18f8107362b745734fc9a1da105c7e450eda5e23f267d180a31ec607dc0208f81014a05f4807818b1d723c040a2839b00560d046af87751f1e075a6afc0e700fa1da45ac810b02d20dbc245915283ef028c0fb8d5f25e2193a6afc0d11ab7028c3274bdd9caa118a1d0c05307ea0e824fbc4b10a891cde186825483ef07dc20b8fc887432f7441d41f78bbe07dc79c4399865e0bb20fbc3ef01463d8c3188d5f1ab60e6423881f71f450e661f7802d01463d8c119863113ee11b47d184630ff21d0c03b804d00a6398c7ce920304d6427a0fbc02d0466118c3fb87fd0ff21e043d38743053a2c1c03b807b07420e64004804f00a205140fa81f70e621a0c39b509f8466) (ReplayFast.packedGroup 6 0xa6a940c6370c55476636985f2a35300e496240df81be3fb28b4c03b25111cd621d83b505a20b3c02683f7005e117c39a87fe80231d7c00850c7808602aa85bc145021142ce0c490c6a0d3103c8b44f95859e0b2c8594f9180a64c927c5c43507ea2b127c1c56d25e13cc628282529df3192c23c4eb1889640ca72dc41b01be19346f6c56d08f935262de85e69a8b066c579c43b2459210e0a9809687f705448d440a3814607c420e8dec8147210c85b8ef903e237b401b8d491a8a0fec5798f911602028c94081b113dd2bce85b8ef915e6396c0c98f3095e70fec42190b71df207c46f680371a92351402d809302a23ac457984531f2a3d6e810931b15093cc60f88ded07f6210c4f790b7015a10ec7c18f8b00b23cc40588f5b1fb24a143fa935f1f2d3e0e95781b09e630a3421d80ad108627bc0f88ded00b202c43a6874f1fb21f543f187f507c6117c2d88631157a3e5c80991d91e623e0c01a83c704da15fc50690690bcd0fee42190b71df207c46f680d901b603347ad80fd1cb6064c21d83fb25223e2c02c80b123333f643fa917687f707c46f680db01fa033472d843b216e3be40c980d91eb6210c1fd90f1a1e21fd2421d0b71df207c46f6884301fa466406c80cd1eb6396c945921b1f054a2e21d81f11bda0fc47c592af25223e54138863d05ba47fa8ccc84301fa42dc77c81f11bda00dc6a2921b1f060fc47c5805f255e213c04a92c51f2a396c1288eb11eb605fc0738271260942de0c590b6908707c44218deca16f42dc72d850b251607c46f68037014a03647ad90e901fa10ec31e8271254a3e2c7ef874d21223fec9568f97168e17f42ae9198a55b48148ba8f30a54b1184948c1f11bda15849578f94a51707c46f68037014a03647ad90b71cb6494e3fb87f51ff64ab2908c0091fdd47762278430a1d70fc43cd48658fea3f643fb8ffb10c942de0f88ded214b033494e506f8f061e5a810c43726a9402602692289a87105c81948678ada11ea3e3c4f90dc7212c43386e289d710c411bc3bd21d507c60f88f91046e3ac43e3900f031a48fc06e80d11eb6396c0269081094a105c7ca85250a56457c81993510a12184425886e90d0e13aa3e3c1f10ada3e4211bc1f11f2215b40f88f91046e3e0c80483f31f1611241f78d43076a11d423b8c650c6203443e38f971cb60284223878ca01307c47c8856d03e23e446a19009204241bc72d927126b140860f88f911a8640248108e5b20df105c9785021a4e2493c77c5009846e3e0c06887c71cb602849388ef90a16410a6a1c14503e23e4411b8f83005e122c6a18ef901ce49cc0bf8e5b021603443ac875f1fae1d145428f9516020fbc1ff93672475350e0f88f91046e3e0c6a186c71cb60134804844908963e2c7ca83f32452427491d50098316142c24582371f0600bc2b684a30a4e0f1411b8f8307de0fcc8198f8b0c8e0eec7f1c6c90dd1350e3ee87490fa63f640f88f91046e3e0c3638e5b009a48ec91483f31f2a3e2c2b58a51a41e473a363c18b0a16113497983f9802a006492941f1846e3e0c1fb83f90aba15847ca850521023ac40f88ef9031614942458afb0fba1d2491d804d00a6396c7c58453034e41ba0f8c3f90ac23e548408eb1028a08dc7c1802f01ce05fc0f8848b20422bea0f8c2371f060fdc1fc85611f2a420475892711cb605fc07381450a0a157401783b50a46149436c86c724761cfc3a281330e561d043af8a51021247740f880a700823cc2528c2371f060fdc01783b5212201f43ea8109078e1cb40f88f3104ce09847cb8abd0bf91b1e0298a511f150fe611b8f8307f227943fb87d515f6122c3638eb11a8e3be46a190811f29351e0c680ed0a1648449094d43846e3e0c1fc89e5254a1fda363c2371f060fe44f287f70faa2bec24587f90e861da41fb802f028a48ec532804b00a6396c7c5845114a23e54363850b1df22a160bf92908d8f0eec11b8f8309160ed46a48d4508621eec27e8ef9031614a429286c7080a0f9c1f484bb099e15dc3378a5b0d26041c5424a51877611442828567097a10c485285552516148a35ec2670c350fee22e83f9887610dc21a8e5b1f2a4a4c7c5423780860fe407e823707ea49ac7c542378d7a08dc77c83fb07f203f46a18f5b019e396c0268a510e7e1d0c7ec87f9245211747ca855d0316144486c4a5187f6350c7ad80cf1cb6013435e82371df229440218075247600b47588f31030e1fa26a1c6bd046e3be452891d71f2e0fe407e864308be1fe43a1807b0466467c7984a51827e05147588187216d1af61fc80fd087610dc21a8e5b1f2a29447c542378d7a1ffc3be87f90e861fd47ec87f707f6475c7cb83f901fa40249378e5b019e3d6c55e82371a862bfc9ab857f09ee45b43dd8eb1001648ea6a1c17d031a4d740e7423787f203f48eb8f9707f6033c55e8f5b0ff21d0c3fb807d1a86351c0cb819503223e54282935702fa0634758802b028a48ec073807b15920144084823704661a147f1535780fa42448eb8f970bfa17ec36c857f0a5245b42458eb100564d4e0a2922b82fe48aa804c3f901fa010c2b08f9524d642047c58eb100a648ea35ec3fb23ae3e5c1fc80fd08be117455e80cf1cb615849388f9521023ac21fdd1d71f2e0fe407e83fb201a15fc35e8f8b0c6a2bf441d46bd87f640342d386bd2016))))) (q (q (q (ReplayFast.packedGroup 6 0x440a8a4c037019a016c8a4540386ca4caa8a3d14702c550060ec8258a7ff0e8c2b281d4a7fb0b4c16b8212a7f73c84768939d1ac94fe627e93b4a7e303349f853f788a64fca9fac41d22054fce20e8ae8a7e300dc9e550bfa17e0a62944c64525114fbe8bb93ed8fee4fae7fd91528493092411f8312a04f107481353e187362a829e8c64f0bcd210e20e88428caf065c32b53c9830a43f29ddc0352723162c8a74d65886e158422d4c73870e0a0a32bc18121f902f605e86570cc231cc63b83f31ac931ce1fb83f118e5198622893908caf02f435286610cae1aa41f783c1220609342d7864f0bc53aae75585faa77300d42c58a71a14e29c42fd511388a6069c889817aa743381407e864122f71b7c2fe4a718e661e1c6f3829123351e962b28dfe817b0f0405e830505ee0c0c32f866b0f4a35cc68b917b18ea0fcc6b183bb00ca42d4020803f19f216bc12a8cbf02aa08cc2c5814514e145ee6b9866b0cbe0b4c1f783c100b6033401b9103012642d40a8824d197e33e42d7858b279224fa3d2c3ef07ee0fc43d28c7f18c231c432183bb00ca473c85a8c7b00822e1462e93a10fed1e96335865f0782016c3d28d69019a00dc88190b5049a33d42d7858b111d1e9602d83bb006e42d205ec0bd22f64ee49dd93d10f4a4f841f993e88f131e242ff53e9a7b24f9e8408ebd1e0a05fc07e839b06824f6c7d853e584de18b29f0d3bb0f4a4f849e853e38916159c4e753e1a7764f649ee53df8c6e0d229eecdbd210236ac07e817f07360d0470293db8c821b7c87085fca7b3114c7e6c1a71f994f5e1b885fd0f971f2c41e4fcd8a22159c7e693a8a7773ebc1f98e028f4b4f441da93d70f4a0fcc9dd93cf1b554eee019863701fa0e6c0c2826f05361e84848807d1ff63f942fe8a871fde0f0c1af800d02211e964018df91f5a18dc3d293cf1d791e961da814501fa0e6c0c2826f05361e843cf87a527761eea9ebd3d707e638049ead3d51b794f5e1da8fad1e0a4f5627e80fd22824ed29e9c01b0316407405c80a4a7a3376c1f98f66a79f12946a353cd826203c480e53cb84d2029a9e4c2e101f94f0e1d1856303a54eee3f890d70c5a14fc0e6517b817a0fdc1f893bb278637f46ec864322f636ec9e3c26f276637928bdc453034e10e4288864304de45ec7fd8a8706764ea28bdc7f710822d1c8bd862ca78b062c0ba53c387de4eec9e0c45315d145ee375917aa77f1bac31653bb87e20fdc05e93b91bfa37646fd8643170a4eec3fb53bd8316142c29453bba122190c2fe8de50dbe37fa9dcc0cd006e0fbc0539103049a09a29dbcb85273b4e143fa5171830a075a05ec065273a473c05e508584de421205ec45107de01941f485b90b620eec05e91708ecf0514542817f01ce1d9a9d7c18106822a1c8a28166a2e33ee41da8f7122e218ec7de51719ee209bc221917109ee10c47de864f075a03f42f986cd275d4eae0cb84fd0a8916ee27e91bf150902f622883ef00ca0fa42dd80bd275618cc7b953ab876a3dbc22193ab1dce13f407e93b583022c229d5d3ab1ede069407e83ad1ee6193c37d93af873e4eba05ec63707de114403283e90b764bd49d6826f017a3c3407e93b387360d0414d92370f3d4ec61cd8341176d02f69d5826f0c6e02f43278fbb075a0e8c5e253ad8b62110c9d653af8dda30929d6c63704de18ac42387a905360e6c07e53ab81960a0c1c393a983164e962858176a10b466c8429262a73b4e949ce539f8b1617ea9cec3f708a20fbc03283e90b624e746ef86350872473c6ee8b8521ce1bb46f0539d87ee11441f7806507d216c49cf91cf0c7a4e74703539f80ca473c228806507d216c49cf84390c86114403283e90b6209bc31588470f520a6c1cd8de8a74f4a6c21852f590d64bd490153a587de114457453a38ffa2e129d0d09124c54e7e321939d886e2e143fe8845273709bc3154ae980b6033401b8ae8a73308b41d1829c95fb2bf45c253978c561fc43cf41f78a1607da9cac50b21e5455e1cf81d2841709fc0648383058907fe10581fe835700548ab406180c206aa9c9c06322b94e4635486ab00ca0fb29c7c61d15c6186a9c6c6a907d94e2e30a842f0a454e2621f92e6a58b4b148105387886e4e1627e87b6a707051491d800702114e063248aa282cf13f40cb8166a6ff0b6416a8178a6fb0fc422f530f87e24c3a9bdc56501454de62b68526a6cf03549b34b858ac22e1284dc3c52136118a9bbc42f0c3507de859818903ed4dd63ce87fea6e70064012820ca6e310a430d536f8d5604f4189536d8ffa116a9b5c7f10fe945662219158a6cf1134593c41b164d3ffe01a8ffea31f0ffc8c74a49888a2922795c4411e551276208849ca34b11048d24c0f84f6303a20fc443083d04ce1fb81328ae715cc8b941e980b207a243ac63710e9037e20d80de9f2b00b47ca52eb88824baa995c31d26554cce3889332a6bb19d43594a478ad6291a939c02b24e54d6619583aaa3b315ec8ec52f788824bda955c0cd25c5487618e92aa8a1b143490e514fa29e0f1a9abc453035a0e3c06543d180860f429aac69321414d462148618a5e34b1422f52df87de45da2d4c5a9002d4b1684d83c6a51710049454cc784f6331a956c5e70bda4b7c2de52a5859a0b3c12e52278312489a948c6d90a51487e2bf921ea517112459352898746) (q (ReplayFast.packedGroup 6 0x14a436c8ec90c82419c41988390fbe1edc409853da5ce14ec392452f81fa0e6c1da8abf0fa61f643ef87b721ae4b9c29e852f03a52afe0c58cc1197a03f401783c5078e122c2c389cf1d920eb455f93db09c60cf45ba8aeca6bf4ebc07e5297832e01d40e680070eea1da49244ac9808203f41cd802f028a061491d8cdb0096014c8f8818b14ce35944e7848b078a407c56451f197363c12869c39b005e3b140a2818521a61d043a287d521ae0f140eb848b0aba273ca0e8f0ca1a70e6c91d80090c6e3f367f790d30f89049e7dc8fcd024e3d1a3cac1cd01c61e52093c1dd024e15f43a04127a3e23b1c0ee84a5046600bc03d813f024e1dfc8028feea3e308cc0a2807b27d61d02884c00d02113f367e691091d8d471e32b87750ed250aa884c4a5031a4f3c07e8f0f0736065c0c0834128561dbc7eb87c90ee60dac0e682db027e04827e6c041005e051407e839b030a336c7878a67031635944e7848b1f9a1d043a2807d21ae2a740e680e323e13f360a2923b159200248e387609acb0eb455f84e514b1336e0cb910915092a760c2810a8d8706040e645039aca2a743f690810a061f743a493d91f9a3a0a281c0fd073642042b385050a5a00bc1da83c5078e122c2c385810a4a273c291817d1d06337c66d86d9252612349f3914100a648ec3a08b590f760dbc36185029acb1fb46b28a9ca52310fc3db4d65a10235927ffc02f0f36162c11987dd1ffe1d2494b4d6581fa06046b2834127b63b226b2c1571aca1f743a48fcda476014c94993e69acb051407e81810736159c282802f076a0f1424585230db24a4c9f4914100a648ec3a087451abe435c0e6815f27bd2a763f684531f9a420476380fd1e1e09bc1a092370e7e48ec94980531f5d1fb63f687db214e380c9d08dda8fdb376c3f68443087e38049498df88fdb1fb454e8e01006636ac1da84a51a8e03f49fc8dbc953b00cc8408daa8fdb380c1da83c509161fb47008a9d00ca2e6e2288405275a0fa254ece011c0603f41cd93d50c6e419c41e87a90f891fb670193e327b91afea0580bd08721afc54e8d650fda2e6c94853198c6a4e42948c3b526be1fdc84887d50f3618d49fd8635147e2bea5cdd35f0a0a35943fb87f921221f543a1879b15f6122c31a90af1d1605147c892931e3928fe24590668fdb2a749af8a9d0d7e359401787ed076a1fdc3fa87f90ffe424403e87d50e861df457d83c7091615fc31a9067147e2e6a833c18b0a164a425cdc63521222e6ca1390ae97373a849c28e7c947f18d40a294250bfa4c0436c84f70a4614a42ae817d0142193c9c181d7147e0d945cd80ea8fdb359431a93190ace141484887d515f6122c83345038a061fb26b2c3b50c6a10e4a188ddd1aca1fd49c28db51aca1fdc3ea90910a164f3c0c58da32622122c948d2910bf950c621c8635263218d43ea90912102368c95ed3110916484294ac4b90cdd4a3e3698354953b1afc6ef928f1ed6019495e845100ca10e43fb87f50faa1fbc57d848b239e10147ba83e70ac212c49d58eeb1a8e273c75184cf1ef2193c0a2863915394a3e35f928f1e46377c94a883b0c723de294ac053087200bc3fb87f50ff21f543ef87ef0e862bec1e392e71f2248ec245858d02563a8c94a8f750ac2351c7bc8eeb0dda50be0cb84fd0a8d4a56296923ca51f377c9478f6b00ca4a5495ed021239e3dd294acddf251e3dac01787f70ff21ffc03e87691ff61f543a1877d15f6122c6ef8f5925263dd42b092951d46351ca168eeaa52b051491d818500124e0c0eb835704b94a3e0f5843900a64a5481089e51eea15748408f591d4606140a2923b251e1d0439f848b0ed21f7c4e792bd1dd6070c99f529580a610e401787f70fea1fe43ea87df0e862bec1e38ac51f2201dc34085b5252950b60c0942b8682059a5cdc64f080a2e6c0508a3ea853063429250afa15e5062a13c4f72601049e0c68126a82b09a491f4a9b8c862c1a35fd17715361afca0a5425828a01ec11680410156005c0be82db27051afe3fb802f0faa0f1c2c08afb0d021fe43a187fd108a1e9c21c86bea51f00bc9478afaa82f42442fe87bb0db213dca0c52118a0a159c833d0af0a4530462288405273616c41f44a9ba2ee18f4a0a802f0fee1f541e38afb0d02122c3fc87430ffa1e9c7fd87f5076a4844a0b83a30aca193c1d68c15180a138c26584e51842304454d832920cd505e7679413282d4846908923aa84709bc9d95421845a084aa0fc34103022b6aa0ec3411abd4af69738f9109621d1469a90d72579505e6a38ef7270e42047c953db873a4f6a998c3a32661490623f924109295056a0a91770872505a129c5050db2094aa0bc7f70faa3feca0b848b078a506e0028feea82f190c3fb90910bfa1b641da87bb09ee5064a0d86430fee42442fe86d90ffa1e9c3b49413282d506e6d286df1b6150660c68528a82f14a4291818b0ace36dc5428de8a82b45dc3fe87a70c7a37aca09c39b0f8903ee07d872aa823420470353bb8c864eea439c45110e51afe3ea8afb1ff6424432183b504de4a9412c825b27361eec2fe916505364b1c00486bf06ea1a842409325107e050c398540f819a016c8d44a7194e21f6a3c9c79323354ee63cd93b90fb5401e01d841d200d026e04d87daa81b401412c540ba80e4fc2a04c4fd2429501e20e9405849a) (ReplayFast.packedGroup 6 0x9e613c8867181a120a2dac00d04bd120ea2e8dcd1d2203f424186331e910fe6533850b03160fe2241c02f07e606140a2805319ee33ec21f83b7051a453c2c385811e920e7c8c88833106e20e43ef92910e86437c5629389090601e49af86dd0b6a0b7c9704c0da8ba35546d583f31819355621f8d5507e61e6c3e987df158a1e6c3ed90a70b1648643c94d55a8ba07742c5803501fa061417081f90f0a437c9d04d51a2ce48ea13cc86704f11f2e20b85898c9a11e2259d35f0f96180213cc3b728ba3cd475a8df100a651746f88145006235546a880fd030a0b84117946b072e044c0718efd0916142c0c58529248a4072117c2e103ba00c43b087590f0e1ccc39581f903ea466c12e80e901ca160c2c4822f046a09e42595475864e08e229ec79b0fb21d7c2c5853c981b51747488dab0b161e6c3ed87d30f26429c3ef9219181951ce34982f2a7574eac542403d877200f485a54718a3e4d429d5d3ab103f1dc440f546f8aca1182a36c91103e6247aa35c031030a0b84084546989fa060ca33c34103ba2e4488b546585c207e2a31c3b70b75518641a906ca28b45140b1545f84a24092030c45300c1517612893f4a63300d498c545b80764faa2a3c769102e151aa2cc4430b754ade12892b6a59f00d496751f5826247d27c1c4191f05515e37286e70c1613aa277c6ab09dd51562aa84310be21bdaa29c6e90cb617caa28c04d2475513e1cf836ea89b126c244544b888e3102a24c50522c1511e2859043894a410aa22c3c7078a15fc245938ea5ab10d496a544383960422160c2e116f501be0fa800700de0422145c2c105f60a2aa20c5651cf14f5622493d4a87f0d945675109889615a4884543d85820a2e17c828aa877105c225856b18c91de62b28778a873065c71554378682448a652cca1194a19baa1ac42f0a5145562bf9154a8673f643ef92f6a8630dfc1634a5b89ce296aa15c445188140ce20b84a50ada457c81951398ad244e2683d25b1a0d509e0de81c71881509632491c8961718e458552ef888e13f40d092ee8dbb1b741a1836ea83b10742f34d83883a360aa0bcfd304b550561c481b6a817017c8134ac985b22b229fdc41908f14fe635486a50bd54fae16982d704194fa620c8d82a5ef3f7c31092f6a7cf13dc29353e3882e15ac23e53df882e3e0a9eec64d1a8548f6095923ca6c7105c9b148678c9a035c2268866a7ab100423a52e1a5c208e29d6d16b03824cda9d0d35f1c094e461a0938384ba00340b1536b866e0eaa995c6fd26554d7e36f839f06e14c4e0988154a5f34be47d883f31c094be61f883f71bfd2ade1938ab68bf30f1c80885f8a5cb162c1715297a6d64562926c7d90ebe044a924c2e113f947c602f83ea8bf318cc2fc4c41809a31028e3c18f02c5464636f90d2a28310ec9898f85016944262828ae4a1fb18fc22d50d38c6617f2860c58b0c66453a85dc6350bf941b631a85fa8c5f1bac317501fa5ca117a434c40910d118be2d8862e9fff039ca044fdd894641b26b2c06507cd357e34f86a10c511b0e02d80d50d8534662b4924c821f00340ec810e9a2b0d0491b4cc182a2401a65ec37f0fa103ee07d8074905315bc3408591208e20a25cdc3bf03ce009a0eac563074607525bac3290d652b261698122957f10f49c2487189f61eda409c73322a51fb634785ae8f9310e4315479582a2129427a46c380763f7235fc48b2571140e1a08a868243080409041698f762102093cf7d08bd02f605e940b0d7e1fb409381691ee23c7c3cd87d90ebe162c07e85030a7b00bc0a282e1030a4424800453788864e12281d4151d3d0e5e0c0814505c243020b4c1270fda05a47b780fd008200bc29b8ee70a16299c9e7818b1d3e05140c285030a4a122c1e283970fba001c3a4923a8a0703f42818d648a6f03f41da844327f1140e1cf8f7282d303f409387ed27b205a47734397878a407c54e42e3878e40442ff420f83b242ea0b4c34121023a7c0738185028a159c68a8d19005e0ed4281923b0e8201f43b4872d20ca357c54e816302d2078c0f082df05c60e5c24681910a02083a281c05325263d9a0a4c1970d85050e0c091c6824f050c3f68503024e14dc3a0874521ae0522297c6370f89052601787d5078a122c3b480fd073600fc1da818d279e14bc29e879507b205223cad1410c6e505a29ec19703021e5492445378fda140c093814301fa0e6c01f802f076a12940c693cf0a5e14dc3e48075027e047c00d91f1087a3c4432085630dbe17f4a0b88330fc221c429e87b68f93012c02991f08a6f0e6c0cb84fd03024a5c09f8121023e0b6c07181650ede3f5c3e4877306e243f436c92f88a5f03f4786818106824f6c7dd41438fda140c0938fff005e03f41cd81431e8a3a440a2818519b63b640c5852f0e821d143ea90d7078a075c245855d139d14be74881452476012c0298f3d08a210141f38ae114b6130419a8154828703f4093802f21a6050c3a0873f0e8a42443b487d50fbe435c1e2848b0a5e4d7c741850b031614a436c91911d9114be1cd8145030a2a140eb81cd0aba14dc29a89cf25ce3c140a4c06523e1050e09380fd21a601041cd802f076a2b249af8e8314ce4f4c5cd8ebd2282014c03a80770292050c29781c71026122c1e287db0fa620543ef87b725ce14ec76486410dbe1c92409c18b0a16))) (q (ReplayFast.packedGroup 6 0x192430e85651512147c5fc408780661f541e3857f2622122c06783d928ba18c431c8d711ba6094c6e180a30586099430e80a70c2e50940438015003217bc6408e0919060c52161c2e105a109e60d680c125c201e421f937d07b2517431886391ae2374c051945d031609e413fc2e1019e5174161827f05a3220c70384530a0a0d04218928f14350b0e6e0827f84ca27f213cc6391b8609d621f946284a71da45428dc2835b030406792e100f251740d6825322f2378c9b087f7212246446fb425380f24b8406081ad0c6a0f64a2e828d02fa062c9b087f7212201f47fd820b0062094c07382750bf615fc806917301d6122c5154275a86e378a129d2691b7109069348df2841749a46e441ad876e51740d693610fee42443ea92bf21764c4427b8ac0835b10fc1db818b26c21fdc84887d526221e6c2458db30b7642ec1298dce81834b8403c80cf018206b41058a670a16062c3e68015015205e4132833b1d2a3b2c89193752041082e03c92e1018206b413a820b0fee3fec13c91db0481082e41d8b0b204218c493480cf1d723a9c73f82d104ca0d0410583b113fd09d603c92e1018206b402980cf005e09d43fb87f91ff61d0c13c807704ca192411682c30592459c13f936a84eb01e401792e1018206b402980cf087e20ec22e8b0b204218c42ae83d10e821f8403b9389045a12c47678265014e0b0c00c827f076209d4244850528a9122675690ad1d090f462ae802f019e3fec3ea8afb078e122c2bf827504f209949c580a70c2e021c00a80190bde33246658ecd062b14348f642799d5e3a1ca1b8e9484eb114c76641ad819e4d843fb9091035a45e413a93191d4e464475d42759d1a464474b41ada6c21fd43ef8f8b0b6610fc31a87fd108a357c3fb8ffb2122062c0d68d5504833a3c73f94371d4d06b63ea83b7005e1e6c57d83c71cf632c42c392430f75030603c8053019e4b8421f814524761d0439f87450e8601f43ea87df21ae1fe49c49361107611745859021096218c42ae8279077245e402191db02fa062c13a84530a0a018485e8d350aaa4b4c0c781ad0d9a17cc0e686690cd615ec1ca80f504820304163427980a6033c1e880a904ca09e41688315202a3e9a13ccafb04f2120e24589ce87a3051401580cf02fa062c13c82d1062a09940538013018a063c0e683950592093c1e8850500c242f48ae8cef19aa0e5c69643d180563cdc7bf83971dfd0c560158f391f020e5c78042d188a63ea213cc145019e04cc57d857f091609e4168827504ca4e2c37380a71b0235fc00a8d0685a31414946427988a609d4132942484eb00ac7a58f13072e3e4a11ac1dd04e903961f7921a80f3033c03c8cc325c23a4418a900b01fa0994763917902fa062c741834122461e6486f84831d9101e69708079019e517413c8dcd01ca08d48bc427987de0fcc90d8278845f122c1e84079a5c2033ca2e807904f245e48ed822f046a3732117c18b01fa0edc029802b028a08bc7a38f0f03ba039c008422f85a208bc07e42d181fa061476c83411e9246441cf86df21c108be17081450056014c0c283b703ba004416880e719be08bc089848b08220f4213ccac51e6901e697083c100f20396a2e8dcd18ee0c5203cc0cf25c209e407282650152033c97080fd04f2039413280a7002605140c2818b00f2114c063826b091233f46708a6f259d122697080cf01fa09e407282650c9206140a2807908a6082c05380190a0a10c42f883c10dee062c1d8806128ba0c5467c8ed91e9209041a082c90f5a159c5488a8f0e162a3203cc18b019e09940538013002a192401983c101fa10fc1db8d770c92014c213942526a215fc2cb859f0dca14841e387d30fba1f7c3a4938900f212c4116848905860b2413f83ab05fe0bdc3374d77841603140d98311062a3b647ff8f4481cb4b847a38d7701c909e61e08278a5c3033c0b0524da49a0f12960c0f328994a460d380ca897310a42b384b9259949161f79219848e098c2d1864923734e0400b85ed0dce488a8b3c05307e21fdc3fa87f90faa1f7c3a183c71f1601dc2bf85b1045a1792831d1b9079d151e0cb8a8509fa151a259c18505c21b7c2594d7185e61a5c6b84d75802a14326b8c6b705e60bb419685e50cb60bec2de4d55a0da15fc8ce43cf88220f3a67dc5650c72118218ac27901ca2b1213ac0e706821cbc3cb912281cb033c07e900f04ea014c1f98035076e039413280a9014e062c00a831514de0f1c3ed8cf78e6650da537c0fd0afe0d04324861d151227fa3f2c14505c2039c5fe81ef00210c561f980351d063374170864903ba4004606857f0fca18749c486e70a4212c468340e5819e03f480780351ae235cc6ba8ec7028a061417081dd0022400407180e70b1a1614787850b03164074072817907121e5c3e8875d0a52122c0894275819e517470182650152029c01f8dab046b05f40c580fd1b7a0b840d1c0e70682448c074c7970f321d743b690df20c651aa072c2e12246466c19d833d068609d40724011802251aa072d45d01c603a4072817b107e068c0d2873104820c5411a82ed02aa29ba562c279076e51747d18df100a6033c13280a9014e077401f8ac51d6930360ee87870e6607d4960919a958b00b40c580fd1dfa0e5c0738010938f0d0477e46dd93b60e644e34279a59609e2241c6df289d) (q (ReplayFast.packedGroup 6 0xee40218027009601ac91d83fd2152321a4e5c261139522de0ee877f80625192310c8b706020c145308a8f035e339465786210e7e1dfc5468c5b01b205846698ccd03ba00c417081f90afe162c87c8cd4951b2984026814524764c941f7921b19a918865308a8f195e10ec7ec87df151a066c6718505154e316c02680b30ace458466c83f51f1618840604aa794c23394333865f06020bdc06c8cd319d21ba41d586df073e28da546d2b522d6336462d89eb806e2a4245bc301060a055c0d788b684a709840208252916f064c16a88b701b200dc80789eb02c22a441a08ced1a6232d446ec1dd00623caa45bc193087623741a08c67009a45ac3a6874f0e862a3445b818d196a0514938932507de486c69648b798ce01340c982f7060a22dc5248d3b210232d40aa8145149d2a361a0817f02ba32d43dd8a8d076a12b469648dd83260b5446e89eb15b6319c026916b14921d3469d876917a62a9c0bf908119692f4e0be818d02c6039c65a4adb83022a9c0508b0e959f1fd45a3434786020c1416a82d902e60d1c9bf4ac185ae0b4c2d582148af71f843348265250a2b042bd8adb05ee0c1416a8acf01ee05140aa8bd324e2326c1a08a7697a709949428adb028a00bc5308b7d19192b3e567923f14c232ba567c301060a055c0d7923f05aa321c0c98acf19692b6e62882d505a648fc6338c57030a2f4c56d8c5c97a748fc62b803318ce061416b82d30082481410a818b0afe316c1e3819301ce0d0497687d28af72b04942826505aa0b4c1f783f70c9248fc2bd8c6718ae31740c28adb85c22ae45b8818b0682316a567c341161d2b069428ac107de2b3c9048c6c959f2b041f7920907de4a1413282f7060a0b4c324923f0af634b465b815519de0b840a28a7495834a141328ac1193a31b421d804d158a45ac3a78743247e48ec65b4ac585aa0b640c78193033633548728d5895834a14181830500860ee485a859900d528ae16b82d322492756399917493970914a2d49c9939231b41fa8d4c93930fdc81b47e18fc219a45308301060a27240d99293019e517422b82f7060a0b54515807919b2403c0aa8cbb028a27441a08d309393033c435845700f2359c22980c50192004c9418d690c6a403c4358a2b28ba0bdc1828155197605144ea82a313951f86334845706020c142968a610366033c435900f0fc2065c03c8cd88fc321ac515945d05ee0c140aa89c9028a1f82515d45d00f231c23f0c079197519a651587e10cd23182515c7e118c200dc5488d13151e32cc5158d1d06020c1416a8c95036e066c95a874d0ed22a149d48cd095230b5c16c83bb23291f865478cb3145634743f0855d15220fbc1fb921b1a1d2a465488d0f0772051401582d705b2010c013804b00ea1d0439f87691fb22a149148cd127a63252548c43713ca1fdc3b48a8519a229860c58a608073129401c4a8f894a2a360c691b294df1444889403d80b600f2515c5670fc10216577835f15b500e601c8151159101fe03f808521691f8618082f7075e34243f08a6f145628c2537c39f1a492986285937e8fc31f84515c5651a49281605e90311a1d277616a82d313ba28145fd835717d5281616a82d306b60d945e949dd85aa0b4c5ed8bef06be30623f0cd0906020bdc1d382d505a634941cf8bdb17de0d745308ae68cd30c0c18082d705b2016c01b8027084a0a0c88245978c7a31822c2d14d0dce18722bdc24704c6168c8dc450d85f60c1c1d544cf80164c02244c773039d0f7e34b866e87a307cc836431588a210146b284cf14f50b4625d92c084ff0d5c0e64279a176429c3fe883a80f34b2c03c42758b3e4c5a0d6c02f0682448c3cb87330fae1ee457d81ad078d094e12393ea84830d040b3c4fd237e059a105c4310dce47e2060c0531076021e72a923a80f34b8403c80cf07b2517404383f107ea082c168827904fe062c060825309fa0904934945d019e0fc41fa827f03160fbc6fa827504ca159c502427987ea0fc431a827922f202946f18275002a0614170850b02f20cec891879921be4d7c6fb4279831649a413ac031087e0edc6f18db90b7608d46f9804b07be114c92a80d2818303046d391db1b5d030613c817d0316094c06082650c92476c6b892491bc50306a338dea810f033c970807928ba03040438da104ea0b469348da684eb369462a8c59087e0edc01a93191b5e0994054818b1b3e0d0489187970e661f5c3dc83c7078a06b62c685852485021e06092e1019e51740d6808704ea09fe8bc80a904ca37d213ad45d04f20f640c5825304ea09fc16182650c92476c6b882c11bc50b0e9348df484ff51741298279019e18c46b882c323b609fc6f142c3858637aa13ccdc923b63742129cdb923b63702043c1ad0182033c970843f076e517404380a9014a099400a8deb030a094c6e080e728120d0490a8e0713ba13dc2b38a890a4d094e6e88deb05c20614285901d02f206941a887d10cb2149c29482f309ae2b3a043c033035a030406792e100f20f64a2e828d031609e43fb87fd0ed21f5498883c7091615fc0438253062a15941e88a8505a203ac6f58de90c92159c61742d18316033ca2e82d10c92381c16194731e610f466e08db704ca19241708c0c862b517418a82d101450c563248e0a85a30b840678d711449094e0c58dc71b6637446e9834104ca) (ReplayFast.packedGroup 6 0xd1e2d091d480df002403742818f4e449a0f8d0ff03a504de0179166817304dc14b40858c8a028a040c26f16cd01fe0f8857b051a0c0c180845724d202e40408085050227ac33586670cbe0bdc33683a7068e01fc1368c91194a326c13383f10736282203fc9eb0b2e33d467683f1073624ac5de807f1415165e01b82d705a6099c2d18214868f0a341818301050233bc6968c9d04ce0e6c57341f188ae15ec14692690172020404289eb006e0c0417b81f1074e165c21a83471aba34b464e8643073609b456291a68b2f0a34181830105020b546508d3104da4ec45308cd8868f0b5c1698435068e32ac64d864326fa1fdc3fe90910f4e17ec54d857f28410d1e21a88551fb21fd49be86450c8636120f8ccef19ea3404648815b87e201640f84085806e0bdc16a82d300b6033485a8425110a220c865906b110e0d5c04280bd1a5902168098cec810302e44f5803724d215ec146830105ee0b541698597010a020402d80cd216a221444183a7110e0d5c69883f1083a2222040c57b051a0c0c180828124d202e42cb8085006a07744f582f7074e020413687e102b602845b3890f073601fc69883f116d1056e146830105ee0e9c18282d505a60d1c0d7815b07362edc5d7835d158d056e16a8d3119a6064c8d28b1902b62a923f0ca0b073634c41f8841d141902062bd828d06020bdc2cb9269017202141d389eb006e19ac333865f05ae19b416982d9194a326c1f8839b141229b4050888715b628bc013861301021f845194a6d85aa0d1ca0f8c8c941300dc0538b8b122e01fa042c9eb051a0c0c1808d4d14123274140826d1fbe1d4c3d3828d06020bdc16983a71a5a0e6c14b8baf03e60212504c037051a0c0417b805b019a42d41d38d2d140f0e6c443459783d602e44f5803724d215ec14685971a9a10d45038c9d019a4f2a503c1dd04da2b1402c91a08b2f15ec1468457017a165c6b48cab10aa09b45fc45978c864eec8be83f104da32822bec26d22f907c6321826d1ea902e62bd9269140e02e42be828d06020bdc1d3830304aa165c676823313ea0e8c0f845978af60e6c2bd9269140e02e42be828d06020bdc1d3830304aa0b5451489f5068208cc5308ccc8afb0a3418082f7074e0c0c12a866b0cbe0b4c62e8c67073628043f08adb146605ce30985ae817315ec146845706020bdc16a80e10afa027c05080b902e6316c1d38a0918cd05ce22b857b140e0a34070857d0142027c05c817305ee0c0c12a830104660e9c2cb8cd307362a322cbc57b08ae49a4503828d01c215f4050809f017205cc119932105ee0c0c12a830105ae0b641d3859714da22ec013806501762ac455a8d3105260e82536c17f171232d22cbc2d505a60d045468ab306c62d420b9c28d06020bdc16a8ccd074e282467640b985aa0b640b9937f017210ac85a457d8af60a3422b80e1140e0b5c16c8a6d181a009c05d857d0af60a3418082f704de0ebc68283a316cd15f69348a070af60b5c16c8c0d004e01942be82f706060a3412a8233168209bc2bd457d93920bdc181828d04aa31b4638857d04de2d022becc5d03ba10d42cb863126fa15f43fb459783ba00d414682d31a720f1c0f9859716f5303617b83030af60a34503825524d20b4c1dd89c9181a3174478891928da174431e8922981b23c4119828d06020bdc1d38ced155f0e6c48b4a6d8af600fc04e8a6d051a0c0417b82d505a60e9c55d8c6694db15ec503828d06020bdc16a82d314da08cc1d38abb19d929b62bd8a07060a0bdc0aa8303051a0954146830105ee29b455781c5075e2d1254bc17f19a9281e934857b051a115c16b82d3008230bc85a8a0701c202e454b82150b4648fc6064a97851a0c0417b83a705aa0b6413380a1017a05cc6968cd514130e6ca0f4a078af60a3418082f7074e49a416a8a071a5a0e6c5148a6106823352503d0130af60a3422b8303060202f41408041185e42d42bd828d2026115c05e804b06020bdc1d38a0707ee319c628839b152d281e2bd828d08ae02f418082f7074e315416a82d3140e282450583571a7e4c2464d4c55851a0c0417b83a70cce197c1368c9b07361ba456d4c2f8af60a3418082f7074e49a422b83030776109400f89c9185e099c62a8c57050231641dd82d505a62214441888711020d5c147829318ce34c401783a098b332746a68d5d18da10ec432900298af15ec1468457017a031c6ae8d2d04d6190c9f04c5588560a3418082f7074e0284070937f017a335469681810736230a617d26900820b5c16c8027077627242bd828d08ae0b4c10a820d014e174c07085a30bb225e405e86431ab930362bd828d08ae019405e89c91a9a35746368cb70c8603025fdcaa5014227a25fccfd323352fae1fa80c097a7190c1d04bc187ea48ea573c26d16cd2a5e1368a0a837b06f40e081b915cd06f654b81bd14b12b6e16a82d3146f2874514835f146d2b0609b9126951b0b541698b45203602844fa47e193ea07cc50e408585aa0b4c5058b67176e2f045d780a10c260d7404246698086099c560462186be09722bdc6690fc215ec3108a8d1396324406c866b0cda197c33389eb194a32ac20e9031193a16bc1f8858b14792a9e1dc804321692a363108cab04a632446288a8d07de0fdc90d8c9c951b314418182d7060a0b649b087f70ff21f543a1879b193a)))) (q (q (ReplayFast.packedGroup 6 0x1da45428caf1ded35fe1f88f89255e021c22b857b1cb235de21d863d033643c45c24d5988ae15ec6ac8e589ae310ec0268f8d13c9359e6b38caf1bd5359e22b81450a16359c72c843b188229940c7819b0aba45840434d6788a234f41fc4d65810e42047578d651f124abc6f583f724e24a4c72c4d6581ce00d41da83f11aca37aca2e8e5903ba46926b2c0e700a648ec94c87409ab33d641f8805908763fe47ec87f508be19147cb40859eb203f405e8e5908760fdc6ac808508bd3566026843b223e1fd26aac64d01ba34ee20b8dec99df1934608c0d71fe91f26542856102fe051488344858c6a1f22043c0871a7600dc6088e57019a12149538f86890b021c6088e5728ba3d5c6778f93019a09bc8098f2d03ba096439987fd090a03f421c863d245e4df47bf4cef810e304472b84850bea15ec6aa4c11890a03f421c8cef1eae18f41388c111f262a0443288330f3e2d1c85d829b0e36028a608c48501fa33bc7ab82710c7a304421c82671e5a303c8ba8733200a1ff43cf846103860a6a677cc11010e121407e826104ca3cb47c99175200a20cc836857f0b1643e47bf4c11815a021c01b80a7015603640c58f571dea06c41388193050a2c3220ac41521912ac62bd8a63819a404a501c0d902c11046016823300ed021e6f48c111f0e014c53184111406395c0678f5715623e4c24280fd24d23dfc6778f2d04ce48fc756808722ed304624280fd1406395c0328a630822033c7ab843922ee18f43fe88451821298e5588f931bd2121407e83f507ee3e1c7bf834780860d1a501cd591bd2121407e843b15623e4c1328a031aca359c756814524e2310477a818f14c5359e6ac8ab11f26099491f4d659ab237a45588f9304ca00ac91f8eac9abb48cc11983ef2586379a6acc485015a03842084d3d819e02f2558c4850bea104469e8e57019e02f47bf8ab1233e3cb2558cd3d1cae12142fa8411019e02f47bf8f5701fa18d46f48233005a0e845584d3d9a7a35569348f7e9a7b37a4026848501fa18d41fb827b1ea934e622f8e55241929b621d864310ca117a501c48501fa34f469d83f720c63dfa208cde908223d5c536928300863dfc24280fd07ee09945018d31880a03aa536c48501fa3e4c62a8a6c9a030fdc98c4a6d890a03f47c984111bd234049b087f7212237a42088f5714da3dfc24285fb0afe44648064d019f26121407e8f5714da3dfc1fa8ab18b323e1a536c48501fa0fdc0b093191e5910466f4848501fa0a342088f7f07ee2ac47c980bd0c8629b472b4ab19bd210447bf8ab11f0e33bc8098f2c99df121407e802f046602141d04ab19bd210447bf848501fa021424280fd07ee00bc24280fd20263cb41198bed1cae480c1358ab08823402c1468411201a43248c14bd384662f4a52ac43507ea2952674c2670c2d3396849885499c3036c9fd4b2781b62c9a669c3a301452a4e90391c0808f12b40238a92890b121477a8cd3201e063406d80dd01a237a47ab8e57032633848b5874d0ada129429284f72311338e343840099c3334c80780d1088e395a66fc44720f133660c9844722d5334e2428ccd1cae06c475684851dea334c2b6819309363dfc66c84491f0e337c6f480db08fa193405183ad1eae0e8c4f64cdf87e649c266cc4851dea334c2b6819302fe11dc06d80dd1bd23d5c026814501464a7c1d18cd5a2521d42669c3ef083249c46f44ccd81a24f7a665c0d71fa1332606d929c890b12147bf849b8816486a242c56d139e122c2528ead0936113472b8033090a3e1c0c590e91bd215de1f98145237a483224dc4a30ada142c69e8d3b093610c40118019031602ac293817928ae0d3a24dc4a3093634f469d91f9085a15b4285818b1fc6149a242c18b1a7a34ec1ff80f18a1612140788178890b11241dd850b0862006c07983e90aee15b494d40f1889203c41dd850b0862332c66483e90aee15b429284852535332600d80651991332e0788c0107ce006c664d415203903c603380f107ce04f480e44018776112420086c918ca1ba2661cc4d1892313e6268c4e9977330c6248c4d1975330e382870d0dfe309a627c719189d313638f8709189932ee38286fd1845313638a8c4c996b1bf43838c18817309b405c8ff899670eec0c5850b0ada0b44218920f253615dc1f44cb181aa3e0a657c0d9253932960c58265218d32361cf81d6990f45cc86386130a5103ee01580fa990718f4a11427f8a220eec8ee410984fe042263bc0b518e33f540b14c5b8c6e469a2acc1a70ab1316631e843908c11f0e1a092370f860daa62bc19325692a560948b791529311e38a94028f5f0b943d7823a85d30c6c08282e8982f315c62c8c170e1a311a62cc70b0e4630a262bc71f0e3a1c1460d4c558c7e028a243c63d253e3e142314139818e0e3406240f5890e04e407a47e980821fa24fcc04d26991e764fc89f5052627c23b8c7710f3a4482617c07f1aa5152e2a58f8a981b0e141bf86d6977b019422883e897171da40b24b198b462c625c4cb0b01452dee21d804d23692dc613182470b46005a58cc2d705a6404c1339205013a0852573c2d705a601141094adb85ae0b4c0208ac584ce0832558c2990f421e8c7fd874310c601da546c3f722ee3e148e04a6d887601348264a3385ae0b641dd913c941347bc3fb47e186822dc22bdd45d0179) (q (ReplayFast.packedGroup 6 0x4e540db91d9235506b60848ea5076e06b480780d11c9e01645248d40835b042475281ad0dde3d920d6cf7307e20424752843d076e12946a38eed035a393c02c8a48835b042475284a51a8e3bb491f900f1a4e348c0668a2b1bc2099c05181ad1e4935069e78eec99c701646ac4a47a44e3bb250fc51122c11f961708a1e8a8751845a34109821249a47b2415380a62952084cd251a520ed40848de102a6393c2a18f730fca0fbc1f98f6d0ada11246598eed088e49cc2dd848b1eee34646718a468fcb04246f081531c9e1f949388eec8fcb04246f081450fca04246f081531c9e00cca2547e58a16150c7b981531c9e04246f080331a4a34a40c78d4103361cfc7bb8569089644244e785571eda131c6594543821237840a98e4f07ee150c77687e52622122c4e7855d0ace35c40cd8f768fcb04246f081531c9e01341fb8d508a8704246f083f702a649c472741538212378401983b5028a33347b980bd07ee054c776817f01ce1f247bb85050ace114c05183151eda014c7c881330e8215fc3f2807d0e5a3c9485b81d904ce01042a14315877612f421885f12599054e1fb8d251a52142c0c581531eee40843fb87f90faa1d0c57d8f9109163db44e7852908a2515c18a415388a643ba084c0f71bd63dcc01b80a30212393c55880cd157e3c947b682e107e210748818b8d143d04260518de91dda039c0bf8deb1ee600cc1da8d271a46064c6f68f7702a64abc7b68f2b18ae1d343a7875100fa1da43ea87e321ae05940b19311078e4cd428084ff0212123c2b8812b1fd137b621d85ba9bd337ac7b990a50316393c21d8ded1bd23ddc2b0819b1cae3de45a3922d0fe9395e9028c0f1e4937b66f58f73214a393c21d818b0a1600cc6f6855d0ac214947bb848b255e0f147b687d30fae3f643ef87f925ee117a6f6cdeb1ee64294727843b266e1fdc3fa87d51fb24c4424589cf0ace48d47bb4deb9bd64d247bb4deb9bd605f48744deb9bd633247764deb81ce13f46f68deb02c937b63b6875114fa065c7b68cb1256a393a6f5d089031e44347274de987de054c7b98d8181b62c026b9c3ff1ed9054e1f88d728133128c798405d8132025402e81529ae74abc7b64d67865a4bea6b2c3312675313610086b6953b051454e4c49996a31246268c249ac33c646638e429abb01649148fd90fea0fbc8104d59a0423e149144d41828a483269fc0e1202534f69148d319f0a2e1265dc02d04663fc23e4c1970f9132d63758cba97fb1c2465a4abf94664a9a3b3c3b7157d15ce0158766830f061c2b9484f9466213a43ac44710e928ae0688d3c8a2703b49434049809228aa174c68505d10b4628982d08d87106c3614b9f84c64e0259dc32726652aae03f8d72947317d455042af8886439a08ac18520c9035e0158bfc808b011408a4085885e4a6a00ec08501fa105c00e82af1eb2021407e80d7089a11e404280fd055e19347ac42af855e021420b80fc855f0a3404280fd003a113406884771602021c05183ad0dda0abc51c9329206a032200ec08501fa105c00e44f38336111483c4401814600862b18b9e803b396404280fd003a3e240108087080237ac06d92e302fa33248078ef700ea3aba200c021010e0164220808501fa49a47c0802f07e6066c9148c410e9e04fc0a287e31d5e4cd410bc4b1023315b48fb407584f64d2a010c08501fa2c0406e80db1eb237ac0108f81269e3abc0158d3110a9008604280fd1602036c6f583f3010a03f458080db1bd603747ac805910aa1d3c3a1923b21023aba00ece59010a03f453e8deb24d23e046ac8f590042021c2b58651097a438c9ea8013003a01d408c813f09e504668e0874f0e86021407e856b27aa12f4017804d0892463c2e282170b920464039821304663cba03ad0e3010a03f42e28a46804339646b0808501fa29f46f5804d0892357423b92290e9e1d0c3a68769033614b49348f81005e350469f8cb31dee06c45428eaf031a14ac01080751556071c59d4021810a03f401084009ac3021407e844914fa37ac9348f81005e350469f848b1966129477b87671d5d3576042856d01f935660428d5501f934c63a687811aba4d6c7974caf84f635825c4cfd918ad021604292691f012136026827b26451f363fa8b88810b02146578deb0f9a3bdc42683f7076a10e422e87f50a6e159c043408588ae32bc6f587cd1dee213451d8e591a7a02148078eae9477064c6b84085909a1f3477b8457195e37ac042828d07ee49c472c8d3d1a6228ea426c7cd1dee115c6578deb010a0fdc2b08087210235947578f2f24e221340b047cd88ae32bc6f5808507ee00bc3e6855d0ac2021c84089cf1d5e122c0a28d67078a3e243ee87491f211f360c58caf1bd6115c04283f70f9a033c72c8d59266d1f366578deb07ee360499b90211cb21f340434d81995e37ac22b808507ee00bc3fc8743222a3abc91d8d6700a63e226acc7f90e861fd47ec8caf1bd60fdc0268d71245248ec0c78087218a3aba657cd811f1232bc6f48ef71ab235945018f2e9bd336047c4929d01b235626c0ccaf1aff4abc0434caf88ae15ec72c8d7f1eb232bc3fa8fd90876066c83c4d7f995e1fdc3b480d9201e4a747578a851ded32be81084570af6396421d83f11f124abc043819b195e1d3490b4caf87e23e246bf8f5904a2502c75792af010e) (ReplayFast.packedGroup 6 0xfbc117421795ca1cfa105c5dd08f9053e1058f5309123d4410b80fd08460fc40a78e4300b235641758086829f053c2448f5104163d4c10b8423253a3b848078e9901fa10d43a583b71a1a34245748453103716ec04342178e96053c1058f53042e37545808087087a0edc807929d1d3216ec770421789123d441058f5307e6085a3a5c4891ea20fbc3a58419042e37523a5c4891ea2082c7a9841d0845122610590312436102c075420b9506082c6ea84070911082e0a78ad901fa1d2c721820b01791d2e0a78ad901fa0fdc8078e99028a00bc21c8c4114ca49c40c7819b0aba3b8450f80868913053c56c80fd00be4abc83f80871d32158401b929d109e024c7708e43027e05fc0c98fc109111626537925f0191090e2c490a880bb090c02e458988164462200c0eb2435053e0a78f510086206c0a78f5124360f6420080eb0b12021c20080fd019a357472145898ace053c7a88abd1ea60394635874b1d320634256915f0b111d2e0a78f51080203f43a5805324761d0c2d087f926c20072635c14f233a3d4255ec14f150716647a845898a0a0ee40c6916d095a321ca0c86c91fcd053e20080fd18d60334721814f15060bae21c83f10ace1624840801d1d3200cc1758abd26f90bae3fb87f50faa3f641e28c570916273c770414f98d60334721840101fa021c1758c6b019a390c043819b080203f42b08439080e053c00e80a3157a2e143fe87f5108a1fbc37685490c5212c42d891f099c71b6485d4c6b8802108c7a98dd501fa0384515820b88a20eec1fb83b51a1a34240b6808720421fdc3ea8afb09161cac770850b03160b4410585288803036c0688dd509363d4410b83f308023d4a40dd26b1ea516268188f51029e162440d4a83a55e3d4a0a7c14f05d73d4c1f88ce2829f0f646a08dd500be4abc0a7808718d61b9c251859f0d6a1a6c74c82eb150646a26a0cd4102da021a6a0c04d07ab0fdc6ac414f9ea6101402f92af010e31ac74c8151094a33040a7902b07a931ae0568a551dc2062c9028d6094ab0ed46f6481b9afe3d4a3a5d0311ba911d6323907288033434684874b1c86021c2008dd508ea028a200d3630c62390c1ff8449009a10023a5c3ff0892295223ac3ff089215b423a8631088e017c20192af07ce16c404384b103361bb42b185490e96206a395c4370e552a0e0668d608f9b066ca15458987e2470c7ec87cc842f00bc1e08589010e2a0c7a98417042e33347214217887a40240cd874f18821f8c09f81452712085c74c4a8387821624043802f077611245418e43088a066c620813f028a3a642b684a507fe4d8c0c6923f0a5613d430886c922852a0e0688ad88b133d442c48f530896343468483ff13ae295665980668b130fcc2c44865895a50a22c4c58921023a622c4c05324761cfc88484171c86034458044239baa108c74c80fd086a0fcc1db8589279e021c770872ba73a4082211c0fd005e014c211458981fa00bc02990811d32108e0a2937b14a90c5621d886525fd0b1e7fd87bb04de461a13ec037019a029a127c2011acd074636686f482db113c0b2c5670a0a0c5207ccc6b18ce033c07c801d2506099400980190086378c1da886701fa10e40b284f702da01e46f2845110d6480c6008139086209f49b7824f0c920b2419b85ed0b3e12ec8fc416d819e219c07c801d051a03ac07e84392506010c6f18013007e369422883b507f236dc2dd91cf010d03e6067816d160611340e88dc71bc6162c07c8de5240609ac8cd92cf200a0fbc419919308f105b60b680fd0872033c0328451240609ac1638de3076a059421183ef0ca2021c27e83f91b6d108e3c992e11b8d0b1e31a80cf240609ac21c81611b8e034c2d883fd1779074622680cf081a162207cc3b7019e108c3ed87d30fb2429c3c3873321ae2a0c6918b03089a36946e3803103ba162c8cd8de70bf607e4135822d0c623f4406482c708f6004c025818f072a1574979872b02fa03e40e84a8381fa0fc49708dc7006a162c62a914e8847033c43380fd21d6108a0b2c16502d9108e0b08dc682db01e46f2416588461db43dc8733019e0eec032886b240609ac0c7919b04b2371c00681d923620104013817d02da05946db40678ace141425e865122c22a0c03390489a5300b40394d278ed23fec9c84b91868250b40ee8b909a4b3c4c0cd8e2e9a4703748074b239e4e0d0476a4b1f806a4b92567c44d21ee3f42523c3bb148d2afe13d8b23163e187c5904a47889210c2301c3b1070e50c20d4c30705f20952084c511242643cc0d492c8808f011c7bb810921023a92275d2b51f0a4b520d6c6e50c061b9c27540f1819a2afa023c1ad1eda011c7b9856101e23bb45238acf1bc1291e0848ea501e2291a567c1091d4a42cc8b18f65031e3dcc1dd8d711c9e11440fb40f1835a3db40848ea501e2458c7b240f1808e03c41f784fd1ee6110c1da8f7d204103c60cb84fd1ee615840848ea521523d941da8f73088606b47b6900f031a03c46f080cd1c9e395c7bc89f7a6022b3a078c06d13ca03843fa8c010fde27da023c1ad1eda14b40848ea51a4a34a40238f65076a349c0788eed032e00fc807818d01a2036c7278de11cae013480487551a4503c60c480f09a4f06b46b94d239c9e06b47b6844908860eec29681091d4a1fcc52484f71dda144c8b7843101da))) (q (ReplayFast.packedGroup 6 0x7ec14c82d905ae15fc68f8de919d6162c9b48d0e85af0a6464a82d718c2013416c8d1f088e18c41f4862485af0fa414c82d91a3e325422381fb060200e431886670dee19b468984030b6216fc31582d720d221046758d0f0b1634ca336c0471a3e19b46878851106617ec2bf858b05ae33aa428cfd90fe202dc8ac818f22623472336c0591a3e111c834857f0c4b34cc8c542d98c8e00e214cc29903f600e42e385bf0c8e0b646558de9201a19b464842d9860619ac2de89eb0072191c2df85c70b6207ec31882d918fe09c4223862b108242446f4900d18ba498c63642d98072191c0fd8631009a09c4312885113ba0a6a14cc0390532191c181830105120fa416c466da10a327216cccab195a199c32f830105ee0ea437482d919350a66137866d06060c0414480390532191c494429983f600e4318864710a20a6c14c89dd846647043a6909113ba0e8c68249dd93ba425c6f449dd9b0a0e7400e492998fe3204333865f06020bdc63383a90dd20b62428d1cd0f3d19b642883e90072191c201830306020a24318866d195632b46488ca1087e42148a98c9d200a3fec8348833108215fc2e7862d22b218046548569149919b61f480390c8e100c31884470cda33d46b48d6b210a454c5408d4d1ff620cc3cf906910820a6c2bf862d0e061802336c3e9060200e420d83030512036c201866d060a283450983db141e2c04261485180da07ec01d82d727d6183c0f5830306020a24333865f05ee0b5416985cf07521ba4428892916962ebc5db8bc3178e0c6433f89dc92530b541698a11063e285c5da8bbb17a22f3c1ab86791251285e18f82d505a6285c5e68bb9176608741ad867f0f5d285e16a82d30e2a311c051835b175928465a48b4d188e2d3a428c851051e2d441388c9a90a30c0433386f705aa0b4c4288c2917ca30ac5fa8c1f16c20c9c33989dd86be24a610e87ae90a321444948627183924a610d82d505a624a45f08bf3063219fc1af87ae925319cc53786fd0f2221849a0485185aa0b4c5a98b5716ba2d7c1af932a87d309bc13d8c9485b30e7436f8bc683f718c401c85c90ba6191c508935b03f60b6468783b51a3e32542238047007219ac3338d09232220cc3db84f70be6291a16cc631007217242ee85df0c8e07ec22483e900960c0433386f7045a0bdc31282d908e60ea46568cab0cce197c3748c9b073a1b7c4ee8c2b0e0e309a16cc30306020a2416c462584e2111c42842d98602199c37b826f0532285c5098a190f4218948488851195632b437e85fc83f718c411680390c8e0c0c18082890bbe17242e985dd14224d6c12681fb12522b9a0fdc303060a01ac16c8c951a1e344c63083f304f624b40fd8b6892530c0c1808289060a01ac13781eb045a0c0417b82d305321e8484885fd008242d41d789311252311c4954a4d8dfa1c045e54a1186060bdc12a80db06060bdc12a840320d20c0433386f7045a0a245268a1115ce2d942c58c9116aa33d25b2cc9d16aa3532573ccab16aa35a2526cceb1a1e347c2c58a11949628443138a4c807300e45b285df15cd2d9603f8d17007208b43188ca704e2111c428804d00b231d44f58d6295cf01fc01c830305ee2b9c12a85d31632403405e8d5295cf345c181830100b609bc01b80cd0506220485a4adb8c221bf44b5482d87ee2fb201cc07f00710dee21c88330fe2357c41e87a91fb209c443a929f016a0a6c8b2837b099e14fc02a86c110dd0b5e01d93fc809315bc416881d0b2500e672b8e4f0c6200e463a823319f201246a982d715b602f22cbc39d05350b5e63a8ca723821d348488b191bd2425c55540399cae00e46538d7900b609bc181830105ee00dc1d783a3050624ac85a40399c9e395c01c863106060c0416b82d3015a09c422382890b2e2aac5738cf90076084c2bf89eb1fca33946b14ae795ce40c46a94ae783d60f046f345978c6248bc2cb8d791aa633e40ee8fef0f2e3fec3eb884122b218b46b78ae709161074798860d0c222daa573cd5305a62b9c0f98b650c222ed42b3870117612b9e01983ca8073395c727807f197e2b9c01c8c7495cf08cc67c804915ce354c2bf85a3155602f47f28ca7239a20ca72cc833200a454a72bc07f1a2d2d5602c84411f1d2d4616a82d316aa0b54169835b06ca2d42727c30306020bdc03f8d171af20a0c13783a901fa0e745a54e438bf6424c7fc4ded913237ae3848894940b51745024de980824ff2516c43b10a1289e5138357145920d641a92fe97f32fe442a4de79556345c67c8d53017a45f41368ca68aa7154c1c8813d0df219942614de187ee31aa6eac04d026535fe32485ae9ae7168c3274d6187020aa41d74d5d87020aac1d74d51864e1aca061c18f018508fe01d823e9a833f643ac40d581aa15ea69cc43b07ee3102686c3830702030a643c8590d65194e42e8859104e41842c98653092131ae21d8d3896df02f47b14b6b96de2da41e18b6a847f08fc0f24ae9806e02aa30dc30f27250df6216861a80c7018c062434d86fa0d3255ec361268d2a0e46680268187016c0614a6f864e086c11d4a1f81fa378c1fa8f7a909f28ac070474b8ac20c522bcc579080a16f20f2c1e504211cde10d8ab68d5f1a9435485e8891316f42f4442398aa007219cd4750ce6415435742eb8c6e18d47af408986721ddc0448736845f) (q (ReplayFast.packedGroup 6 0x9bc6af87bb0c5a120436087eb059e0b3412f46c78d260bc221ec6c92199108e2b192ee880319d43da43d5822e0e6214cc21b051e08e2121c56714a2019a060c2511b0500f613280aa8053030471a82991da600a407e8d2301ba3a3401e8dc714fa3ca41db844117b2206a014c2991da6030471a828d005203646e3803d1d1a371c026824321023c9c1ea80868533030471a828d087a03f401480d91b8e108c14c8f27013e49ac2004423887a03f421193cf1d1910f60c5850b01ba299c00a8b1326f1108e01980c11c6a00a406c8dc705320fdc0a28265084631aa014c0c11c6a403c746843d1da64a740c58a671b8e45e400a8029028a2724793443da01e3a340608e350876064c01e8dc7087a3c9c1da85bb010e4abc794937b09d510f601e90311b8d00f60608e35007a214479340c1887a03f4a2e80f9019e030476983f908a201e4794443d819e10f456c8f28887b272c043843d01461b1c76980cf201e3a344eec563045d272e067864d27c5030622b80c11e4e010c03c926b1e510306067900f1d1a1f24043845707ee272c941801d25263ca462a80c09397004c03c91cf1e510a6614c8f27247e3a340a2802b10a23b4c0c590f518d2005407e89c9a03a063c69c485182fe49c4073885107de0fdc04380fd01ba2c0214cd23f1d1a010c14c90f51c6a00f4769492980be102404b486984c20a62335c2330cd521469818fc88ff73f240d084fd01ce2e2c3a644af87e21f4c3eb8ae50ff2157496a449f885e12bc24f47e1827206ca069c26f01a51d8e133923e8d871b0c05e46f78c8e4d8a336c04d2616427494f466b8c6e1fea32fc6411d5518ae1388643106620f4853837b0fe21ea43fe887505361c3c5a3462584f6481c99145f38c62118a2d5c041014905de1d5926d06fe05da2d4c67708fe20fa23dc67f06ca0b92226c3310d1a16a435b440f88fe041424b440d8d1a488a0b7c16f2131052e095814a880704ac23f8105096a1d8c0a543e983a2417c30c43cfa40a16ac8e984a70a421af2162c25110d10a2600a8174835f0a240d7807f058a2aac01082d316e233e413280cf250600fc65f8a6119ba03f416a82d305c21f82144c2c5035e01fc01082891556329c02682d316e233e4182c44723690b5e13291c8858b008420b8cef082e0a240d7802106020c14064844b089206dc1628d69195635f41f9819b01ba27ba162c30100720c0c17b8ffd01ba09941d582c4851306bc03f8289004200e4180830518ea31fc20b943b182231ec62881b70336350c01c866b0cce0c0c18084491ffa16f437c8abe835f06bc01080dd007234ea129c4470fe506be03f80fd00fe00840d78253054633e20d7c28900fe31d40108301060a0fbc1f98d6304a606bc06789d710d629840d941af80fe06bc67c42a383ba162c3cd8b1f20021f6c1af842085130084035866b0cbe0c0c4e5928513d616bc2de803904a25072035c02100fe01aa117c6ed0a8d01ae0218aa70b3208bc06e80a52562147401c8303060a11f423d840f089a01aa117c4030b322a9c181830500d6272c67c80fd035f29846538301060a0b541698cdd035e064c1a08b25151e0b8465f403da4e208bc93940219cae008467580390cd6199c1818301060a00f4630803b15220324225844d1a3a06dc64a86f9051216f40cd8abe807b0084675803d1632347a06ac6df008d00f60108ceb008217d4036803d1a1e0c0c180830501aa344c1f982a305120fa403590b5082e24b2151c02105ae33aa06ac02119d6010401e8d0f0bea0ed43358667077628cc85a8c9507d2012c22385f3148e13dc3dd918a807b00849ad8cea804300844f58d1300420a8c3a680d51a1e00f41e740d5881a17d4151874d1a260c0c33585bd004207ac32f83c10b1616bc1e78039140a035420d847d1496178c51e83db099a2912206c2a30e9a344c010807f1a3e345c9b383cfa3863252151d1ef192a01fc68b844d004200e467040219cae0c0c0f582f704aa318415180390cd6105c01086250b4210341e785ed09b24f542de46258072343c9b18667060250ec37c8d1d007219ac18182f71a2616f41f985e70c26011c3768c3f18761c641d78c0a88f332d46618c2a8043105c0f580390042113406884788043347c18182f704aa318401c866b0cbe0c1464a804d004216f403585e7154e16ba010c03908924f542b580471a3a18cc010440d881a16842f342a380fe345c5d18c61054601fc68b80a700260c0c18082831fa20fa44fd42a381a232541f4804d088e3fda064cd43007300e432680390192192455540c980fe0a8c01c864d0192100e03c8d63008628ca151c40300721934064945d054601e46b18d4d19ea272498c42a3880600e4064864d019e5174901826b05560a8c2fa86670cbe0b5416986e916fe03f46338ced1a5a0fdc3c9443f88a2019460085c707d9100e12980388533033c80540c98072193401c825300fe33e403f8ca70192111c553804b2369032603f80390c6219243268253194e354c555917f19f100e601c8647019107ee0cb81718dda158c59f40c9807207ec226866b0cce0c0c180830501a20a0c2f98fd101922b3c00992f302e20a6216cc6fd12d90b5e068844d0cd6199c181830100820a0c2f992f525e634240648acf1a2605f427b8171076e10fc5848cd0853314140d941fb8072) (ReplayFast.packedGroup 6 0x62c0c68f0324e23aea099ca9f008e07240b080d904c21fa4579802500320eec0c5818d044639b46ce8e1f00a605142d6813284470eec22b92f9004a00641118dff1b8636c462b80330e9a1f542d683c684470eec22b92f9004a00642d6802f1baa0f1c0a287d31d122e2476141c9953e011c11180d915e60ee400c83bb053e072405583d51f3e37dc73283f500a6356448c8fa9085610941c5816f25750f561dd8457153e011c11180d925f200640e480ab053e2bcc48c842b084a0e2c0b788d907aa39040cd92bb1e990f5605183bb05463edc93d8e7883930a7c1118a9f008e0adc15080a10716072446788bd0c4623520e4ca9f008e088c15b82a105660a7c1c583d50146036457983b9077624cc0e281c9037611647cf8df71e76399421a802d1881116622c82a31f6e13ac73c44599e8613ac72043d592ce24ac311896c853f028c1118a9f008e2bcc21583b900460a7c1ea80a102f2116424b88c3030224cc78b8f0305463b7a24bc35906b60d5c46988bf25f6422c19788b9037e226a22cc023085605e41dc83bb129223040c081c903763c2c78184eb1c610f5648a801901560ab41ea889f08b2236457c891706b6249a22cc1bf122d0ab648b835712210a7e05180d900322b7415482bf057202ac1568459053e147c0c687ad11b224740e0889e88b300640558497122a116449344978a3e4c7c0c6893d11b61eb40e088a088b3243c49188f11222236410d86b707aa2494553889e855b006487a8496853f24541af892684472a7c0238af30032028c1118b3d110e299c24b4223953e011c5798019014e028c14f8881014a009400f802310f6180c4428b47110e0ad4156889310fa086c59d888306be225c28f818d044611640e0888910ee10743d64b3b8d6e0f5498f889510ee225c553c69d064e2cec5538860968f06fc1ab8b4a8c0721ec54f80470032028c0528603110e06fc5a38b4b90ee0f5444146038032029c15a82ad14ce180a5a3c87b004a006400f802303860d94111851f112d0a7e00c80a7014a0a7c4438b3d10f606fc43b83d511060d5c1b2888523be225a59ec019014a05bc442835b06ae225c4418af9a5f6062c8454af38032007c21280cf018a031c05380a502c20a7c0b78887110a028c1ad8357112e220c349818d05e52a7e1468a9f01460eb41cd8887122e028c1dc80a1118606040c28f03157b4f3c75d4a9f957a0a3422b864f15e62af41f8828d075a028c1cd8887153e0e6c4ad842b003202ac308905695e70a3455e8631075a028c1cd888700fe10ac21283bb1ada06b454f9205118614a42938f431266122c2ae803521352af631e828d01460eb41cd8966953f028448b493381460eec0c0818512662a7c1f893cf1e152a7e1dc93cf1e0529be21685a319d1167e2cf913e948318f49be493387720eec75d83f11d8524c6461894906c225aa412c561168e1fce57987f48f9f09ec98a47658a46046c29346b1a332215228bc5170a3e2c4a33cc6b7024515661da87f2892f422c93644678d8a450a22dc32b1ab90dee1ca8631052a1e721bbc63706f642ea1b3c35906c62f52152c9330e2a24c214cc51108a61562114c6770d65052e23f814b0eca125a103c381054a0eba0fed0470f6104be52083ad05662e7208bc1170142290208bc117169230f4605812f187e1c5433983230d621c543398af910b220940dd8b3d038a2a7c26d8c2d1f9e2af435c922117ed04be57c8117169230f4605812f187607f438f83230cee1ac442c8861207e1f3c5088be7049e2d8c14a83771696053a097caf91692302c09781fd985a136c0fe412f987a302c5a48117025e2f9c33c8af906461ecc508412f8c2218c436c855d12fe1a4c374801d0d9210cc23380fd235e116a08bcb49181630f408b8c3f025e2be41ac836317ee2f9c36586930a3630b433b820720a630ea103c36317ce093c5b1871f268221743c7829903fb071454f412f987a302c5a481170a3e30fa08bc3230e2a0d9c1b2835b15f22f9c5fb8117153e06fc0b78b3c822f0b4c4bf832f022e0f541e683a503d6081c0fe8c3716c604bc9a1815510ba01b43c792dd14de30e45e4838704510a66197832326aa093c97d8af916c607ac1ac829896972f241508a409693302c61a8b4903922be25a4ca4101422e721d2c20117190dde1bb83a485330a645fb91df17912c962828526817310d402c80b8963f08cc026843b1f1d2b9e35182f5102212da572c071157d2b3e0838103114122ee45d88bf03e6233255fc68303e61eba553c12916f111c632784710bd12a4601a901e8d530d7433c810120ee4872114c6a904520c4a547d08b20d52a061bb821b063e48e2528c4f509da1ad494a4a4d8312511a502d1c104e2111c93b4827873a3f32167c681273615bc2c88827059d27ae50289ea949718e4785406793ae019a24fc49f2869291e28486c90a511ede31c804680173f643db800b253d2916323847c947b452c9d343e58d561aa41f24a338c8e4f5250cc4390c7a16c406945a58b4a467250bc2fd05f206da509c18b01a206c2508c10705cd28361a78aba940b28145cb86fd172928163848703174d27ae5d58b990e2a2ea24e5cb131511272620b895a90a3139c04b481b89c6256a3f5d32912c10b6613386b707160b62360c3ad122d0b6616c8968890306a485c42cf9ff6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24164e18703138123ce25780b915e60a4a46bc3b907763d741ce8f7a852702e45a385f501be0efc1dd88f91216281c55787190e363f144838901120a176c2e79329206a23ec48188d70a5a153433d856f11fe163c1ed812d1046408c25b40b9968e12bc06f83b9003e109405c88f911e60a4c4858aaf0e3624049948b548527037c2578b47017223e45ab86a511e60ee43438b3b120e1c34149890d1a1e2a7a59dc0b916752d5e47988f90772007c2128a0712121c843848901121a3f6c5aac0cb04952d4635287dc95b725a43a4896d15b6259a593c7150e12271430889be8fd70e4481c47d181be25ac4b486fd0e261fac4b640b9968e12bc06f83b9084a0eec05c86190bee236415286470bbe092c4e49105143e0e7c06345f7885a17742eb8614818f0ee400f842512d624ac12580c7014224c434a82d9126d092e13d826f1c8906a62158023278902e606f84af168e092c00f84250bee0b541c587d10d960c2c1c481a9046e032c59386870e9202e41cf8967125625b42e4862712c902e61dc83bb1ea23dec07e8e51074602e22fbc24b1ace037c2578b47077217dc5a890951ea12d46156839f129117de25780df085a0efc1dc84250c222d545a885f696ab037c1dc8f51169a259c495864504da03f444380d11ca12d361d180de8497092c2d1802500322d3413382150d262d4e91f82f096a30e746878d1123c52d3e1cf83a31ea12d362d1842d0d792d2e44b871511292d1e25783ac8c3310b430c85d306f92cf621685dd0bae185a59dc61111e12be638a871b13452bce1c79110955f242c381890c954f1a9c54fc6c5046d11ee18b847a94df041474742a5854a24aa503ca07121508362eb820c9397272c4db4a0791f21c5448449cb936a1c544b249c992b625ec38a897c8b3f1d244df89bb0e12259a257c64901be0ee4257859f05fe0c2c35286a71aae18e44df89bb0e120eac4b3459f877212bc6178649085a0efc21282650b3d24ce15988928fbb10b43ee4921885613842738522921f10b42158337181a0eaa46cc5c3137a26ec38a8966917b1d244df87091375221649e870f128d1f761df842523c51d263a4870d0e3e270a3e5c7cb0e1a1c644e247cb937e1c0c4de474992da1c144b4460380e222ca2e1c5c312d61c444b445c38e3e1c644e045ad8e3e268a257c649053d11660be833998ae064c196cd270e99081e199820685c709c43ab429f884a350a112c2250b79088e448861f113104ce349821281bf10ac01183bb0266088c06f8fb1053e11645158e7305c6011c19680a101460eb41cd88c303023c440bc833b03d10cb619682e38146037c099829f1f7a088c1dd845901b24be42578e05005e0a34012801912320a8c7a48247042223c42bf85d50b860b8c4928921043a0ce2257c2611e920a8c051445981be04cc14f8fbd0776088c00c801f08b205847a480a305460fbc7f692f8853f00642d69283095e0a7c02345ad8b5a192406f81330b5a09946bc8d7b085a0efc212859f8c2e167c30c45ad8266037c023832d0142028c1d6839b118606040c28f11279e3b22196c04701460eb455740df81be180c19684af01ba0eb2257c01925060eb2196c9170b5a037c323896714de10b413280470e9224dc19684af11f10cb66b3832d0cdb0f3430a45ad8146245c2d688f90bef44bc4a488c312620d7412789368b5b037c48b8265008e191c4b384af8522221c49580d10509037e33684af01be0eb42d686030856008c051891701421f2c0bc8b130d2a25ac49b820912c617dc81489668f9712bc1d686030cda028c48b80a1118610ac0c0818520863a223a4c0a3225e1a56215802311860da44e5896a81bf12bc1d6866d0446037c2d6860307761a547a18dd307e6272234ac22308560efc1dc858b122e258c05085af0d1e1a54294466d895e180c3e545ad895e1d247a783bb0446037c2d68e0b0c06011c3368e7901a21f2e1d688868cdb08cc336474981be0eec11185ad0c062c0c1d689c88cdb00bc3364603895e028c1cd80468b5b3edc1f98e0a895f10949ee44978d320bca06fc0df01450f5692e895c81bf037c1d6804701b6281a06fc019003e037a111c1330772006400f8fa504460f5406f804687ab04cc1dc8fa50446036c14683d484470ee40998fa50446399406880a3092e011c1d68a06892f0ee40998fa50446399406884250f95116602383d5875a0a7e50380a284470eec1dc8f9f1bee088c75d802b028a0a7c781817f18ae064c073874d0ea201f43b490d7216e058c0e6835701450a7e0c583b907763e7c220805302663e942158019004602940bc80dd067646040234223877204cc7d2842b039306348214133877200641dd8a9f008e04cc941928504ca033c0e48f9f1bee39941fa923f1d7649c487a8f0283932a7c023801902664a0c0678265250a115c1dd92f9044639b46ce802f00a607243ee8749247648fc70f4223953e011c09992850776115c97c843b044637fc01781c90fa61f743eb8fd90e921fe48b5920d03822792111ca9f008e04cc9428265044607240178033247e36c2111c3bb08ae4be402c8d59085610943e987dd0fae12bc7ec87490ff2382495a92d503823e420e4ca9f008e04cc94282650776115c97c842d243e0f1a099ca9f008e0ee41dd8af3039205843f480d902663e7c6fb8e6507ea) (ReplayFast.packedGroup 6 0x17144db821d0ade164c415873b0f220b941ce82388cf30ee41dd890b03e63ccc2bf83bf003e1f2c4de85e70e460a5431f8fc5134a3c6c79a8ccb0a3a19e42b48e37027e3cdc02c89e689231a0c48b83170b1e037c1df83bd0e7214744c685dd0f9613344cc847f0922202439d86b5124240bc459895706ae21b239cc0df136a269236dc42b09ba138c29142cb9266245c2c780df05961b6c06f80630772023c36f89330b1e1ce448880a111051ce61dc81f31e4d1b6e33d871b0e3225044d084cd03e614744ca847b131211fc39c42cb926619ec48b80df0e361c642c782cb12822684266851d132a262423f849110121cec8a884e7115d0b2e499867b122e037c38d858f00c60ee404786db0bba23d448082cb0a3a133447e88ff0d4611fc24888011012212c39d858308f524ce48b858f10fe018c06f83b90032008c1dd8adb14462be446989af127e240c38c871b135626742e4851d09c613344d484e7130a25d44c988ad024624ca57cc8d9140e174c4d7871513592b6e1df83b90a3e2b6c3f68af3933a1c844d64adb91a6267438784671361288e48b858f01be288c4d7893f0e2a1c6c33f89ad133a14742668985132611fc447849101422024a36873b08f5288e2c7806311a6288c562c925155f028444a4a2381be245c2c787151446249a48bc87f122e163c43f912e953f15bc2c94a6f87b613344c94a238142225a4e3c8d907460e7c0a789b9856e225a499c10507b63aca33cc8b307720064011898d0cf229ba469c3bf0772234a207c0df077e0ee400c83bd003e103c10485d70d12251448585cf0baa1f2c4de902f0e46255c4d2835709ce180c04b8de2881f07ac0128019135e24cc4a282130d0626e44d284d9131a139c45982e90f62201c266840f133126e606f89b58e4617744de493384021034662890b01ee046c459831f131a1a0449981cb134924ce45984e3099a180c0a5899891a71a242d748b9877e0ee42d785d726e5163e43f88c301be10ac1dc801f084a008c469858f11a21c84384871f1196235446786a7211a3f6c3628039019605d445c82371f8e1a4c46088bf06ae3bbc0c98e508b1f21fc46188d300c6037c2c788cb0e1e119c46a458f90fe230c46986870d4a0ee400c80230a36139c08f88c7113615b46178237081a1b2c45f858f1181234e06f842b0a4e234c294871509b22342498c9bb137e1bf44de492b8e0e26ea43fc87f014e248c43f83ad014e24ca099c02500321a3c09948f3923a1c74492487f80c6037c1dc86c1014e0a7a3dac4171d611b0631986391f451af626c85288c3f24943888922814f2a64053461988e6193a1bec2b506f9029e00c80a7095f0ad41d6437d857e21fa16cc551207906a600c8023023a136c092416fa8da23c2031cb470c32018c48b40b9877e0eec7e140638352186405c80df085a0ee41dd826700c6259c148892b110e0284461816f126e0b6430a896b117a0da44cb8f7a85b310ac1dc80230c26477c5898963129207cc591416f81be10b41df842505a61adc46c87490c261a9c8f240638c3202e425780df00c60b6449b40c7938e03f2031c60f12c618444b58267077210940f98f27018e0d7c1b482851292230c63980a102de018a16cc6190c2225ac13380df0d6e0b643e8894908560ee401188df02f644bc49888c302b3056477741a98c3202e425780df07721b043da837d0d7a07ac5a3896b12c607cc49b8f510d6e1f4416c81a90c3e252235ec4af07721b043da842d0d7a3c6a3dac3b9095e344468787dc8d8312bc30c87b50c261b023dac3b9095e0eec7ae86190172037c4798b4712d6265c32385cf0b7e3d7c4b489cb07ea19cc10e87b4932f25ac06f88d912ce170438b896512c20f6c266895e91e7037c30c8b47117b256c45e85d511b1235e45e88d90baa25e245ec5d10b9e272230fc3411dc518661dc84af169a037c1cf8f508c07180c4be45f78bee271438789a48bef1c6c38189a68b872be44e0872113490a4e1419132835b009400c8ac4817312bc06f83b9084a02e414985f7035a170c26c84dd18ca30bc5a845c38c32235c2e188fd0bba17842e5898912de261c39183db130613344c046198d0e1a9401282d3046e1adc36285a30c32113448686110e1a241a30ccc4d1679170e35288d70d0e0ee42e185dd0bc2172c30c82370d8a0e7c7a8863b137e25e44d9870f07b6268426689948c33343c1ce8d2c8b870ee400c802311ea186448084e7113a048c08285c3073a3a6a30cc70f211a24322e1c3b91d4d163e1ab81051d4d06b614980b9211a170c2fb829301722d1c2fa80df08560efc21283bb0e92186401c8fc30b1e24244da85df12f606b41dc83bb0d56353c1ed89968b1f0c8c38489b1137219d42b78a230b1d18662168617164e26ea2e1c5f705262d1c06f860d117a0a4c05c83b9077a1a9c1c786c51a16170c83d45f7968e245c5a388f90526037c30889670bee1d244b685cb0c3e25922fbcb47052623e412789370c26258c34180b90bea0efc1dc83bb0d4e3f141c786c512ca342c2b7858f103a216490e89690d0e08dc2e1d43b185d0a4e05c8b470bea037c14986190bee23642e985df0b9227244e585c312d22b6c4b1896b0fa240d433d856f0e26237c296858f12c2208c2a6902312be0f6c09684b68b87037c5a382930bee170c30c88f3164e)) (q (ReplayFast.packedGroup 6 0x37c38a88d101be1c54562439187223f2a1d9c42b0a510cbe03180df062e260c2e782cb878626720acc9ab078626220a5c17d065e037c38a817d01be170c215852909b607144584133959e24ec08088a880c704cc0be814b00c60cba064c5f712da25ac380896080c70ecc064814b026605f443f806301be009400c8159059602ac05283490bba173c23dc2b71b0d103e0e388a4869308344b6870b12cd056628d814b09ce1a1c1a483b3026605f443f806301be10ac1dc801900461ba43658179014a103c2ca8159169e033c82e440f9d4e060473f42cb86920ecc0a5813302fa21fc21583b90a4a258449e84e106c622ac0808ea682b305f4011842b02ea0ee42ca82cb02b224d408088a286930ecc0a5813302fa006401183488767052c346813302fa10ac00c8023081a359408f834f89ce14921a4c7bf024903261a4814b0772109434380c9154d0d26099817d02960cbe21586bd0a4d0c5e18b89bd0e46269218bc7190e362682158c693154d0806333913a829704cc43f820101be052c4b589690e26258415882d98fa2237a158c17d037310ac29481b909b62292100c06301be21fc0a588d9026605f400c85c30156029415b8618836b10ac011817905b205d20aec9050e2a1c244e2414b826621fc06f814b036a0b4c3498aa70e9205741008709137e05f41dc80190156029415b8b4e84030b4c3498aa7026605f443f80df003225b438389610156093c47c82f3064e146c0f5820912ba258c11486770ca5057603182b1026621fc06f82d30d262a9c3a4802302fa10ac0bc86d907720064100896d1292259c383808f12c2146c08f832f12c2259c0be83b900320eec81580ab202e098423980c702ba3bec7718435047320d42fe415d87720ecc1dd815d03023dec21a834884030b4c3498aa7004605f41dc80190cce146c08f832f040106d6099817d0032008c0da823885cb1a9c3628039046d08e643f8239126e037c43f8133062e05f41dc82e512da1c1c4b0851b12ba041c753835d0d2a252218bc17d08560ee49bf8a97196d0b9636286a702fa10ac1dc8023046e1a444ae8525020e3f6c753817506ba3f1c4a4423981be0efc39087090e3e08e428d866713421a9c36280391fb908e6099817d01be10ac1dc852504720e7c753423982fa10ac1dc802304723f6c0ba8fc70596056449a8107129905661ac81588597236c08388e08473263c0838946829704cc0be887f01be0ee400c802312d2052c28d898b0472250c0928363020e3a9a11cc0df026621fc4b4814b0a36262c03183b9056225541ac8239059622c40818ea685971a4c930423982fa00640118239023d0ac6349834e84730cbc349817d0772080681587e9169d052e0be842b0cce268c35386c50cf200e411b86910a4904ce43f80df0772163c48b823902960804158851f0cce1a9c36282cb134619e401c82370266091c5a742cb81be21fc2c789170472052c10082b10a3e199c362852103d60c8c390871f1342260c33b905115e6194c35942b183d6009400c88d90b8614741588a0704264dcc2df89cb043a2abc38a898d128a19dc55b839d20e10ac646c85d30b92272c158882b103a1cec42c82cb128611ec4e042cb8e2a48744a242b185621c544c689af0ade19dc2c942b1935a270433d8a9e84030ac403180df0296163c48b82cb0472080417242b180c6037c0a5887f0b1e245c165823905620824172c9270e2a2492158c8d9004a006410883b9169e0adc5a5414b8472163c01280190562052c2e78213031a10320a5c9170b1e018c06f814b0a3e119c106c2e50e461c344d3414b856208e40f589170b1e21fc06f80250032052c1068213081e170438c892113662504457890711ae087418b83650cfe01c43d7414b81be245c15882390b1e10ac346840d198a359407b8765099a138c2488209081e1c644d588af1312241c4ca89790cf60c84038814a8923249c38c8922856310ac2ee849105621a342068d6528310ac606f85dd122e12442eb823903d6163c106840f0e321c6c4a089a113561a0c23d851d099a1ec44c48995100e40b2106c0250032083410a423984721adc11c89170b1e21fc03180df05621c5416589c7124d0b2e06f851f0d26416433342b1958a163a11cc91710fe018c06f83b9126608e416588d9011e1a6c4e089430dbe249479381f30562281a34dc239126615fc165858f01be245c2e1851d0d3621fc46c83bf077a1c543848945138a40bc4ab835707723c9c0f9890b0562249a165c239122e163c06f851f059616b633c85ad134119e6391872113750b2e06f89170472163c28f8933077219e439089430d8207cc165892505630ac45a746c187720e7c79346798072037c33386a70d8a08dc338908d127a268c4978679120207cc14787368cf3018c33c908d125e0ee400f903920be4d5c326824a8cf32474158864e8ccf199c4d387091345199e390870f13850b2e4808721121108e648b858f00c6037c11c851f0596119c24885dd12021c3c486449180c6119c2c7851f122e037c1dc842505ca350c36042e5937e1c3c4d040c9819230ba165c2390d0e163c28f8933122e018c06f82cb0cce1ba2165c6870d4a0ee411b84670d9622140f98f2706ae253c3878958847324cc48b858f00c6037c1dc82cb128a0c5c34186db0922242c0f98f390cf2) (q (ReplayFast.packedGroup 6 0x1aca080c0df029603244b680b9126e19fc4b4831d0e26258408d903d12920d7c0ae89c900c62294900895d126e0eec2b6851d094a230c0808ea907e203f20aec4cb12be139426b88a512ba04140fe886c8237052c06f89690e26258405c89370cfe03244b6852d0a9a15444af88df025a05744a4835f023622940dc89c9047a208410c423d829625a418e880d207e21b410cc4d712b906e60a58969063a05744a481b91022217c90e41b9829625a4096869d019225b410c8a9482bb052c064838b12d9046e0a580c912da037c4b4871312c215344af855111be04b429680b9126e0c7426d904f12b902e60a5811b05b2052c08d89690ce6037c3898961017206e446140b9829625a406f80c912da14744ae80b91392132c4af815d0cb20e4446f812d09ca2294194904f0a5a1bd20aec9691392132c4af869d11b20b4c35383bf077a08dc81786b912920b3445e85df0b8e258c50389cb0ade0c9c2d48c868173052c28e895d029603244b68063077e0ef41e189630d2e40bc4a480b92142229205cc0df11b2174c50380b9029625a4193869d152a0b6208dc14b00c6037c11e811b12ce1c5c4b084d9099a139c271895d12be22944ad83c308fe04ac4b185d70b82265c47c8965096a0c9410e880f0f1e18ec99c411b80c6173c2ed811b02ba258a11ec14b01be08f44b0871712ce176c4ad814b00c610ac2e789630786257426c852682bb05744ae432f8b9e258c03184e112ba0f0c274895a847b13641d94221937e1c5c4d340c98192052c06f823d0dfa25a4375822112620eb415f8894847b052c4b5892715ba225a110c7050dfe2702064c6eb01be0324110832f09b20cc411e837f128a018c26684e309ce26644be88b307860c6c4d785d70b82242c1ba89b6847b0b4c11e437f81be1bfc110832f09b20cc40318941099a138c273899512f222bc0ac831b0bae170448389b306eb01c41ed84028663263437f8988865f0cbc37f870113410cbe4de870b134908862ed85cf044226bc37580630856006400f8425077625f41e1898d065e17142ee84e1099226944db890b012e180c4cc85550a660f6c6fd42218b9e00e406486eb01be1c04110899d047a139c2e7893f09c625d426c89850032007c01183bb115a048c08285c50bba26a404b890300e229bc6d442218bb6037c38086eb0d3e10ac00c801f084a0eec1108317065e260c27084c9115617744c885550b8a240404b812b133e01c419283db043a2ddc6378dfb10621bc43de432f80720324375823d09ce136449d832f03e60cc2197c4d9099a26042e7832f0663177447e432f9152009400c801f077608b40388213012e372c1ed85c5130d0c5e4b984d912dd0886064833700c60f0c2e2897700c60f0c11042a5851a0eb211ec6a5085a10ac34682370dae0dfc9ac42218c4e357449640c98dd6052c03180df12d6032437f84d912ce257410dc5cf09c6258c0aec3c312b5052e03180df072a052c3758703019205743e584e309b2173c4be898d078626ba0a5c14b138a037c11e85c3072a2704191821b135e08844e484cb133219d434e9329071623b44ab8379059a04b439e80df11b202e42ef8a068443270403183c3131a4d7442b886120464ca4476838b12ae0884262899884431a740968b790433037c1df83bb043216f44e5822107b60a9425b852d2069086e06f8395047a052c46c85c3124e183c4dc864f08e6225a05cc21d0436272c05c82a4847b052c4e280df077e0ef419785d70d1217042e7890b205e26dc18b89bd063e0a5410e89570d42133427382cd06ea2664459812b20761e2c11e84e30c050cbe0a5806301be26bc1978331062d0cbe0a589af00c60cbc4d2833189c625f41e184d913190cbe0a589af00c6176c4be83c3131a13840e588b285eb08741ab8abe82371a2c08d414b81be0efc1dd871b029612442a982f5119617dc18b8fc523a2173c4cf86590da226742ee894f12020d6c18f821d0bb625cc19784e1115601c455f893d02370cc408d82f085eb154c0a5849100c6136417a859309c602e430c84cd071e474499486fb0d721b4429684e70bba17242c783790cce23f44c388a91302194c4a646678786240c4d488ad13262544329c31f043a04ac1ed82cd15cd172647d896f12ea229c4b8894b12ee0c7c10e867d02561a8c23f82cd06ea2b0a2c9c2f501be1c6403181590b910bd606f8719072a0efc1de85d70d12170427385cf0f96262448388af13661334817831f0d4208744ca895308fe04ac166837505ea204425a83db11ad154e0a5849101be018c2c9855309b24ca43e584e30b9e18664bf89b10786263a2a9c0df0e360eec2fb8317125e154c4c885dd01be0c5c480831f04360a3c2e285cf0bb6267c4ce8973065e0f6c2708b5b115620c43c893388b27052c24880df0e36164c18b892f11ca1774480828f01be0c5c2fb83bf077a17142ed899f12e61a8419784e10d1622ac817812900e2253c1668a808b27052c2c9849101be1c6447584e7037e22ba2e4c4e312f1164e0a5849100c6009400c801f0046138c2c988c50b9e2a0c1e184d9118d164e0a5849109c6007c21280cb0b9217742c945c992320284444459389b2018c2c9888b0786173c447459389c6018c2398593056e173c26c8595923e0f0c48d45938032007c42880e08b1f239c1e188e08923) (ReplayFast.packedGroup 6 0x2a9c143868f15e60f0c4c1872113150ac63478aa685570a1c0a5420780720ba2081c2ab0072081c08182b105ca0ba6174814a85cb040c103895b12e612e44bd42b192b625cc4bf870f01bd0aae103895b020625cc2838978840f040c4b9832105620aac1c28feb05ca25e4103831785ee0eba172c039154e1a4434384f485570ac4081897312fe0aac06f870712f60cdc2e2897712fe47ec1cb42ab92fe040c4b982ab12f10ac61728070840f2a9c06f86870e3a25ea081c10312f2081c4bd82b112fe0b4e38280de8563040c4bc82b1040e25ec03880df0e3e256c15c83332089081e081855d040e25fc05c84d9062e25f427382d2840f0ac42e58977020625e406f870d12b6081c1cbc62712590ac61588321817225f2158c2b112f6040c4bc855d00e2139c06f84d9062e0b4c4bf870d12b60cdc6b0862312590b96159891885a7037c453868712f2006455382d3060206bc56489391a16191408287b5197d0ac608186ad0bda040c4bc80df01721c7c382897d12b625fc102c68f070a2a9c08dc2f7035e0a341d7410380e211cc08182b71231040e05c897d12320406308864e814b046c4c5407180e202941028103111601c401c81010d222a9c1d38ded01bd081626c84c2823725ec1e189ac8207122c0318103014a081427382b10235081608180a5040a133417282b109160e9c03180df111e18641e1870912f50b960528101077a0eec362907485630e9c06f8deb00e2040434782e4840b040c2458071014a130c2784103874e029427184cb09ca040c19083231161040e0808103040a1a3c4474205874e01c406f82050e1217444d6420580e200e40808aa70ba226c2083c68f0d2624fa081c0a5020208140818107020a147c44d4103840a029408082b11162040c28f88d085630e9c06f8709072e01c401c810111420ac445a4397814a0404081851f10f1081603880390202081444a839708b62a9a1cbc0df074e1c2444c4205912a1a041d380a502021acc42c903f20c24d141b183970a3e2322038c0df014a01c408088871126154438f8fdb112a21ec27381bf10ed05ce10281728aa3037c038888711261c3444c453585a61a4c33744ef8d4a13ba283c72301bd12e639080de814b029406f44b786823b9a1a4c3bf077218342d740a580e20d2444380a511190e062d6896112d21c744b3434982021a1c1c0888c841b0d24106896088b71a4c44143a780e2221a1c0c071110e0404391870f11260b961728898814b1c8444a407180e20064052433185fe0c2c1d34327864e1c2c38289a2864f24ac4d042e98d0e2a9a155c70b01bd0a1e3488aa684770fcc7004071820201c4290888a8447408c41041f38e0a1c744d3407182020a1c03180df0916226425c888d00e2224c382889509c6046c2e0822280e3122c25c888d096e04041df83b90986225419381f30d1e18342d785d10b7e07ac44488910662087442e878f047601c443b8627066a357444041f3891612e44468063023607cc44086270b8e22420f9c48b0986225425b8677045a0aac1c0845b1fd6220c0f9887705d2412c5ba44c380c6173c271811a8973018c06f87070e16225444985cf0bb6046a25bc48b020221f41438899096e224c06f80630e0a22542f085d7023512de2e980630bbe046a25ac3f307e2376a0f9c87d110607cc44743df877e0ef416983de893318f4248c0bd05d63d8a23fc26f04f63922112c3bf07760892217ce4507e239220a5c14b017225aa064c0b901922712201c53513350f6e0158a9c8597141c16543cf885e4b421a4c55d06910ece34488b886a700bc1a943978cee12521c8c68514210e3ea2e86c286ff0c6c436437d8cd20f3a07cd45d01f10ca634c8d6484431c341104229865208a21bac5a709310cc633b8d50865f089c2bc43198ace512216cc1af185d02e636c80b880df0ffc659401180620042000c00100dd0b3633e92428597199425c42b58066493211ed3f90ae908863188c4e843700ac85b4219887233ea0fec44310e106e6016839682bb05fc66d4101912e02e60dc810102ba086406f80b903fa040444a42198172037c080815d0e2206e406f889303fb0acc30f415d82ba06e61d680b882bb0df405c41018202136405c83370d4a0324031890f07560c041c282370d12138c30c411b911e22241e1888a820302e419b80df0192040408d8220825f0b2c4c141018172032421581010372057409741b9866e411415f85db1111046e1c283aa82030fbc05c83370b9e0324031811b09160f0c080861882370fbc05c83370b9e0324031811b09c2186482282b51235046e05c80c902360fbc2e780390d4a018c1df86590d1618645289018823702e401c86a5121e08da080d045056a247a05cc0c90296018c06f83bf077a25b405c89370202046c4b0871712ce173c2e2832f12c62594452831b03720f0c4ae868b205e17744a488f906be087457241b98296040408d842b12b6057626e8522823704040a580b9126e206c0a5811b099a257c26c895d00c60f0c4b185d7132e23e42738319114a01c4201411b89b2257410d80628203052c064896d077a0eec08d810112be130c18486fa8203052c3e88101029625a406f80c912da02e449b867f11b20c743898961023640f44a4835f02ba272403188df09b625741e189630b7e272c1ed88491016)))) (q (q (ReplayFast.packedGroup 6 0x81c74e84eb1c221b9405e420780e20adc15e93730692081a11dc0711d3e08ec15b8104847708ec07e4237812e135c08086cb01d6023427180df04260e8c4b489371292229433b831d06ba1ecc1bf41b5836a25a449b8949114a19dc1ae834d0f560dfa0dac135151606d438481bf116906d64a189550d0a0b9c3d5834c820b138c2cf4101812e00640118101035e139408e84d7020a04cc0d4c07f197d04160118019023a00e446388bf119e226c31e8105197d04060da80eb011a025c03881ad01be04b42cf810109ca135c0d485df0ba204cc1038611056e213a109c98f13161c244ae4207804a0064109823b02de3a320dac3550856008c58941ad8d4a1a1c11b40eb80e2006456e80aa811b006407581ad01d606d4046846701be23cc4914205877e0ee43f641b581d61a9c362820500e2037c0da838b153208ec103891c84770ab448a42078aca03f20dac0eb003206b628f80aa81d7023435386c5040a025c0388025003203ac2ef85d108f504d608d88bf06b224d208dc36306ae2302075c08d08ce025c20e80eb00e2023442740eb812e0a340d7841d00461a9c3628205050e006406f807105660e042728123046e0a341dd81350a3e159c10381b5207a03ac08d863f21b9046e1b38966811b1a9c21683bf084a023414681af23c5023604b8071085a046c04685d90bbe185c0d686a70fb9081e46788d10e3e230a0d6c2f70606099c12a411b812e046c20e809709be0a1c03f86a70d8a08140d680c9035e0efc1de8691205e01c463a820709ba08cc0b788f711ea227448480a106361aa445d411b812e10ac212811b09a6139482f87eb0aad081e1588613035e01fc63a823311e1046e35386c5040a0064011812302360ac4309807f197e246c4888105113d046e353842d077e109408d807f23c5046e35386c5040a046c0b7861100460064091842d077e10948f282f7060206bc65f80df01fa0ea4170839d126d046e35386c5040a06b421683bf084a03248f14101883a025a064c07f19f1025e05280b9012e03244934097812e029403883bf07761a1c0f98101066e0a541d583ad060e0ae415f85bd0bce2d445a983b28203025c0f980a5085a046c11d86c5040e185c29081008477046c04b823b0a42025a08dc09703e6037c05285cf047a1a1c08d8aa6847b08f406f41f381be02940388add0a4207cc30985cf08ce08f628f820c83e701c456e80a50d0e037c08183d503e62a9c11dc51f014d07ce1d181ae819301c4064814b0566423a0acc15907e20fdc6fd415984763eb208dd095035d040606f80a50d4a040c0a582070d0e081455383b3035e2aac3208158814f037c08180710c3204bc385870f02b22a641ea409781be046c04b8039035e0a5455586410746259a04bc0a50236029c03883bf0776025c19b83ad057e0ae456e83ab07660c1c6a44097820202943438aa70236037c00c801f03e6083427384d9044a234c11e85d7012d08f603887e9109d089608183d502b21c3430c41f38202046c011842b014a1a9434383bf077a19bc3658179014e040c0388025003217742e7821303e6283415b826883e7009400c821300460eec07e83f107ee3ca46f28ef1244a22ec0bf8ea88237046c06f842b035e0a5403f937f19ba0e8c461818101f9046e0528b5102030294064814b070a4daa053c0a50032008c053840d0652047a053c0a5085613841a740a5820201c406f80a50b3e4cbc08080a501be167c1dd850d04790296052810101921a3c05383491ae60404064811b0a3e029434787e9069104b646a88d10e12230a08dc0a7014a0404064868f0692037c0388201057e35ca053c07108e6193408080df075a0802052c101014e029409640a7814e046a0b9c327138607cc4df412d8402037a052c0a50a3604b2083c107134e100c4774107820e239429988e2820f14e42a08990814b037c08381010c3202940818709014e0f52096c1010191046e2f682250bc5041e05281030202186416981588203041c080811b0bda01c40a5812d070a0ae41d7412d82960ccc2f6411b825a146c06f811b020e040408181590e3e0292096c11b072a04041c080de82371a9c3628205020e0404081811b025a24fc1e1893b0a3605cc06f4205877e0ef429a417392821c7449e411b820e02944b48287070a046a096c6c5020e0404081812d050e05641ea838501be1c7409792db148613c2096c31d035e0a3418082f70202037c1d7812c820f040408382b105ee0c040d7828d02e608141d48966840b041c1588b4d035d05ce0b982050e3e037a102c205020205cc08382b10d4e1b141ef8937063a037c096c3010d8a0e0437c8fdb0a9a14b446f895f025a413c28d895c840b08140834295835e0a34180831682e7041c15881af051a0c0417b8101137605cc1d7896882e71a3c1df83b9052a24240b98924820f0aac0a541018202041c01c82b1055701c456e80b9124d041e08080b900e22b74493807102022b7401c8103050e1652080c039020601c4155847302962a9c14382b1014a0f54083891b056e0402083c10306420c8c33883c3020e1acc42c903f07220b92190c693072e0f0c190893a872f041c190c36305cb147c17242e9a57240449cf42e5918e0f0c46642ab80720aac158814a85570b94081803912c60f0c155895c85cb00e408180df0b86) (q (ReplayFast.packedGroup 6 0xc842b2831702190c8620887430ff2118c5298316863b14b4143883b25aa159418bc63d008d009622b9269004a0c5c942829f063a15841838320863b01e471e4317804a49a418b831d064638dc8528dc886470ccc194850b03160c8c1f892d50fee1ff43ea87a7102a0c9c1d6808d06490cce71990a51b890ca672090a51ba50c9631e83a30dda1c9436c85290a4e122c25184d726220bcc5708e8d06d22f5a18ec31d1e363b5479b93af1e4d0c7619183b725aa1ff43fa87a7063a3c8429b8ed0863b0c9418e8ede864f3d34192c26f25110c5e191843507ea0c1c18b43238aca15847a643179e763cdc58586ed0ffa211478d863d27c90c1e02983f5086a00bc96a807102a61fdc3fa81450faa1f7c57d83c710520f82012d26900fe115c1838265250a192414f83170aca0094190c0791b190c5e03c8e40853f01e471b402587ea10d496a8025053e1a942ea85850596185a183c5670a0a4204934830703162c9458990ab0c22182c10084531c1e38cc71a8e410c7a06142b28b04860f0eb41838ed11c66011c17b84530aca0e7c1a08201251e2fba183c52d00fe0c1c18b831d0c8a0e8c2b28a31064238dc0668dc886430fc49878c030fee10747fd85031b8d0c5e7108db3199e4fda183c3f5060e0c742b28a53062e1fdc7938ffb0a050c7664180a2863718f49d94317805e0fd421a845d02a61fdc0a28ffb0a063a32183ced51cf618f4019812a86030cac176424f8062093a114c2290e4d0bde014814e85df38dca2e8f1a85cf3cdc2bd8e3c85cb38842bd8ed485ab38fc2bd8f3885a7064c8d342bf87461b8a15ec00d0efd0ae6070917885674fb462c42b181da144c10242ad828a1f32155c85504e22b02154d0830382375212bc01504ad0a7e3fc874300a600bc8f487f70fea1f543ef83c722aa0f8a149c14516f90a1e017805307e210d43fb87f50ff21f543ef874315f60f1c9738f912476163491e4277a8661cfa139c2e1000509a61cd8cd284ab3954529424f876e2a1407393ab0ed60f74397423d87360b846868a1c8477159402342378f4e504a115c14506a5006600c8606844f00645234225803228f2111c0190879087600c91ac8213006408441ff803207fa109c01923d9083600c90b4840f0064364420580324942022c0190089080600c8430804f006401341fd80b23e3a0fbc01903ee02fc85941f98c7a4fb498741f38ee215620d7c43b035d03ce0c580f324f906fe1f881bda3863e149b0419f8c8615f20b5c34109fa06848ff874d0ed23fec2da816a80ab09c42818733200a3fec3a987b90f3e210466f929f23fe140414d91650c5a067c02a839d10dd06ee02c8624836b099c87a41af90aa3e1452041ad8682039c8a3417b8daa0d52061c26b018505ce1708a2482df1e645c3876d238d05a68a993751481052e137863d22ee28e43fb90911ff643ec85d413b8f1222da09bc1830ff504d60208265247e04b690c824716e2168c108840d025904ce21a83f525e2407c987854b074215bc34087f9043a1d0c925832506a504c691f84ad031a0dcc8b640fb81f607f4920412f8c7a1eda096c32f0bc904ae21a83f5261e4bc480f854b0fea1fe4340856f0fbe1d0c2c8938906a6208c09582228253077484887811ff617fc31081f88247518422f411d8c7a043208dc27704e604a47f041138afe0b5a086c26f213d041e137816922b104161aa8aba82072cac59883c3165903ae0de81c3037e06ec52f40a7831a48fc28580a681bf3d8405cc0bd1c95029e00c80ed007e43cc0ba8513036e285c098813b23fa0bbc08e40a5896a3d9c1fb8dd8812f18dc50240038226000c086408d8032062428580ed1626144c859900f007e4944293859b0a9e285c8fa81b680c70064113822b004d007e1fa8cba8033018c00c801f029501c621a92d51a6e0f8a012c435026e1172011c02f1bc1007e0388add0172249c00cc019003e105c052401f80e2007c54c829f0031007e04680df08ce007c00c8071085615b410684170bba173c04b802501a2029c29284e1099210ac0118179084a15540d88107010e04d420788c2814f148405340258032105c2158025081a11340f99042812f0064046846701be105c081820d0b9e04bc27085210235023600c8071011a11bc05286a50fba0064038808d08de029426c80df08e60bdc1808303035e0a34a1d83af1a1608942eb86130525023600c842508e9006604b808d01d6006408280de803f0b5436581ac803301c400f8a990031007e997807080330a941d681af00e203ac046809707de10ac0128019003e109401182a9056632f406f81730d4a1a1c19b84d109ba13a420e85d524da15546838211089a05ec0658107025a373c71e81231db649c4749412d83d6081498f816e823f06140c08e848237232c45581c512c1041610685db040103ae075809709ae139400c8023020a1b1c28f811e820b037c075809709c60414127808d00e20cac2cf85d1056e18442e38470820b03ac011851f012e139400c84d7023e416c046802501be138c2cf94730ba2177c10840eb8a3e03aa080c63517d503ae04b84e5011a03ac08081050d96135c46388bf1186226c342811b06fe40fc42c84e311a204b4950410581be08dc04b80230032047426b813302021b2c35c865901d6157404683bb047604142718213036a) (ReplayFast.packedGroup 6 0x3fec9c142b381b24b8a14fcdf31bc636e414f831c85533a6c77187c91ec10a7e2b092ff047b43fc32b42358546021a0ddc5671a6a063c9ff8faa82271da454240c1805e04aa049c4ad01250176060811300ba49ec02c86351a7a49a479b90811d1e2fac6e482a91e36036494e92e31daa116417b405d8c6a0a7c159805d024649a421a83b708ae0c94018814d006e06ec2dd823d1c8a0364128841d012a39440258234847b01fc22b80791a224fdc7b041bb806e06ec7228e2701b2299a0ddc079214a3b8a0a6c31d00f2364a091c4a50127063431a8435076e1e342ae82cb08c1017631a843500ba010c90d84a107ae0fbc2bf812280bb0a7c159831b0c6a10d41db807f064a01742dd805d01ce05fc0ab8093051a05a2049c28d0bea4fc4018828d0c6a37cc049848b037609bc3cb900505761d7441983d10221024e7988de30db20b841cd93d680bb0a3431a805d012605349f68b84829b142c0c58e610ace149c36c8e590bf9024e0c5863525564f646f98b850fee3fec0dd405d9c4e36e466b80cd006e016c20e8093029a0e64777823d00b90c9621a83b700fe369c65c8e15214a107473f93c1276e3ada18dc4a5031a18d421a83b70f1a157497f82cb8fee424416542b38c6a115c159883b17d61fdc1918079063649a470a4323864249a474d43218c6a20ec3fb831ba1221294165d0af09ee463214fc5f5086a0edc03f845724d238dc678829f1e360b2c6e4940f214a10741728e8f278216ec79b42cb8c6a10d41db900317d61fd474784a52102351c79b93851da90ace0168bd2822703041f881bd07e217d421a83b708ae18d49b093190fee1fd484887690faa044c18d8e0f2622122c8338e21150a484471e4113894a403c8408d47145638f49c28e208183030408982b300b2189416542d7a4d23ae2165d2691e710ace06080590c4a06bc1f880591ab23d2c79190811d2a04cc6e880d9253a3b7400e8277a38609ec1a09416826700cc0d783f100b248ec13b813282e709ec9d94113818205cc08941bba2a60c72089c1bb24d2044c6e492851e360aa631e88551e4e08dc3a9411380b210d403f83f11ab20aa413292850c9248fc6d08dcf1ba600cc04c82cb0c72044c97842a987e201646ac81af1e4237140238567083a15940cec3ad049e300a0b9c0c103760fd402c807f08ae49a40b9819d04ca48fc79d83211d1d06760368059015a3c6c0708855201e1d3c0ce8e8e82e70fd402c8307005e35642b282a90afe06bc09980470c62099416b861d1e9a1b9c16540c18032115c15980c1064a01e40fc863d06460b0c81880cd281e023c75c841d220600745c6817283f349a47b14153831a0fea060c3f108ae0acc0a9831b1b3610740fc8e4d01b24adc0608399003a1f9470e415387e20edc19381531c3a12948408d471cea1cac717432788ae0c6a192d2691cc50c8e93484571ec612640864153806a0fc4029923b028a1d040a9807d0faa157457d848b139e00740dc8e2e863701e405e42b39c7e49a403c80bd1e710a1e13787c2828715840a1424f84d2011c1cf814e82d339141258e510636389a00fc0f308a6141400f40f38a0a114c10040718c16127a012c0430b4246dc863401f8b42431c8b984a70a3a42f200cc0250032115c00f928500e203cc03c92691b2503ce132923f08ae0fd4029807901e648ec3a187f91616475c73240f3a3ae3852038c265247e4a1421a807f08ae0fc401a807100f236646ce8c531b12158496286390dda19242bf8a910a8e496c2c2848b01e6362a038c45700f201c407dc5650ac239da038c053006a0fc421a83b725aa054c03887f70fea1fe414381450d4216cc3ea87df0e864b146428afb25ce16340ee80fa803f006400f8169049e15942b08fa920623822127c4350566011c18e90311c8a3d841d68b4f281e4294066841d03ba28bc74d824f1dc50c769348dd6862f00c411a4255a162440a0b4c43504aa15940b4804684ab006400f92d50fee3fec1d6825506450b0611693f484ab00d41f892d50fee1f541e387fd102a21147fd878108ae18e48a9814f073e095420e8a2f019a392c22a86ed231a302c27b81d1040109566ee86ed03ba107c89187270e4a4b1c200835f03e908a636c93bc803f007c2b2811d008d007e1fa8053003e011c208863d17b9007e1fa8053003e2c2c11487f70ed2475c0a783171ec20234a168ee284530954208401f803e10d42b28561008e0a1c520401f805a0fd421a815325aa05143fb87fd0fea1fe414387d5102a1f7c3a192c515f64b9c00f858d092a053c0239061073e1bb431c88590451006603f908100320264179831d250a099404c90810596114c6ce8d911b1218e432482c0863b02642b3807f075a0c741658453050a49a41258e65169e15945df40998dce026218ec07f07e20c742b293ef008d0c7601a83f10ace4b543fb8ffb16b21f541e2848b1e62273c36c86e70596114c18e8323a2a6011a18ed153029e388c1cf910e8597159c28290bd04020ad616591f8803300641328567210214b422b82b500f2475c73285650c7219245d042b5805a014c1fa8435076e115c143845d0aca028c03c8e1f05c206140a28235056a120c718401980a60fd4036908108ae0c7418b8505233a128479886130032402c22980e0862f0c5c0238e9b064348ec72a8b0a862f))) (q (ReplayFast.packedGroup 6 0xc740a28bc10e7e1d143ef90d725ce12c40dd40b980a602e45e087430ff245da05cc08b0171056e03683d9051a115c80980e1015a04ba0a1c28d0286056c099801f206237020adc133028608246e08f01071e056a104c0412026099c0fe80cd0412389412685a30c7a084471881d9104d082602c81af090e15947814143828604cc146801f206207961e082c282cf0e6c887414382660104146845703ca059c05e801d1bea0e6c1a0814300b603341268fa701222e1c42d8feb213228a20b3c167202507f61ec80c083cb04cc0f28c830039079622b828d202603841ec808b04ce01040dfc24d0b46107400b81e50356304c2068b9b0911059e1ec80cd0181056e0d78e2e82a30f0404582d6826300c458382e1068204543d04127886a07f2092c0f91b210486321812681df17d40458457017a39f45368e0c81731ac470e40938306039c0ee83410e5e1dac88b408ba79e022c1f783f107ea0f6402e8093086a48fc13090a9031a1294840829f02a204840a94093831a48148548df5049a054a045d3cf01160c840c683d9024a022c049807f01de056c6908f63215245b409984ab026216748a584e510c9024e0368208811703bc8078093281e036405c808b22163912045c0b9201e024c06c83d901de0174045814f021309dc77140b9a01e024c06c940f01de056c21a8457076e053c0848e23068206040b39081017104260df810881270424077820901260f640c681251bad08260ad818d201e115c1ec884f024b1fa402e410981de056c8078109024a442c6ef8dc1019e007413b8d9a824b37d406c8f62821303bc0ad900f1456042406c8e4d00b235648408f748213056c8078a2b1b3601646ac941081df4f3c11a80ef0c86400c3fb909104f103be084828d02b648fc0c6803f00fe04cc00e839b050642a4256916d095604c42ce8209024a1394077852b22be08945448ce70662507a141c01d1e02050c8408fa6846b10d411a86430506117a045c08b201d0a0e3fb90910c8609e621a83b70f7613dc25290ae846b056c0848235201e04cc13c940f0116398a13cc01d1b82050ca08423594da02b4084828d02b6403c22b88550e9a1da47fd80e1003a08d48858f00846b064c1a081812705022e854808b026104260ad900f1456063411a850b014e03b607690b302122c4c2a78526846b08d40ad8435076e09e41418643261e1fdc8488ffb0f7613dc857848b2836407a141d00f145600747178143210239d213cc8550e9e3f643f187f5266a4b54258855d083a12940a884ec846b056c807828d08ae213a0adc18d026b4814099c3d900b904ae11a8e3c82030eb41278a2e818349a406040cb88a64a42012c053005605141a48bc0803f12ac2d3804122da01fc22b837d04ce0ca418882ff06160c3c87a8025003e0bc414181b308524b5c06540c1808204ac13092e10fd248fc87a817d0266030408081bf0c6a0cdc19c82a88203098491f92e1026a364c0808e14826b4b841ac87e902fa010413090f5247e10d409a8d8b1b22362431a936100660d0497887f7022a15fc16d8ad2826b04040178435076e32246428e131c1a18d4584854b203e09e42d982cc8183007409a815b07ea030475c92711e01056e6e08daf23860d040c980e718e1030602c83f11ab207ac18380c10aca50cc39f94511d9d04d60f58d9b1cc6510418341338c9204d2095c04103d6115c09580ad01c2403c8098a6702b604cc0df82eb066504ce7b18ddf02663a8a0adc0ad0532190c0ad824b066e4ecc1544299815a0a140d7824b011e18f450a412b808207ac22b812f053203848078a670256363c72681011c2104ae1ac834d02550d661f883f51b250d36321814b064736445f58e128257366c7318e2f003a00bc9d7863d02550a66091814d08ae02f4248883b1bad053622b80bd086a053497f8643200615742b08df31bc609bc1cd87c527661e7c6dc87f1277e0a620a6c457017a00746fa814d04de014c24c87a327661d0c7808bc1279e0b5a091c7fd0f4e048a0fcc64f075a3012091c12303f10c766fa8eb91e021f247d341f988ae02f40fc8491063a2fac191412388ae02f40a6864302460e6c297412382460aa20a6c01d07360532154cea717d6378a0a6c45709321f12097c45720260384020826721ea48fc2fa807f059604bc1a6856125aa0d64154814c86b3158496a83590c7a118a1acc45707ea287c9d78db8869f084400b81e503ce10342de85e90bca0fbc2f9434d83d6021c1a68ddd0552011c2b28306869b10d4520863d28463bfa097c267049e48141d6817d008243d491f85f503d61ff43fc87ff0f4e1d0c3be8363045a04bc2b081d3032e0d641a68b8f160e147c3188aa2825f093c0f5812f069d0d8e3ff877d0ff21d0c3fe87a70b46099c127920502fa010487a923f0bea07ac108801703ca079c20685bd0bca18c41a7856103a6065c1ac835d069b36d41a68e7c86bb18c4a0943599dde0c1c6db434f8ff21d0c3fe87a7069e014c0608bc11d6d0d3e3e28ddc8597114c165434d80a62f021a4c75b24550cde6dc8beb1cfd0cce74d8beb1bad0ca620a85a70082404c13380e1241619245cf8b71048e416c36381e528790c9ea098e24864b00bc9624237846e1ff2087c005021d0c6e245800285ef0b845f442cb8ace141485e8201056b026415a42bb8ed2) (q (ReplayFast.packedGroup 6 0x1be224806e8487275c12142ff8c76209a17bc30d0c350bd6223927e85230a4450542f19ece157c7b442df873a0b0a16ccb4905b22ff460342d9986a30cc37e8c3085af066ca1c42cd859a39840c98efe859b066c0cb8e2680d301a4951831285872fc45ef835f18450ae65788aef0dfa2bb2154caf7287e2b8214fc6ab271904be0978046853328dc513835b06ca286a141cc17188a310c3848c1484f312f42ad4221996a11e462482210e2230a20ffc1ff0d8e187213bc9f301422aca12ad09d016508ee810931b285908e636a8350846b3da474e8f5b1dc908960328bbd09960fb2000c7870eba000210fc14f05c23842108c9fd13fe0d5c500420f8fc20312104d26507d907f617081f9830a2b320f4c5650c8a46120f2c5650ac23ed20dfc19b234d06f618b8e28837710ec2af8fc1263906be21b843b1cd106560a58ad6832315fc1e44169a00e409c930415b8ac6455a035c06b05b105360508a2882970bcc34c86e70a51050e12783ad026b2c4405089ec82671234247883e822b04547fc41278abe37da091c361150d018e03185bc82130eb451a40e589f61eea061c0151441030637a81d10a12080205cc015162502be71e945d1b9d022ea35801c80bb00647d44025a3764e2200cc63f28dd00161ec814b0116115c1ec801907de0fd41f880050182375c74d805d049a053c0c29103085e00947b19205008e093c0c5824b0aca02bc771402580320304002845707de0fd41f88dd707b201741269103085e053c0128019000a0fc4060845707de0fd46eb83d900ba0934881842f00b218d469e8f610ace2c9436c91c3212642ea012c18b0211001600c83f107de022c1ec80c10286017400280c3004a062c05c4025a5560092061c00507b2050c02e808b10aa1d4c7ec87a70fea18f401b824d2826007413385a3014615941a74025a40a0a14125808f010618f4565400580320f640a1805d01820fc41f78435000a02e40c58024817350140b44025a55602e2002c02500320fc4060864300b202b41fa808b086a05f40c5824b10aa0aac3a687531d4e3bbc03e8ffb0f4e21140f48315024e3fbc9cd8e4301ce0a6c8b2800505ea510a012c64300b202b400c80c107e210d4125802501661d4c3d391271a5618ac42a90bb0e9a1b649f3918c8183039400c40b99ca2190c73285650dbe08e2012c55d0629007e17982f68033022c21a845707b2007c0c580b90032050c8528e11004a391406080ef240a0172060d3610c6a030a00cc0b9003e062c1ec80c10bea481400c40c181820f64091801d073609bc31e8aa08247115c3218269083a07e2060c025003e062c22b8133240a16ac07081230299009600f813307b2009485280c0804b40c401240b9803e062c09a80b8825f157c7b040b9837a007c0c5813301720164285808b025e3a8c20a8f631ab23dd40ad91c50fa5056e92b9310825f04cc0de801d003e062c05c80ad01160e6c1428415025e06141368151875a2b1a097c1af1d710456568875281871fdc019901f212228fa05cc0ad003e062c22b813301c216aa012c01f0316115c15c401f8116007c01280c3026602e40b092e101b238346c58beb0c7e38c205cc0b9003e030c01285f50116115c73e8e23017a3b8c31a8beb206236d2061c1bd004b04cc1ec802500da0302012c15b0172007c7758db50266404c0668e232386011c7ec87f51615007e00f813300da07f200fc15b026602e40a7801f025e05fc0128435076e07f49da83410a0213fc08a80cd26c21fdc3fa8d27018648da08ac34102fe325c64993610fee1fd48488ffb1a4e48dc85d906d04ba06540c8821f0dc215c40028655022a0b7c3de412f804a007c2fa80b90116115c6d18e11017a40c474d4025837a007e1ec805d008204bc00f886902c203648ad81510376366c01285a7232d06ee93881e4803f04bc1ec805d008202e4045801f1d4610542d381e507ae122c012412f87b20174097816101b203020adc3d9029701740b080d902870f64060805c825f0f6402e80410172022c22b814301de099c0df814307b204bc02e41438172053c0458c570e9a1da40c98181267e3a6c11d84ea81df2dbc72640b9a4d210d405c864308be1fd47ec87fd0f4e1fdc5ac8ffb212204cc0a1806d029602e4321814317d60a3404580ee82970104321828d0116315c107839b153606040dd4143826610d405c864308be1fd47ec87fd0f4e1fdc5ac8ffb212217d422b814302b6052c777857b14da38920adc211017210d4321845f0fee42447fd8b590ffa1e9c3fa8fd90266050c3ea876900fe115c5428c5702b6021c1048ab108a634bc9f942098c864af4728415b886a02e4321845f0fea3f643fb821102fe42447fd8b590ffa1e9c09981430faa0e6c54d9127045a0824146824b008200cc0ad83c6842302e4146808b042203be0778e7e842302e421a864308be1fdc8488ffb16b21ff43d387f51fb204cc0a1808b08ae315c0a58e1315623a9a104c41d04a9052e05c83d90295050e32185f5051a022c22b8143041236e46db80bd224e09b46c542098c860a34045817f18ae0824107c5f508ae0aa405e832284130104321839b153606ee11685fb02b70d042bf825d041e0daa0a1cd9f1b4e315c05e8d88817349a4099814302b602e40a1813302b6014c036828d011610d422b80bd1d72) (ReplayFast.packedGroup 6 0x29c71b8b851c2a1fdc0a2909100fa419c728848b030a09ca0f6c6351c4e090c73082cd036215843e484fd1c2a27dc807923f056e23a200cc04d0c6a00640c587e9069e02160c5850b05a2113c25e856704fe483c85e81ed0109006631a804d0876090c166916b1fb21fd49b08d3d003207c21a7cd3d069d0e9e70a8e37074e142c0c58e371c2a39440a58220874f389c0738e5128d60e8667b876086b300fc0c6803d0fd20d647314397894212746ba85a4872b064c692416588a205921c8c56721450e3e8c88f9e81af039c0c182e101ad0e361c38238870b011c1c0c2190c720aba1bfc6ed008d0dee7b1837b1ec10df6125875686f734f41b9c4570c6218fc0a1436b88ae18c431c814286cf09ec8ac41db8336076a0ddc639037508e61a886d304710d8e3128f4a86c30edc18b435f88ae047c05142c3869a0b0a1accb7b1e710d3e7308b7b1e6d0d362288065098212f410743499cc6481471b4345a4c6424c66f433f96ce2b1c0508a0a849318dc15540918076092404841a18306068407392ef103e491a19cd17b1cd90a7e2af829e86231bb41884337800a3e72191c55f25fd02de3a680b6862b1b645514121806a0c52077cf710ac203bc0908f62847b338c29341438212011a090c19b1ae1042693481211f5649a409081430c8604241918f030146158411e8b848647050c321812124d2062c1d6826901462bac0c28abc83bf39440c08e26828f3dec0c08efa828704849348fa4828300bc4164121824202f473c81411aee0422090c1410212051c0a1812083b7065c6c541218c8610dc05e83b51b3a00bc1fb812108be407c27e87f7091638c48489066828f050432180bd0212050c5c280050ffa39b43d383ad0146093c51a8b07172608b4050940b15d6061470f414382821d2c0844141817a0424739819b01fa0eb41278141049e0eb407e8e730316029c764818504da2b1c16b8aa8828306c4788814306450446073817f0b160b843bf946b06d6076c0ef814702820d1419f81110e610cce1268928862b162c53892b88137026c95c43139c8620cc004940c861747047c28c5885bf0c5472e412d876a04b48e042d7a0fa0e3493c42bda31209b43a680b48017002c43a853f19bd0a9e0a2815c844306144f04203873609b408a912700120a9a0f8cfa907ee3822084c109008d074e0028f6882133efc7dd86430406074c0f880e1010e0e6c08441f18c86017c11084391cee09c47a6824d200e021c0f891270b624e5a110d2690442067c7d44221a10a3982102c2bd28d5080e7dd80051f6907f6138848483e310248f884d50bd5074e05e92691f5103c601b80f0832b18dc086417799be04b63aa8252800300b4000411fa3ae024e049811f02ee3dbc31d83a3010e0eb4096818b240a2bac04681851d8904b6786808704de0d040964177823e024c04383ad049e18e40bb818b279e481457581851d420c2c74941778aca18e4049808702ee08dc62c4177823e159431c8313049e0eb404980871dd23d840c0834115d607445f8851f0a32392c1c5928f0c2a088410084e30bae11446029103014904b65f8846d1789047e0498265247e047c7628087073e0614096850b03161fa405490ab203a052c7a280cf142e0b840bb8acc825b021c0c292851c020514786812d039a063c0c98e6f00f2033c4358fac825b1dd43b9807d1fb206e466c8f4525c239ba08fc265012604b408f850b031602a4855901d019e285c0438177073e18e45c9411f84ca48fc9428087073e047c2b2800504321ffc3be81d703a6063c0f88dbf1bf6064c0ca8d9883e305147428ebf1476386c0cac0cf10d504b62b28265247e4a140498df31d6e18e40a28087073e06140eb877500fa04b479b81b905c23bfc285818b0329069601781a483a315940c981f1043106961fb92f08127024c10180fd075a093c16b850b0316481405f808d02961bb40e88f1f03fa3a7a05fc18b0a162ba405490ab01c240740d280bf04090b5e12780fd0ac60b5c376844303a23b9c25b8181032e50bc15d881685af158c1f4923f0dda110c612863b1dce151c74f41d18c76309437d903d03a20b7a101c563012603f41cf8265247e1bb422182d700f2033c94180a90026062c1018ebd0a8e3c1216bc26507d20b5c0c590ab203a285c9368b9885af0b5c0d883e9162d0ca625885b107d50b260cd90092462056a161c405180104b613280410259024e0498645086e2e143fe88450dda4f92049c63901261bb40a783ad049e309437d903d03a2417c1f482f90c2a0f34161420388a221ac1078729027a080c16485cd18010b0e1cf82c2864b2ba407040938dda18e41328092864706045544321828a45c218ec39f22010c4e1d6824f18290c3e23082af88a2019437684370abe1fd418782af0fde09ac2d8913525fa0fb216fd05f05f219b416f431184de0a42083c63b0886041a187c639252d0c360028f5c81270fa45d2400185c213f404983410306445c3b780010ed50c2e0ee82fe822300d417080e702660442148c29122a50b7616e91c0853f4a5c230429197fe18b2141cc1705060a44390870f18950a461418c17184a1c1c6104069880a0a7c034428f8f3a0a3c1bd8290851f28d41478a14847308e4100430387ee0c92121c40504850bde18182f6844b114411241af886a06ba183c4ef14a1))))) (q (q (q (ReplayFast.packedGroup 6 0x11c049845101820fdc01784390c62407c24583ad031a48fc6a3822710e610141aa85c5022e1bb41d6814f1dd2093ca0f405188ae0014009801907ee0144070900f2026053c12180991c8e3a7478e82f324e206141708ee50316276a028c45700d60b2a011c18d00e248fa00fc457087610dc06f4013803200bc1fb845700d6008c06792e1201e007c0288265250602a4009817d03160014165880303ca27943fb87ff0faa1df41e3857f284a0314107818f21321ca417e81cf05da05141088ea880a30064011801f019e403c1fb8051000a0794045801d1f6e3ecc7608185073e0db4810408b819e4b84807802f07ee10e431a808b203e142c0c58a670916005493e40b98a16062c53380b90a4d022e00283f7076a10e404593611e7e4e7476b4051803e033c80792e101e6114c1fc928f0ace0144045c00507ee4c6400e827f1d8101460028f431dae1de4794404f830a056a011c01907ee0504011804f04ca48fc02880410fd243d40be832f028a022c81085610f921ffc712877d191a38c2045c087063a39da028c265247e00bc1fb805120421fdc3fc807d0faa1d0c1e2848b011605143e4923b000e03940c5924f2156145ca2240e59c4251ac712408b88ae0f040f88e1e80a3115c1e08649012639da027c0230282006401783f7000a013c130812b060640843fb87f900fa1f543a183c509161a0402880e9028a1f2491d808b00f5014609580a70546007411d8e2e809f00640a08023000a00bc1fb83b5247e0cb402087e921ea05f41978145061210dc18190210ac21f243fb87f90ffe38bc6478c8b0faa03943a1877d0b020f1491d807b03ae073c0998051009e0c7c1bc873086130fdc73480871c5a0d042028a7b17060ec418482f902a90cbe1fb8e1b1c2608ec706432da47e001401783f7065a0514197830320421f243fb87f900fa1f543a183c5247601ec24586810117001c028808a865f39d46808e3c81170cbc2c5808a865f00a47108e39156e06140c589cf080a296c57a432d9c3a386c1968e0e85470ed49b093190fea14dc710412b825639d2074c2a31c39008e0a0801907ee01340118265247e356419780e900823b3487a856514763a12197c04d07ee3564132802f028a49c45328565065e3c52074cb7b1d25008e026814100320fdc6ac802304c2046c1b14023809a0fdc6ac923f01d2010487a8359028a49c40118f130c7e3c521acc04d07ee356408d8eca81d301341fb8d59005e0d640a2945124e229943a0855d0faa0f1424589cf1e2603a476d4359809a0fdc6ac8ecb01d23a4a197c50b031643d400a81751626063c293855d1ae105060a0832f04ca48fc00282431c2e394c0a281851cda0c762b2831d04310cbe0a0801907ee0cbc1308005048604bc735432f8282006491f83f70872090c0028e6b1c2e18d49b09319028a06943fb87f91c72091c2bf807d0e861fa400b932502fa0b6c003821a828300640a08265247e159c121832f0a0a062c8558b1316490cbe00283f7065e05149388a4b00450cbe0028e811d86159451d414182820062149cf29039a3b5a0a0c005005e0fdc08d824321020a4c760413989fa4ba208dc63508720fdc9b087fd108a357c3fa8fd9263201340a080230e6a3d5408d916a80d304e443581b305fa01a210ec06510d60d3410783e707da0cbc10e432d8b160c0a104c06508a221ac107813d04120872151ce0f0546384a097ce390546394a074c43b07ee162c3cd8dd50fa61f5c7ec87f92759006600c80e91bae010c002926b1bb103a69348019061a006493480e9025d0c3e0be824f03ad04be00c926908ae0c341878f63025e34fc78d430f9c8a013422b82eb061e0e44375837c861f17d4722804d06f504be5bd8e4481d310e49498f61008e04bc31c830e8033115c00c9269065a033c9708dc901d237cc8078da71bc651a46dc83f900f211446f740e99bc6403c6d382e103ba114c1fc81851b720d0407380e904b90cb600c926908ae0cb41ac8df50c92024c6fb43599b2637cc1a7c19b10490cb69348019000a090c6f742d1800a37ba166c04b1de50b0e0028dfc84bf064c607415f84f618d421d93611eaa1fdc3fa80091ff63f64267825f02be02d215bc04d039b06040c9832d1de5006600c81cd24d2033c80792e1000a3dec7598f33028a061417082731df6062c36e427f9e1209ce1d081b8839b006400fc0cf08a20fe41614019803249a400f80051cb9007e22b8005039a3e741ac8eb304e60fbc90c86491f3e3ccc2b2863901263dec2b38099003d09ce0a2802b16f90736002804d087618d469e8f9b039a3bec0c587e903db189479941cda1023acc0a2819324de05fc073874d0ea201f43b490d70436058c0e683571ef5006622b806b0b3200641ac81ed031602143f482731cc6385413290ab028a407450b9313074d09ce042845704e6051442687511fb2435c3fa827f033615840e78185043202147d5864906bd09fe7d3864901263ea2139c04d1d6e3aec31c8d3c83e3192404941ed86b2090c16681ed1c2a389c3e48e6083db10e48b5874d0e9e1d4403e87690e86206413981ed28a249140f8427384e63cdc76a87c91d1d09ce0f68145009a09cc2b087c913ce061477742739dfe06e404341f19e022a147d341ed9d6e39fc2118eba8033166400c863503da062c04287e91cc2) (q (ReplayFast.packedGroup 6 0x10142d88c01273621047fd80e52802009a054c0f90026046c71b80190c7a28142d880a9080a438a08dc013023a006207cc013003210e443985b10c7a04349cd88470f52504c79340e5a47e43d407a40a98c7a10e471b8f371e76157c16e4085811e0a3422b8fa7055e042203dc28d08ae023c7d3855f021101560c5850b0512299a01ec28d08ae18c43228108802702a422b8439007a0a3431e80bd00f6213c0428271201e004c0c58a67002a40740c78a17050a469c98989d9038a2732009c03d010a09c414680a908ae02f4427807b0c7a004c21c83b503620a1402a81db13d1021622b803d051a02a4427807b01f202f431e801308720ed46cc8b85201e1fdc07290911b164e7c0c585ab1b1901ee07c80a908ae00f4146801300fe213c002807b0236062c53385ab002a40740c78345010a372a08dc03d00f609c4002863d0026090c6dd819319be1d4c1408de480f7115c01e828d015202f4002801300f5045e32890e3009616c494f927503f903e60548457007a0a3405e80131b3603e46bb8e0681f3004c0548005048637f203dc2431b29004e21c80a908ae0fdc017801322ee0a3431e87f7203e4244245884f00f6419c22b8013051a02a442780bd00f60fdc01784390c7a407c24591770ffa1e9c3fb90910fea2a341da85fd0db20c9c29b8f3101a7504c043407b87ee45dc3ff877d0ff21d0c22b828d017a00145468e6b201e38740a2807b048608cc73a8e3f0ac20c3c2d540a9800a03e4054803d1bca0a34069850b031602349028da91b96052c1708dff073a0eb40fc40d38152001407c8dbb007a18f400293c6811b062c902808c815303e422b803d051a02a4070901301a6142c0c580b914ce157400a8c5902f21fdc08b833b1ff6448a069c457007a0a3405480e1202603e431e80d31b8e36dc12f8d9081a7508c6c5811b024a36ca054c4510cc200f4146807f08ae02a428580bf0402182c2f785f11fba4ef2054c03d087203e41da80d3240a0634054826f025604e42dd8da4825700f431e811b0f4e4e8a054c03d0c7a09bc09593b3015104ae07c81651b7d034e07c803d0c7a09bc0698db32766371a069c63d0872034c8a985b10e662ef43fe92de824b47bc3d0405598f2021c63e80551b7d046ea098db6822f494c6c640f987ee004c8bb87fd108a18f421c81a5005e407c3fb83b50bea3fec8a982ce8153059404340518aca43f201ec051002600641e08005007a062c3f480f91bca372c04680e91b5237f42c580a881f3014401e8013003203140c587e9078203a412180f9022e36341a78dce822f162c08b40a9815204ec3c386d90fb61afc9de41178c6a41b457e88331b320416802917481f337446cd8cc71c0d03be8ba906f015103a60c587e90a16099485581751626468c1c483510472196433193711afe4d42062c0cf08a20fe2054c58b116d022e2858189056100fe1a0819305761d347798009000e451412e403d8032004c028808b000a00f41218dbb1b2a02a46f2403d876a03146db8125010e29542b084fd1b4a27dc01f818d007a0072062c08b018a36fc6c5819b1b861fcc10c40c5811606c40628181201e063491f87e9054203a40c9827b154903a66cc8b911b1903966c485bb1b31031621c8181018a039404d8a551c11026e0c0809a81cb36b40dd8db0818b36246cc8d9d0ac208ba045c0cf201e4b8407c8005018a022c6dd8dfb1b9651a46d4408b819e403c97080f908a20194435820f21320bf409e82ed18020fbc04582650e520842062c0cf201e4b8407c8005076a4a4c6dd8dcb1b5206041a08317286e039c025816e8153060404fc341032609ec3e7874d0ed23fec2da816281370e7c0e8408b8116370498c8db28117022c98c84391b9e36841a084fd030607ca045ce071ba251a46d74051802601446da818b0032115c045884f21a1022e009814f00a236d40c5850b240a37140468da30296061417089db002601446da818b08ae02fc2858c6300d603840028dd908a208042f785f10c163f74a1a40718b16026a028c1570026006422b8051201e368c03883ef014a019c6ee84370ac24eac2588c0114aa363a038c01300a2403c6d180711eb63772038c013000a090c6ec40518026055c22b80e1000a376402883ef00ce0e146ee4051802600146ec84570032213c07080511b463d6c0b28ddc80a3115c0708019109e004c0a78c6300d6008c079823b1bb9004e009801900a201c41e0801f07ee115c045837308be1fdc848804722f6053a038c013003201441218070811703bc7ba407188ae02f40028f6b0236391a028c013003200bc1fb83c108ae014421c8047012618c480f848b00e202fc30893bc80e301c422b801300320144070900f07ee00140808405046901c6009845700a210e40028019005e0fdc1e083b5008e024c318845f203e1ff43fa848b102a01c47b482f10dda093c29b872504523b92038c01907ee00bc009845700a210e41e08047012618c480f848b034a15fc1d6814f08a210fc038808b240a2b8c11382010a1603d404f86e70c220bcc082409fa40a0194295938f044a0d34932809f004d022e038805108ae1144060801300320f040238093087e19841fb84390c620eb422f87ff0efa01ac4398405097617142dc82130dce0b642ae82af1d42051418740718026115c00c83c100a2) (ReplayFast.packedGroup 6 0x4e6449441258016115c009805106e60064057811d00924214173411d800a04745c287f71ff6454c024800b1c6e03c4799411d8092002c73080f11f3502be0288019015e014422b80130092037c00f83730236162c57e411b8092002c72280f1281e42947ae8e9b28c63b8a057c0490016115c177857b1c65006600c801300a20dcc5c28d450fe901ee0cd87ce80e3142c08d4019802601441b9807b010e006421d84610ffa1e9c3fb9091273e295c7904019802601441b9807b010e10ec03880ad015e4e7c419883d200a1ea452b801880e315942ae850b139e062c24585270db201c47908cff06ed02be7908edb073609c4169407b810e01240428f6080a3002c501801300f6014400580d9006e0b14a2e929d000a394c71c8b911c510146005945d01b200dc16281af009201b473080af1cd243ac1f887d70ff2014473b407b80f6280c005407b8026002c06c803704a218d403d8d3d0096409203dc07b0016036401b82c504a2001479f931907de0254025862480f7002c06c8037058a001400580d928ba012494e814700f5045e31483290a91044675080a71dd103e602480051f36190c0058b850ffe1df42b0800500923dec32b8efb214a0b7a042c643010901ee00280491ef6397404f8efa8027004c03d408584da449c072879e80f7002c957811d0222021422b80bd000a18d4282856700f6394ca0994230f4238a4848811680f7115c31a8439001603e42d88a6d07de093403d857f27a1047600592af029e021422b80bd000a1414723856721023a740c2827b013e03947728833022f062c11e41118016115c04280bd255e001431a85050ace420408b811d1ca638e464f8ca31c2e0e6c9cf82e9106e20e4245875d0f06437c4e781111c5104760cf8271000a18d421c8f2919e60e6c31591a72176064c36c8ed70237062c2934117800a18d421c814f1e3a391c74e858b273e150c41988371fb21d743c1877f040a00240e080b0810b002c957808481f318d421c827103fa211c42287a90eaa1ff414d8cdf03864bfa042c005001601fc0248f7b1eba353c6a5841d27823974315838e8027004c0058a03010903967ec900510c64c8a042c00b01b2002ca2e8251006e4a748078085001600dc807929d04a2517421c80e50052162c98c906d07de0fc441980951ca63bc47ec82cc81cb0ed4005825128ba001407283ef012a012c07c8e39037a385a07cc4390c4a0a4a072d319025e057c76b4085810a01240028f7a810b012400580e507de02540258085000a07b2072c049000a39740af8efa810b397471b8e1506c2389a024d0310015009e05093508033392c8ba8f2080274abc005c013009203e41688013009203e401380190872045c6f980851b26002c09380e4810b004c07c8049022e37cc0138019010a37da08bc013003203e402492931b2609c401386430632045c0c783ef2281042611680c281f3166407c8049000a1e9207cc0050872004c00c802725fe1fdc3fe90911ff6211407c400b8ffa1fd44228fd9001503e601380130032190c8a980a880f709b418985fa80bb0d9418d404980f649a402e80f9009a017421c81eb24d2004c00c8005004e190c146824b01661d348488a2d0462025c7f290bb0cf6012207cc013087207ac00280270032190c07c8e5080f701ec02e92690236042401380130032190c0268439051a092c18587570a7214c415e411b80ba49a40098019004e190c0868e368213009c00980190c86398458f8f3680bb01ec0098019000a009c321926900ba3e6c7bd8561170a0e6c3ff877d0cae3bec9e783211d6501760098019000a01ec0138643087201740f58109002610e400280270032190c5c287f70ffa42447fd88450151042607c808680bb21cc202926900f6300425885b1087201742b080130032009c97f87f70ffa1fd484887810f4e04243f7826b226a063c2a485450d3e13ec27c80130032009c321811b04663e542fe85fb160e0a7433d8583057d046e00983811e7501760098439004e3cdc02e8013003208cc01386430ffa1e9c14e83a31f5104264228485004d01ee121801300320014013864324d201ec21c801300320014013864303d63dec07cd4130f421e7c8488ffb0fe202a62fd85fd0cf63fbc9cd81e1009301245ad40858872190c1578322804f009c04282c3000a0214013801323ae37ba042c013000a009c04292691f39021601392690026006431e8005023a3ccc020826721ea3deca118efa80f7043479940278026009c03d85991be901ee042802700f616640098d931b9203e46f98013003218f4138843b015103e6009801908ae18f46c98271051a113c28282850402038450a860513f503960098c59003102160428027002637d41ba8085004e37440098027010a37d400c83fd14322ef2042c347004e004c00c863d04de0394020826721ea0212072c013003209bc0b28df30c7a10e46e480a985221bb46fb40859bc64ecc6dc40278b32009a01ec63d217e3162013c01300320a3422b80a9004e01ec0478e6304da10ec42987530f4e021401e81090b2e0072042c027002602a403d8e63003210ec4298fd90fea1d4c422863d273616c48bb83ef21c501ee0098019051a115c69f402780260064013929300f600f40428c58804f02a400980190c7a004c00c826f0872099c032804110e6))) (q (ReplayFast.packedGroup 6 0x8e666a8cde846f049409d804d04aa514211ac131056e026a01fc181007d08c62b48b24845f27543ed4229809a0062113c5692272088c592400b81ba09940058c68844b077417a42198a0604c2109d1750151084606994690281004e0098556840b47043a98845025a14ec43a420384e2016442a87570e9e1bac3f1933d0aa90016002911c83fb001423f41f9800a4372063c005018d07ce002911a83e3001463a40fd800a03f20f6c0051c0507a60028f4683cf00147d741e5800a3ee20f1c0051d8d07860028f7083b700147af41d3800a346a0e8c0051f7507360028e00838300146f841bd800a3e8a0ddc0051f3106be0028fa0834b00147d2419f800a397a0c4c0051d6905e60028d5682df00147624169800a36aa0b2c0051d91057e0028e9e828f00147b74141800a3bf209dc0051d0504e60028e2a826700147874131800a3b62097c00519b904ae0028f0c824f00147884125800a36f208ec0051e09046e0028ee6822f00147d64111800a3af2087c0051bf103ee0028f3c81f300147b340f1800a3ec2072c0051c09037e0028dda81a7001479a40af800a3d12054c0051e3d027e0028f48813700146e64099800a3a4204ac00519f902160028e1880ff0014737405f800a38ea028c0051ccd01260028d96807b0014738403b800a39ca00fc0051c91006622381cc802f141410040138fd61552005c64b1df251c423e40058016001495780f10872005c07d80130c7a006462c87fd0f4e09bca09801f01450066009863d0016001495780f1002e39dc10c87fd0f4e034a009c00b000a4abc078801700264a1407d805f083a10e472580470c72086437687f700323fec0c781971c46062c9d492050676448c71940058016004c20e807f012a00eca079103214a0b2c11680490c7a001404280510ac209bc01e4051800a3afc04381311e0d01260058013250a1edc0058013250a0254a0790a500fe0b2c0a781d300920ed420e9103045a4aac0be843900a202641208e7c813300d40ee8561087251a41708ee503ea0fc43c3936c812b005c0058013250a00147238e530c7a39b411b8218810b3ca4a118ed680a3115c005945d00264294a078ab1076a01fc7458ed10b760b2c79040498092002c028945d01e20c32028c0170026012400592851c8900ee0098a630015005e02880130b46002c126841d0d5e02b40428285007601fc13390f5075a08fc00b8c1302d2210c32c809906aa1bd40d88392810b002c0288013048a098c2d18649284a45a40f380130b46304c005823f00761074956407b97f62c32028c07b0c7218f4028804680f710ec009807b04e235dc0428095010e0e6c89391a70f421e7c3d3819300fa3f643fe929f08c2086400381c128d63c540468ecc812b021403d82712102025405182190ffa1e9c944409580164abc138800508760e6c89391a70f421e7c3d3807d1fb21ff494f84610432001c0e0946b1d85021603d8d77087602141018086810b004c005805100f609c400280ad08ae4abc2b38f290736021476b80bf00e2184414283ad1789021600592af000a026c7a1407b80a2001421d800b00f6025404f805f080e02140a7843b015a45d431287970e66303c003875d0ffa064c2308111038251aa04fc0051ed228245c240958026002c0a792af0ace026484082f31d3a0b8402383ad049e15945ed40858ac2066c5c2837f003101ee028800500163c7495780511e4234c403d8f2080a3002c942801280331ff43fa88450fde045a009c013003a0064002826f0c7a10e4a0987a10f3e1e9c0288ffb0fe21ff4543825927364f945c2833d068607840f185b7105e1bca02ece95014e3b72028c1e90033002c009805d000a3dac02f8051003233047514019802600740058457003215ec009805d1c9a00147b592af1eea066c2b0805100760614199813f039e48c43e7405d8016280c028c00b08ae00642bd801300a2393421d80051ed64abc7ba856103360dac3f9846080a30214002805d00a10216009801d0016115c00c857b076a012404282d5006e03645338e2f062e012ca2f408580260074042800b01b200dc0028a67058a0fbc00c83b50026002c7a08f0904a20c5c0258094810b004c00e800b01b200dc22b80190af6004c5338085255e101c0d8839513dd021600281850026027c784405d801600dc06c82c480a3002c0098ec101b2403a00fc639053d006602480130032002c0028f9d255e03c47d38d771cc500660098049001600dc7b180d9058a0cda009c0850032004c0288373003e01740058037066604fc078843907b209340f580af0ac22e143fb87fd21223fec3d388451abe09bca098aff058e17f405492a5252e161c2c084fb0f8d02be04380d328461e84716909100fa3fec05385fb20ce3fbc70d857f0916043a02ec01f010a002c009805106e6115c07c857b000a39a47298b850fee424419c401f80a2021422b80130092037c2b08019029e007c005824d06e600dc08d83b50af600145c28e470fee1fd43ff841d02a60ccc848807d0a6e1df4708813f1c46061483381d700ba42ea042c0af002635dc0428086815f01440a7827b01ca20cc8c880468033004c0288373003202bc0028457001600dc024811d076a15ec0928b850fee1ff43fa90910f4e4e1c93182e51c72142c0c590670bfa1b6429384db1c82) (q (ReplayFast.packedGroup 6 0xa140f0839b007e0b4c099874d0ea6062c9e78a671ff61e9c0f180e1150e0a5c0c2833b045a2b1c9d491a3083a0e0c7f582568107404c13380ad247e020c03681aa810702b40418a030082099c14280fd21ea48140be8095023607f405a409581fa111c01f408b815a111c149408381fa099c02090f5247e48140be816900f704940738193088e0494002827b18ed01d601480750ada0b3a03ac08300ea2c0c03d8ddf1ed6090c037801d803a3dd47758181059101ee00e807b010601d41cd808b1b823c240269363088e18c408a408b80ea15b4041818b279e142c03889cf1626122c071806f1bfa3b041ed8d41238101be037844907fe0f9203dc26d160602b41428157015a0e6c03d408380ea2c0c06d90e902fa33248078a7d1e123dac76080e7269209b49828fb280eb2c0c041801d01b6403c66490e902fa4d2420c856d08fa18c41558eeb1d4601d47ba40839606020c6ef8271003a0e6c04588551b5e1d4c3d3809506ba1ed204ac01d030a016470382b11c15020e04187b50c624d6c0478b030ad60fcc22590810a0a442439f945104063a8a041cb0301063dd420b919f0ada0b647d3801d00ba1d4c1cd863115a1020e9ad8083011e00bc1f9841708822c0c2b683ad0336067412781011656509c5098ae081074d6c581856d003a105c804875121ae01747b1819b073601dc75c808313c501de0c6903280bb1d3c3f1805908820fcc1f192eb0b6212c4017874d0e9e1f543a1920d00ee04fc0b9404f8ea6211414040298052013c225943b0ad64d2484085050072374474a8f3904863d041f98216809f00a406481e9012a42042b3816d013203ec027928504ca026c8eb8649056a034c30b83f323c249c40c58130809f02b40b680fb00b203f4054929f0e9a3fec027818b0431013e2b380fd01520e6c8408099030a2c9404f83ad0c762bac4ef8611064900a601481e9015e02b40cd805d015209c4279875121ae20640278099014e05ac098404f81fa013c04f405d815e4a14132809b247e402404c809f0ea600ac156884507de486c16840298052044c7a58f2309e61d343b4805d1ba2036c664820b1dba2a1474a405d8052044c7a58f2309e61d4440c874d0ed202b40c8805d08463d3a0c8c49b1e72340c54283031dba01bc7a0411387a6044a0b9c4ed045a122c0c885e68233105c52241138ada02b408980db199210640d8847d0c62093c1d68119033627b208ccf211db605cc04341138ada044c6e78f371e4247043a7841714661d0c3f18f3f07e60d4c9759451027e12c408c8e92822715b408981a100e2293482f8e8b1d2e09a41d686ed0ac6306a0d0c56d061206840ea8e7a861315b474581d5831a129491f852b22be18446a141a184e213cc3a8881902d7108c0b580a28227044c78d8dc903aa3cea089c56d0342044c5198f1d03aa3d0a089cdc518be372c279806f0e9a044c6d941a183360c0c95a8dc50e9a1d4c3b48815150a36cc03886d904aa374a014cd2301ba002c74a8f4b09362b6479c80291e820c0c6e88cc91dba3d3c2b181a0860700cc1f982ac8017105c00542cf84ce0b3a17dc3051e410b26164804685e30f3c1788554849708cc12542f784e218dc59042f18a1e1b34100410d8c760432167c417059d0bbe18280d285d3435412d40b38e9a09ec223913701650b56015814524ce086a13cc2d5023906ae0d580e0816b0e6c1d6833e816709ec223874d108202cc8e180b50096043c0c7844f097a0fb4317827885c7013417142e787fe438a13cc44f04f10b96103945285bf18c46a1420ba7d210642b6820b0f290b767718a4d1d350b668e08f74807315a42258505217a102c01c42b1856248c491442d5824a4abc09542d3a38209c40f687c11fbe079495781e685a3024c318836684a70ed412942cf98ca191c2d191c880733ac401c844b09423cc41038396859b01e40f342c7a8ba01e4087411780f2045a162c1af275e0502085c07d1ff64aa408542c3875a093c50042358dbe2cda094d0090e9a1114691802f00da48fc13082350b1604a215fc56307462cba150c2a101f9085e10b945083ab05140cd90092462075215ec0d914064a7406980fd062e050215dc0e702fe4cb215bc0e702fe32ba007c0af001e04c2158c19b278505ee947817b04010abe3188641028504de08d813702bd003e1a084fd088a039c0c1908916121dbc00784208547142c10041cb81d6293c554813f039607165358b2f038a2ab2150c1cd01362e44092429f813204ec5c8816e8333077404c408b803a111c056818d050a022c874803f026603b607680a68117007405681ed011601ec6e040578c6e09c4223839b0492449c8d387a10f3e066c0cc90911fb21fc42fe91911fca4a7c94088750b02015c35d882f0b6d03b60c6850501d90a4e0fe80b485170384807423b832608ea123c04d060907fe07190c28357091c32485a316e22e7c60981ab03fe416c145422f845e4ae2148cfd501690a263b6942c850318ec1b3421d88a20872113c44b044d09fe01a90c081d3329407442558ac60952037ca6100dd098e17d82f684ab18ec9984251a0be1bd4367852284970e6c14b4221831603f41208220848b00b402691e684830bcc3498699277908fe01f8140847b066c0c98ee880f7064c0c0807b151e0cfa11dc19b0255022e053844b0115) (ReplayFast.packedGroup 6 0x7412193491bb2420474e85f50026122c9398ee50316089a009c44b1602007412185050ace42042fa8d192272273c0098207013a1ba407a84bf20a2196c35a830700c61ddc2f4402d803203f2014c48b045d009e31984b2801f003c016802700520a3407b852d003a02b40c684a5149a15b40e4819b201206c429584f70e9a1b64848863704e219ac04b812d0c0215bc1428b1d09261a049b28804805b00a4146802700da003c056828a8053009c00780f700524d3c691819b13f21d4440c802d02d60b72016c00f0052066c01389f90eaa072427b82528053009c026800f094a351c014803f2566046a014c00f094a351c07e844500521bbc11f4029801e12946a3802702520072013c027001e14b4014804f0952104c0c3818d0059013e014800f004e111429680ad031a403c053802d01b2046c0ed84fd076a1eec40b816a805b037c3f482a08053009c0078445003a4d3c691818d149a15b425290e91b6a375c1da8a490f1a4c343189362804f003c146802709524d3c05684130515009e146800f015a009c145819b001e489c29680ad03620a3400e85f5015a193c14282f6804f066c01383b5001e072427b8176804f003c013819b015a14b40d8818d247e15b403b90e9095e0afc6fb4027949a003e0078d55001e15b41d6852d003a093c0138047029e1bb436f85631836417c60c4027833611141348026801f00b407e81850336015402783b5088a14b42dd805d0052020c50180d9253a003a041c01d01fa17d4056811b03160a140fe808b154a1d3489590911ff60cfc8c8825b02860d6c31885fc80530e6c014405d803a03bc07e4055809e0ed4016844500aa01740cd85bb024a062c3f48c0f01350176016804f076a11140a290090b761d343a887d521ae03f40cd802d009e00740c2815b039e1574093818b139e1fa424592b9013d0156027801d015a038402a8a6701fa017402b813680bb007402b80de80ab013c00e804100aa037c04d819b068901560268041003a013c1da8a4900aa046c335813080ab01340208015015a038402784450a5a062c02a91a3031e0b5c1c480b1036e1d3409e8ffb042600741028271141d013e02e926903b6013c0d2405d805a017493481c1006e280c06c8a67042203f202ec02d00560134156900907de1d3490d8769150a05040c587e905dd00fe93481da805b017401f802d1606093a016c03f010600740478e8b09363a6c1da81130b1600b2047cd55007f020c296815f007e020c0af808f0145020e134805d80ba028c02e852d0106023c01fc09901d600fc07e40eb848e05a2047c3b51406023c02681688107020c02ec05d01d62c0c1d640eb893603ac6aa80291d1503ae6aa80eb003a162c1da8029022600b606d8da3033600b2089c56d003a2b6474e841708fa011c318858b0bf609fc41983f30ece368c6648e7c81d7111400e8d551d3609c431b81be814749a40c4408f8fd2062c524813a810700a40af405d998e00a4041805d1aaa3a2a02ec19b0a5a02b4581856d00ba0a14874827b067e2c6c5df81c7142e4c4c53f4083833600a429680ad02be02643f4805d831606c409a403f81b24a7414f402d809a420c5248e9d00de39f2014c19b088a009e00e827118b5007601481eb007e007401680dd01b6020c047842708d6009c02e824f075a0724a39827101d613cc027875301461e9c12580951b6103ae01481eb005a00fc047846b003a020c0138427039251cc24d80dd075a093c02e844b0892036c04380951b5a3afc0898eb6812b06141708acd01422dca02ec02d007e023c235801d01ba020c013844b084e02b4023824f075a417c14180eb0316025416b805d0ac62efc60a86231835017601f802d01ba023c235801d084e0eb404180470896009c82f8283049e03ac0c580950866112406d930d031e02c424d84651ec2377402e8f6881d700fc047844b003a00b4041846b004e417c06e83ad049e011c05681b1047a2ce4597870b1665025629284e101d6072c53481c70389009e21380270a4d023e01f8417010600fc632801c810715b401f402d807e15b408c801d807e00b453e83ff00de019c00e80831c0e013c7054083805200fc016801d26c618c4876401d805a00fc1ff806f00ce29f404a801d1bbd00b601f8095005a020c7b58ddf01b64d2494e900f1eea3bac15b8ea28107020c016803f1bfa09c406d90e926924a74807817d1f663c249838ec0805b0254014802d15263daa016c08f012a04cc7ba803f09363d8c1f9802d0a163bac8048751103205ae2118046805b00a4016803f012a07241568ea28267025401f849b1ec60fcc2b6844b2102141410b8ea2811f00fc24d8029048a0d2c1f9808f00ee051475c411387e60d2a05ac059044902566aa803e810709c45fc802880eb18ec188404f809e13ca01fc029007e01d40f58083011a02b407e828503fa0eb4127833f030a057c0cc82ff02c9020e03a80fd04be046c0ee82ff024d01d6903844701d209ec60791c3226e1f040c98278807f00a4903803f239607b201fc03f03ca066c6078028807f40c40de92af03ce016407e908103c600a401a83b503ba45d418b879705ea04cc397818f031607fa014c02900ea020c07e8447008209ec01f923f21ea078c099834103260a4415d403f80ea00a4041827b01fa111c02080ad04c2)))) (q (q (ReplayFast.packedGroup 6 0x67a089c00f1c3d043e0078e1c8217003c7064105801e3842081c00f1c2503fe0078e2481f3003c71340f7801e388a07ac00f1b1503be0078e2881d7003c09c40dd801e38ca06cc00f1b21030e0078e34816f003c6c640b5801e383a059c00f1c5d02c60078e14810b003c04240ad801e394a053c00f1ca102960078d928147003c722409d801e39a204bc00f1c9501fe007807e811f003c6cc408b801e39d2041c00f1c8d01ee0078d8880bf003c02f4075801e38e202ec00f1b39014600780508093003c024403d801e00f201dc00f0075007e007801e80af07ac52e814b28e647cc9bb4037888601d201ac057006a013c02e857b28ba02a407e8037019a299c03d8131275e02ba01ac04f00ba15ec07e8037019a517401a940f14ce01ec0af811b28d2051a01ac04f00ba15ec07e8037019a07748a987970f06503c533807b006a04ec9d7816e806b00d402780fd05c20b040fa407b80b600dc10682ca80bb015c01b804f019a40c4a2e81db01a64aaca078a6702fa06240a080fd05c20e6c1434057a80e013e007803b001e017401e807b083a40c40a9819f010a03f4007804f003e1904041805f00ae12ca041c00f009e061436f801f00660e8c32080830afe180441b88390fae435c86f83cb06de122c19d81670272062c9d289cf031e15749e44083801e1b7c32085fd27b620e419d834121be04e41b8818b05b6030c8d1407b801e107402e803d009e007c116824d00be015c818819f006a197c01d4063875a282a02ec00f00ba48bc0cf405d801e013c142801f04de03f41cd805d010a00cc0c280630272062c0a84063801e0614137839b0a060d043e193af1a2a039c3cc82e905c201fc3ac876d0db2017c2b38f3102c6099c245925916d9017600780fd009e007c913908102724ebc03f40598dda110c2b18546809f003c06c804f201e021202bc00f0afe162c806819e809f003c501805f01fa03641708185253a068c09c404d80f20472025c079022100fe31d80e4805b07040d781890ae6050200ec00f1cf1004e6588012803315b406d847c80273604023800f1c96110c376856d0ac633240d88e23032e277459f8e11094a0942007c00f007e0074009863700960b8c3759131031e126c00c802d210217d40268ea68097003c01f9349093600640168de2807f03f400cc03f003200b40079269002600740e092af049206ea01fc019005a003c009801d09364d2412182491bdd0066009827100320072016c04b001e0074016844b002618dc2828567210217d401f91c1012e0b8c3a785b10dd61f8c17391310aaa063c25892eb1d5201360a2822704d205f411c403f801e00749a480130c6e111c1218de500b209a408a402d809603f2007c00f010e00fc24d802d0026003c00e804b1be629f41248f9a8097004c02b801c807f004c016800f003a073481881af00ae021a016c01304e200740078087003318dc56091c08027003c0098019028e00fc5d18ddd009a00b4055804105f500b600780130032051c01f8ba31bba00b4750818b1dd2022c043403f801e004c00c8147009643a46ee803f0916126c7b0802d1d4200cc93985771dd201bc7b4404b807e004c0078019003a02b40c5852103623ba40438193008e0eb41278234807f004c0078019028e105c24d8f610ada02b44e78ee9007e02840d8847d0326011c12883ad049e2ce40818b2f0e0e173c59a403f803a0064009800f028e126c7b083b50ada111c8af82df0f1900b600e80190026003c0a3849b1ec20ed42b68447031a01dc25286310f1900a60c58241157100666aa800f002600a40e6804d060a02bc0208261010e48fc87a801880533554009800f006e03645018a6728be02bc11d804b04490066009800f039a04ac045816e802700742fa85670a0a006422582010026037402e8b00802700840148019082e004c3da40298032112c2828567003a013c02c85f504f6105c3da8b010c62011c02a87570992089c1118a990dd602844f54019803200fc00c802d0152159c00e8063023600a44e74063803200b4054908102be2374027402da10200640af804f01fa0614016811b032602b40fe8d27016d00b6840801902be00b481881db006603f40c2804f0a0a159c056818b139e01c424581fd1626470c00d874d200e04fc085402da10200640af804f00b20f64282856701be00ac016811b0316273c86c848b03b6029407f80b28033013c02c908100c6010413090f501fa00640318a030082098487a80fd24d21fa40be808300f5018e00e9269013a023c2c581a500c6041441990d2811f49a4047801d013e026c0698063014620dc86940a3809e0fcc84080990e86514204ed269011e013c840801d013a026404f809b01a600cc03183f30bf1027693d804e811f013c02c83b70ace007481880d9056602e40be80fd011e0af4077801d013e04c4031839f04f6433a047c56701b202e40279081013204ec0c980b48033006409d4083808243d407e804f2102111c045814107e609ec11b404f809e090c6aa808301e1022e0c180e7028a3364045874d00fa1da410d83570575020e02782431aaa49a40dd801d00c6020a045c19319aa3362041c01d1ab603ec0208261140643d407e810f04520472031c6df01f9017602a84c705ca346202ac2f10401013e027824301f1013e20b87b50042) (q (ReplayFast.packedGroup 6 0x27c4240839b1415000e017803d003e099491f91db0005007e017803d009e012400f803100be043401d4031809e34fa017c031005600bc02f8035031a403c3f480e0806b00ac01a402f805600bc01ad269000500be015908101fa4f3c03f8b9101d500ae6aa849b0ada00d4015818b031a105c01780a301ee04141da814528b2025c225850500ce015401f8082805f00bc1da802b031a062c01a803701fe040c0a2805128b2021a028c4170ada112c282806700aa02b401fc4b1004b0fcc0128352806f00d40178637082e00ac0c6818b0ada3554018839b2846042c0a2803701422b5408083f301dd00de0a19087050a0202017c6370056062c24d80f92846029a015c02b0936355405180a7006e061409c8a4d016100ae01a856d1aaa00bc01f86310c6e01dc6a19363020a457c041848b00a60fcc015403f876a00d42b68d55007e053c06a85fd106620dc41c8fd7200a1d0c86f805100b601bc52680830456041202dc14f151203dc0c083412722443c0e18ade80a308c403880970a6e03da01fc3b5006e09bc01f80510db217f441e87a904d20a6a028c56d046201c4293852b010e03fc27b84a502fe041c089403fa8261e848488ffb024617f201bcd55050a09bc1d6824f158d00d601a8d55006202dc09480410c6e036401b839b00f6061401f85ab01560a141378add067d00fe6aa8031025218dc0c580f52846036201bc0d901da508c07a40359aaa00d4018849b0146065405240359aaa15b401a8433084e112c22481c9006e00fc041810507e614f40a7403f876a18dc09093b9273e122c1f98833139e027429b80ee806f0ed40188129011e01ec09085bb0916273c07a4035882e15b41da81eb0062350c23b8631006a04a402e8121273e0e8c2458833139e03d429b808f2102346403d9473075a025406c40359a8618c401a8047006e020c1f9827e806f011c2b6824300de06c4060809703f603da01ac233273e20f43d4824f053900c60188013809e0eb406d841900260a14127803384de282a018ce5b009d00b65d1804e805746f491d4011800e50dc139879903521db4165942d02dd001e07e8005800a00d4024809b000e4b8406f4007806a00fc01a8049000e000414680bd04de001404d8267017e4ecc0924007806a00148cf809a800b001401a8049201e420406781cd01be00dc072400583d600d400380df07360044120947305da0bcc1958497024a0bf417c86591e6244b40d981cd032e00145944011806a001c06f839b02d20b840c28011050e0492008c18b0cb9001e01a81690092033c003801107f2114416340118092033c00282e100920b1c228817b1435001e0b481eb048251cc24b81251e6251a40e64003810a000c0c280fc8007000400181eb009e01240428145000e062c07e822104820b849e68155066a2b341cf803a800f0004001804f0092021407580070ed61d740dc80fc800f021400180fd150a01fc073804f0092051401983b503721d7c3ec824300a20fcc02983c7002207bc06b400380be013c0248085028a00cc1da80070916000c07e80eb030a039c0158f3104861b6402883f300a60d4c3a0807d16b21f54396821b03b2436c16d804100660e6c00f826123d60852015c08501d6039c07e8185009e01240a2807f03622a140cb876b1fae1d743b9821b02920e6c1b28357003e098458a8a89161d001e02f804f00920514019800301d64d4c2b9875f00fe1d14121835300a1000e020804f21ea299c13080e08003000c06980410002122c0bc8c2f022a03f497081db000e099c0de82eb0056070402d80cd214a0b149e0885b00c2137c048402b84de03f41cd81150a5e508c3d0814100fa3fec533825903ee00341ed8188800f000c069811525c2076c0208001091648fc05590f504fa031c0164003822a001c0ed945d038203f40f580010916033c80781530312063c0c282e1028a000c3b087590e663f5c9c881410442136c05c40078002001c25281888037454c13790050f3e092a003c0fd0002122c00d813f022a122c00391490381006e07e82e1030a000c4098760800f0b840c2803104660514003800303ea1d7c004874500e5000601a81c10036032c0c4802b028a03f400081db01c6034c11982e1000e07d4004800d00e61d6ca354007828a1e143c3875f0e8e51ac0038d2881c703f401a81c1028a06bc0ed839b02ba050402081b5006a076c0e08145035e03f41cd815d028206140de82af139e4ef42ae86d90a2e075c07187750ef6424403e87a70c02086c14e857f05b60422000c15101fa006c0d7800104c2034c5c88141139e4ef453380150a2d00060a880010fce0502000c15102a6032c0c480fd003606bc01a81c102ae0d0484c89130002058406940cb8036032c6a381db058a03f20a1c3ad14f1006e08a801b2526050c0ed4153822a21ac0a1c0790375032e0a8900e8037045422981530286069c288815b25b205d400d838d0195056e28881a708a602842c4820082a704540a181a70a22054c0ba801521e9054e0c5814282a3033c08a41438286031e14680fd0736031c08a845302f60eb40a6c14d1701050e0a0828d022a114c07e839b01fa0eb40bd941e801f003c1a44139801e077a09bc00f043d04d60078d9a8267003c735412d801e398a095c00f1c9904a60078d8e8233003c64c4115801e) (ReplayFast.packedGroup 5 0x49c1cf8a78806f006400a8029005a099401a800500da007c0058399059600c40088131024e0b841cf8b728023004404f8059015d00d600c800500da1eb400c8301002a00a4016800b006600d4025813b08a20d040bd8a76806b005400c8037006a04c201bc00b019e006400a803500f20d0407d845102f6274201ac2e114e900b600280a9023609cc0af4029851a0eb40168019000a0e6c146800b002a00cc036801f03f200d40508a59011200a455a4035851a29e40448b45005308cc1658028806700140a280318276004404c402d803200141cd828d058600b41d28301073227d44e98233028a0262016c019002a475c146839b0586002c152802d1512182c3088a2901e6024c0f9402d80320e6c00a82a505320ec41c380328053026409882a7015d00960a280248043076417f401581d2023400c818b240a142c0a591d7017e00a40108b130c220054049824f075a299c0b28095013d00860058019005202340c592050a16052c85291d700024ef4010807080534f64005402189ae1364262824f075a3004010838b264e4e92010c02100522f5c5f18be517c21bf497c402986d2302461592f90dda0562010c2a905724be200fc12f019206a413981f0803303f400bcccd0015003e01180168017003c0058002801f003c00f8029005a008400c82850062030c0818233028a09bc4fd8b41011229ca018c28504de0e6c5b38481210e2d045398233028a02d2010c00f0042000a014c00f247e007c007802d01b20e6c03d81850006191c0148041154643d436c80f504de433a014c01f001e00b406c839b00f6061405b82e100ae062c14380f4803f000c00f80dd001e008632385a32392350a00fc1eb001e00b4094814f0032041409b8273030a00a407b4019a47e003e001800f0c8e106c00c400f800600c400786f70105003e01a803100060f4c0518129001e007c050826707e6008433185ef049e0eb401b82a3011a0904232813717ad00de0a780f706aa507a010c3d301460fcc32380210852350a010c11900424794225846508d2011c04b8563033900d601880030232008400f80a10c12184c13a820108d2149a018c00f03ba00c406c82ff00b900c60079153200a1e7c137823304d20a5a007c01f01420a141338003005e00c41e9800e8063037413780b700621bdc03a403181ba030c1cd83f3082e145200fc28504ce007c06e80c3073609bc031401f8006007c0a780d922a61e5c3a183d32516029c7f980ac803f007c094826700060f4c94580a301060fcc8078129020a051409b824f075a274c1cc841717ad007e1428003003e08b432383ad051d007e137828504ce))) (q (ReplayFast.packedGroup 4 0x4c008806f00560024059805900390046003800d000615b40158009026604ac02983f324761d043a38769102a2a1405980710db2095400e400f805e002c096400d80064d2400180390896001c2b5802b287604b4282824321020154099810f09620092003c00f001a0344003400d800e4f7c006400f801a013c024400d8056002c09a4009801600bc0454005800a01ac00480150032002c807818d019e48140e9811b0152008ca1b80f30f320a240a340058032002c0048015000a0e6c006826f003604c4902901304ce05f4152833f0176168c0228021024d003600c800500da0e6c14691d7000200540c08341001a007c14a848106624104007823304ee0042007c00b001200649d780af08a6003a00fc01906820e6c00f814d283d007e00c8181073600541d8838704de0cfa008cb4320822d12006c7630013005400c800b00224b84902826702fa002409d815f06820e6c137942305d218c418a40098032002c0088005002a48140be826700824b8400f811b073600b48028fef001200340ec80290f8a1e843d1807d0e860b52016c79f0f8a00a631d8126803f002c00c801125c200140a2801f049e057200fc019001600449708b19059607440a3863b2845004601b8019002a00a40168265006a002c019800500da007c01882cb0022) (q (ReplayFast.packedGroup 3 0xfbc901826b015e08243c980430001001e07e8003019e058400180cf0016001c0988079030203ec4359203031e09ac0d6900f0131001e1218003001a033ca2e800703ba0d0412e87970eba06e403c900f02210036001804d00170034324800a801b003c0068d55051a01ac008800b80063554007800b001a01e4067816124d24f3c07d80fd000204442c580268023000c165811e801b000c6aa800c801f0314001400d80f203c2005c2cd0005002666680038012000c52684a50ada002c84081b1005e022c059819704a205c400e40098012126c0014009801200bc005810e801300246aa80028013002c001800f001a) (ReplayFast.packedGroup 2 0x400b80048003002400192690001000e00180bd0006219c0028003019e0034005800708a2098c146806b00ca01a2006c003019e0584001800d001603f403c811d172203ea006c003000e079408b8003019e002c006804104390036001886b08a20194107813d1802)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40650 : (runProg 6 (evenMask 217) (s40650,get4 s40650 0) p40650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h55 h70 h80 h85 h94 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u101 (R u70 Z1940 70) 101) 110)
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s40650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R (R Z4802 u8 8) u22 22),Z920,Z920⟩,⟨(R u116 Z1850 116),Z5709,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6858,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z177,(R Z3996 u8 8),Z177,Z177⟩,⟨(R Z1195 u85 85),Z4969,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2070 57),(R Z6026 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2954 57),Z7179,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z471,Z4288,Z471,Z471⟩,⟨(R u91 Z1383 91),Z5171,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z6390,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3267,Z7359,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z674 16),Z4592,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1584 91),(R Z5443 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2547,(R Z6688 u128 128),Z2547,Z2547⟩,⟨Z3489,(R Z7694 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R Z4829 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),Z5747,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 Z2813 55),Z7054,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u70 Z287 70),Z4072,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1230,Z5028,Z1230,Z1230⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6134,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7233,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z508,(R Z4352 u22 22),Z508,Z508⟩,⟨(R u27 Z1400 27),Z5231,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2374 110),Z6484,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3283,Z7507,Z3283,Z3283⟩⟩,⟨⟨Z739,Z4660,Z739,Z739⟩,⟨(R u16 Z1623 16),(R Z5490 u22 22),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u116 Z2579 116),Z6750,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3546,Z7743,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3820,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u116 Z1022 116),(R Z4867 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1971 37),Z5820,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2874,(R Z7094 u128 128),Z2874,Z2874⟩⟩,⟨⟨Z343,Z4144,Z343,Z343⟩,⟨Z1249,(R Z5093 u22 22),Z1249,Z1249⟩,⟨(R u108 Z2205 108),Z6203,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3117 57),Z7262,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4456,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u21 Z1455 21),(R Z5313 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2401,(R Z6524 u94 94),Z2401,Z2401⟩,⟨Z3352,Z7536,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z784 16),Z4724,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u116 Z2675 116),Z6776,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1133 70),Z4915,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5982,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z7132,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z404 u80 80),Z4220,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1324,Z5138,Z1324,Z1324⟩,⟨(R u108 Z2265 108),Z6264,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3176,(R Z7332 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z637,Z4528,Z637,Z637⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨(R u16 Z2444 16),Z6560,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3418,Z7647,Z3418,Z3418⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4758 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1787,Z5605,Z1787,Z1787⟩,⟨(R u116 Z2693 116),(R Z6828 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3715,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,(R Z4814 u8 8),Z927,Z927⟩,⟨(R u116 Z1854 116),Z5715,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2786,(R Z6877 u128 128),Z2786,Z2786⟩⟩,⟨⟨Z184,(R Z4012 u8 8),Z184,Z184⟩,⟨(R Z1199 u119 119),Z4987,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2112,Z6103,Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R Z7187 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z480,Z4304,Z480,Z480⟩,⟨(R u91 Z1388 91),Z5179,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6450 u94 94),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3271,Z7367,Z3271,Z3271⟩⟩,⟨⟨(R u110 Z704 110),Z4608,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1591 91),(R Z5452 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2559,Z6731,Z2559,Z2559⟩,⟨Z3496,(R Z7702 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨(R u91 Z980 91),(R Z4838 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z5751,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z7059,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z4088,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨(R u108 Z2158 108),Z6150,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7239 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),Z5247,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R Z6492 u128 128),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3290,(R Z7513 u94 94),Z3290,Z3290⟩⟩,⟨⟨Z766,Z4676,Z766,Z766⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5507 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2584,Z6755,Z2584,Z2584⟩,⟨Z3551,(R Z7762 u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,(R Z4885 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1985 101),Z5869,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u116 Z2898 116),Z7110,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4160,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1253,Z5105,Z1253,Z1253⟩,⟨(R u108 Z2252 108),(R Z6230 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),(R Z7271 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4472,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u21 Z1462 21),Z5327,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2407,(R (R Z6532 u94 94) u128 128),Z2407,Z2407⟩,⟨Z3359,(R Z7545 u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z793 16),(R Z4734 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1736,Z5550,Z1736,Z1736⟩,⟨(R u116 Z2680 116),Z6796,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4926,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2046,(R Z5987 u94 94),Z2046,Z2046⟩,⟨(R u121 Z2942 121),Z7140,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4239,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1331,Z5142,Z1331,Z1331⟩,⟨(R u108 Z2269 108),(R Z6290 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7338,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z643 u5 5),Z4544,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1519,(R Z5421 u22 22),Z1519,Z1519⟩,⟨(R u110 Z2463 110),Z6590,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3443,Z7655,Z3443,Z3443⟩⟩,⟨⟨(R Z878 u85 85),(R Z4770 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1814,Z5634,Z1814,Z1814⟩,⟨(R u116 Z2697 116),(R Z6834 u94 94),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z932,(R Z4820 u8 8),Z932,Z932⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5728,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2794,Z7041,Z2794,Z2794⟩⟩,⟨⟨Z188,(R Z4032 u8 8),Z188,Z188⟩,⟨Z1208,Z5001,Z1208,Z1208⟩,⟨(R (R Z2138 u44 44) u46 46),Z6114,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2978 121),Z7207,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z484,(R Z4320 u22 22),Z484,Z484⟩,⟨(R u91 Z1392 91),(R Z5211 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z6456,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3275,(R Z7376 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z725 16),Z4624,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1598 91),(R Z5458 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2563 u52 52),(R Z6737 u94 94),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3515,(R (R Z7711 u94 94) u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3792,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,(R Z4852 u8 8),Z995,Z995⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5771,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2859,(R Z7067 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4112,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1240,Z5074,Z1240,Z1240⟩,⟨Z2170,Z6177,Z2170,Z2170⟩,⟨(R Z3074 u52 52),(R (R Z7247 u94 94) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z544 91),Z4412,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z5262,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,(R Z6498 u94 94),Z2385,Z2385⟩,⟨Z3323,(R (R Z7521 u94 94) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z772 u80 80),Z4692,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5514,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2594,(R Z6763 u128 128),Z2594,Z2594⟩,⟨Z3569,(R Z7775 u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3840,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1034 116),Z4905,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1997 101),Z5958,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2917 57),(R Z7118 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u70 Z383 70),Z4180,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5118,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2257 108),Z6246,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),Z7308,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4492,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5340,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2418,Z6537,Z2418,Z2418⟩,⟨Z3386,(R Z7633 u94 94),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z800 16),(R Z4739 u8 8),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R Z1760 u102 102),Z5584,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2685 116),Z6803,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3888,Z161,Z161⟩,⟨(R u55 Z1158 55),Z4946,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z2056,Z5994,Z2056,Z2056⟩,⟨Z2946,Z7149,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z443 65),(R Z4256 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1356 u94 94),Z5147,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2273 108),Z6364,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3221,(R Z7344 u94 94),Z3221,Z3221⟩⟩,⟨⟨Z648,Z4560,Z648,Z648⟩,⟨(R Z1526 u22 22),(R Z5431 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2497 57),Z6617,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3449,Z7664,Z3449,Z3449⟩⟩,⟨⟨Z892,(R Z4785 u8 8),Z892,Z892⟩,⟨Z1819,Z5659,Z1819,Z1819⟩,⟨(R u101 Z2734 101),Z6840,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R Z4825 u8 8),Z936,Z936⟩,⟨(R u108 Z1862 108),Z5736,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2803 u102 102),Z7045,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z192,(R Z4048 u8 8),Z192,Z192⟩,⟨(R (R Z1224 u8 8) u22 22),Z5006,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6124,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2982 121),(R Z7227 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z501,(R Z4332 u22 22),Z501,Z501⟩,⟨(R u27 Z1396 27),Z5223,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2359 110),Z6463,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3279,(R Z7501 u94 94),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z732 16),Z4644,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1614 16),(R Z5463 u22 22),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2570 116),Z6743,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3522,Z7733,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u52 52),(R Z4858 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5782,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 Z2867 55),Z7086,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,⟨Z1244,(R Z5089 u22 22),Z1244,Z1244⟩,⟨(R u108 Z2197 108),Z6196,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3105,Z7254,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z554 91),Z4432,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z5267,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z6504 u94 94),Z2392,Z2392⟩,⟨Z3337,Z7528,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z778 16),Z4708,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5529,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2623 116),Z6769,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3575,Z7809,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z4910,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z2028,Z5963,Z2028,Z2028⟩,⟨(R u121 Z2931 121),(R Z7125 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4196 u22 22),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5124,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),Z6258,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3158,Z7312,Z3158,Z3158⟩⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨Z1503,Z5361,Z1503,Z1503⟩,⟨Z2432,Z6550,Z2432,Z2432⟩,⟨Z3412,(R Z7640 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z830,(R Z4754 u8 8),Z830,Z830⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨(R u116 Z2689 116),Z6820,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3637⟩⟩,⟨⟨⟨Z165,(R Z3980 u8 8),Z165,Z165⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z4955 u22 22),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R Z2060 u102 102),Z6009,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u57 Z2950 57),(R Z7171 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z462,Z4272,Z462,Z462⟩,⟨(R u91 Z1379 91),Z5156,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),Z6370,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3260 u128 128),(R (R Z7352 u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z669 u69 69),Z4576,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1559 27),(R Z5436 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R Z6626 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3472,(R Z7686 u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z908 u22 22),(R Z4795 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1845,Z5689,Z1845,Z1845⟩,⟨(R (R Z2774 u38 38) u53 53),Z6848,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,(R (R Z4803 u8 8) u22 22),Z921,Z921⟩,⟨Z1851,Z5710,Z1851,Z1851⟩,⟨Z2781,Z6860,Z2781,Z2781⟩⟩,⟨⟨Z178,(R Z4000 u8 8),Z178,Z178⟩,⟨(R (R Z1196 u85 85) u119 119),Z4980,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u57 Z2076 57),(R Z6028 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),Z7180,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z472,Z4292,Z472,Z472⟩,⟨(R u91 Z1384 91),Z5172,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2299 u46 46),Z6392,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3268,(R Z7361 u128 128),Z3268,Z3268⟩⟩,⟨⟨Z677,Z4596,Z677,Z677⟩,⟨(R u91 Z1585 91),(R Z5444 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2548,(R Z6705 u128 128),Z2548,Z2548⟩,⟨Z3491,(R (R Z7696 u94 94) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R Z4831 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5748,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u55 Z2815 55),Z7056,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z4076,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨Z1231,Z5039,Z1231,Z1231⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6135,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7235,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z509,(R Z4356 u22 22),Z509,Z509⟩,⟨(R u27 Z1401 27),Z5234,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R Z6489 u128 128),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3284,Z7509,Z3284,Z3284⟩⟩,⟨⟨Z761,Z4664,Z761,Z761⟩,⟨(R u16 Z1626 16),(R Z5491 u22 22),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u116 Z2580 116),Z6752,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3547,Z7745,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3823,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u116 Z1025 116),(R Z4869 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5847,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2875,(R Z7107 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R Z347 u69 69),Z4148,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1250,(R Z5096 u22 22),Z1250,Z1250⟩,⟨Z2222,Z6204,Z2222,Z2222⟩,⟨(R u57 Z3124 57),(R Z7264 u128 128),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4460,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1456 21),(R Z5315 u22 22),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2402,(R (R Z6529 u94 94) u128 128),Z2402,Z2402⟩,⟨Z3353,(R Z7538 u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z787 16),Z4728,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1726,Z5537,Z1726,Z1726⟩,⟨(R u116 Z2676 116),(R Z6778 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z4917,Z1134,Z1134⟩,⟨(R (R Z2037 u8 8) u38 38),Z5984,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z7134,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z406,Z4224,Z406,Z406⟩,⟨Z1326,Z5139,Z1326,Z1326⟩,⟨(R u108 Z2266 108),Z6274,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3181 u46 46),Z7333,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z639 u5 5),Z4532,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1512,Z5381,Z1512,Z1512⟩,⟨(R u16 Z2445 16),Z6570,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3432,Z7649,Z3432,Z3432⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4759 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1788,Z5606,Z1788,Z1788⟩,⟨(R u116 Z2694 116),(R Z6829 u94 94),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,(R Z4815 u8 8),Z929,Z929⟩,⟨(R u108 Z1855 108),Z5716,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2788,(R Z6882 u128 128),Z2788,Z2788⟩⟩,⟨⟨Z185,(R Z4016 u8 8),Z185,Z185⟩,⟨(R (R Z1200 u85 85) u119 119),Z4988,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2117,Z6105,Z2117,Z2117⟩,⟨(R u121 Z2975 121),Z7203,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z481,Z4308,Z481,Z481⟩,⟨(R u91 Z1389 91),Z5180,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6451 u94 94),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3272,(R Z7369 u128 128),Z3272,Z3272⟩⟩,⟨⟨(R u110 (R u70 Z706 70) 110),Z4612,(R u110 (R u70 Z706 70) 110),(R u110 (R u70 Z706 70) 110)⟩,⟨(R u91 Z1592 91),(R Z5454 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,Z6732,Z2560,Z2560⟩,⟨Z3508,(R (R Z7704 u94 94) u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z982 91),(R Z4842 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5752,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z7060,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4096,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1236,Z5063,Z1236,Z1236⟩,⟨(R u110 Z2160 110),Z6158,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7240 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4380,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),Z5258,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z6493 u94 94),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3317,(R Z7514 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z768,Z4680,Z768,Z768⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5508 u22 22),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2586,Z6756,Z2586,Z2586⟩,⟨Z3563,(R Z7767 u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R u116 Z1030 116),(R Z4889 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1986 101),Z5870,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2901,Z7113,Z2901,Z2901⟩⟩,⟨⟨(R Z352 u69 69),Z4164,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5111,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R Z6232 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3138 121),Z7284,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4476,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1467 21),Z5329,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2408,Z6533,Z2408,Z2408⟩,⟨Z3382,Z7558,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4736 u8 8) u22 22),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1737 u38 38),Z5569,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2682 116),Z6797,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3604⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1148,Z4930,Z1148,Z1148⟩,⟨Z2047,(R Z5988 u94 94),Z2047,Z2047⟩,⟨(R u121 Z2943 121),Z7142,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z429,Z4240,Z429,Z429⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨(R u108 Z2270 108),Z6354,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3211,Z7340,Z3211,Z3211⟩⟩,⟨⟨(R Z644 u5 5),Z4548,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1521 u22 22),(R Z5422 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2466 108),(R Z6598 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3445,Z7657,Z3445,Z3445⟩⟩,⟨⟨Z883,(R Z4772 u8 8),Z883,Z883⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨(R u116 Z2698 116),(R Z6836 u94 94),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z4821 u8 8),Z933,Z933⟩,⟨(R u108 Z1859 108),Z5732,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2797,(R Z7042 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z189,(R Z4036 u8 8),Z189,Z189⟩,⟨Z1210,Z5002,Z1210,Z1210⟩,⟨(R (R Z2139 u44 44) u46 46),Z6121,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),Z7210,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z485,(R Z4323 u22 22),Z485,Z485⟩,⟨(R u91 Z1393 91),(R Z5212 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z6458,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3276,Z7389,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z726 16),Z4628,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1603,(R Z5460 u22 22),Z1603,Z1603⟩,⟨(R Z2565 u52 52),Z6738,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3517,(R Z7724 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,(R Z4853 u8 8),Z1001,Z1001⟩,⟨Z1958,Z5772,Z1958,Z1958⟩,⟨(R u55 Z2861 55),Z7083,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4116,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1241,Z5076,Z1241,Z1241⟩,⟨(R Z2193 u44 44),Z6186,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7248,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z546 91),Z4416,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z5264,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z6501 u94 94),Z2388,Z2388⟩,⟨Z3326,Z7522,Z3326,Z3326⟩⟩,⟨⟨(R Z773 u80 80),Z4696,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1659,Z5518,Z1659,Z1659⟩,⟨(R u55 Z2606 55),Z6765,(R u55 Z2606 55),(R u55 Z2606 55)⟩,⟨Z3570,Z7788,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3841,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1035 116),Z4907,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1999 101),Z5960,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2926 57),(R Z7119 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z385,Z4184,Z385,Z385⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5120,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6250 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3149 121),(R Z7309 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4500,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1496 u94 94),Z5341,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2427,Z6538,Z2427,Z2427⟩,⟨Z3388,(R Z7634 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4740 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1761 u102 102),Z5591,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2686 116),(R Z6805 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3890,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1160 21),(R Z4952 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2057,Z5996,Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z7151 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4260,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u94 94),Z5150,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2274 108),Z6365,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3234,(R Z7345 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R Z665 u69 69),Z4564,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1553,(R Z5432 u22 22),Z1553,Z1553⟩,⟨(R u57 Z2503 57),Z6618,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3469,(R Z7666 u128 128),Z3469,Z3469⟩⟩,⟨⟨Z898,(R Z4787 u8 8),Z898,Z898⟩,⟨Z1822,Z5660,Z1822,Z1822⟩,⟨(R (R Z2748 u85 85) u119 119),Z6843,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),(R Z4826 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1863 116),Z5737,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2804 u102 102),Z7048,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z193,Z4052,Z193,Z193⟩,⟨(R (R Z1225 u8 8) u22 22),Z5008,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6126 u94 94),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨Z2998,Z7228,Z2998,Z2998⟩⟩,⟨⟨Z504,(R Z4336 u22 22),Z504,Z504⟩,⟨(R u27 Z1397 27),Z5224,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2367 110),Z6464,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3280,Z7502,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z733 16),Z4648,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u16 Z1620 16),(R Z5469 u22 22),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2573,Z6745,Z2573,Z2573⟩,⟨Z3524,Z7736,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1013 u52 52),(R Z4861 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1962 37),Z5785,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u55 Z2868 55),Z7087,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,⟨Z1245,(R Z5090 u22 22),Z1245,Z1245⟩,⟨(R u108 Z2198 108),Z6198,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3106 57),(R Z7256 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4436,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z5270,Z1447,Z1447⟩,⟨Z2394,(R Z6514 u94 94),Z2394,Z2394⟩,⟨Z3339,(R Z7530 u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z780 16),Z4712,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5530,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2630 116),Z6770,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3578,(R Z7811 u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4911,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R Z2032 u38 38),Z5966,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7127 u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u70 Z392 70),Z4204,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R u108 Z2262 108),Z6261,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3160,Z7315,Z3160,Z3160⟩⟩,⟨⟨Z624,Z4516,Z624,Z624⟩,⟨Z1504,Z5366,Z1504,Z1504⟩,⟨Z2434,Z6557,Z2434,Z2434⟩,⟨Z3413,(R (R Z7642 u94 94) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z833 1),(R Z4755 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1773,Z5601,Z1773,Z1773⟩,⟨(R u116 Z2690 116),Z6821,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3984 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z4956 u22 22),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R Z2061 u102 102),Z6010,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u57 Z2951 57),Z7174,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z463,Z4276,Z463,Z463⟩,⟨(R u91 Z1380 91),Z5158,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z6371,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7353,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R Z670 u69 69),Z4580,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1560 27),(R Z5439 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R Z6628 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3473,(R Z7688 u94 94),Z3473,Z3473⟩⟩,⟨⟨Z910,(R (R Z4799 u8 8) u22 22),Z910,Z910⟩,⟨(R u108 Z1846 108),Z5691,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),Z6851,(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R (R Z4806 u8 8) u22 22),Z922,Z922⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5713,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2783,(R Z6862 u128 128),Z2783,Z2783⟩⟩,⟨⟨Z180,(R Z4004 u8 8),Z180,Z180⟩,⟨(R (R Z1197 u85 85) u119 119),Z4981,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u121 Z2093 121),Z6101,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),Z7183,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z475,Z4296,Z475,Z475⟩,⟨(R u91 Z1385 91),Z5174,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6398 u128 128),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3269,Z7362,Z3269,Z3269⟩⟩,⟨⟨(R u16 Z683 16),Z4600,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1586 91),(R Z5447 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2551,(R Z6706 u128 128),Z2551,Z2551⟩,⟨Z3493,(R Z7697 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),(R Z4834 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z5749,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u55 Z2823 55),(R Z7057 u94 94),(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z4080,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨Z1232,Z5059,Z1232,Z1232⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6136,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7237 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z510,(R Z4360 u22 22),Z510,Z510⟩,⟨(R u27 Z1402 27),Z5235,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R Z2377 u102 102) 110),(R Z6490 u128 128),(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3288,(R Z7511 u128 128),Z3288,Z3288⟩⟩,⟨⟨Z764,Z4668,Z764,Z764⟩,⟨Z1628,(R Z5505 u22 22),Z1628,Z1628⟩,⟨(R u116 Z2581 116),(R Z6753 u94 94),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3548,(R Z7747 u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R Z4877 u8 8),Z1027,Z1027⟩,⟨(R u37 Z1973 37),Z5849,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2879,Z7108,Z2879,Z2879⟩⟩,⟨⟨(R Z348 u69 69),Z4152,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1251,(R Z5099 u22 22),Z1251,Z1251⟩,⟨(R u108 Z2250 108),Z6221,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3132 121),Z7267,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4464,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1457,(R Z5316 u22 22),Z1457,Z1457⟩,⟨Z2404,(R (R Z6530 u94 94) u128 128),Z2404,Z2404⟩,⟨Z3355,Z7541,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z789 16),Z4732,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1734 u38 38),Z5538,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2678 116),Z6794,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1137 70),Z4918,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2044,(R Z5985 u94 94),Z2044,Z2044⟩,⟨(R u121 Z2940 121),(R Z7136 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4228,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5140,Z1329,Z1329⟩,⟨(R u108 Z2267 108),Z6282,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u110 Z3192 110),Z7334,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R Z640 u5 5),Z4536,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1513,(R Z5418 u22 22),Z1513,Z1513⟩,⟨(R u16 Z2455 16),Z6572,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3433,(R Z7651 u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z859 65),(R Z4762 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,Z5607,Z1812,Z1812⟩,⟨(R u116 Z2695 116),(R Z6830 u94 94),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R Z4816 u8 8),Z930,Z930⟩,⟨(R u116 Z1856 116),Z5718,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2790,Z7037,Z2790,Z2790⟩⟩,⟨⟨Z186,(R Z4024 u8 8),Z186,Z186⟩,⟨Z1201,Z4995,Z1201,Z1201⟩,⟨Z2126,Z6106,Z2126,Z2126⟩,⟨(R u121 Z2976 121),(R Z7204 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z482,Z4312,Z482,Z482⟩,⟨(R u91 Z1390 91),(R Z5208 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R Z6452 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3273,Z7372,Z3273,Z3273⟩⟩,⟨⟨(R u110 (R u70 Z715 70) 110),Z4616,(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨(R u91 Z1596 91),(R Z5455 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,Z6734,Z2561,Z2561⟩,⟨Z3509,(R Z7707 u94 94),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z4847 u8 8),Z989,Z989⟩,⟨(R u101 Z1899 101),Z5760,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z7063,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨Z1238,Z5066,Z1238,Z1238⟩,⟨(R u110 Z2161 110),(R Z6166 u128 128),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3052,(R Z7243 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z531 27),Z4384,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z5259,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R Z6494 u94 94),Z2382,Z2382⟩,⟨Z3319,(R Z7517 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z770,Z4684,Z770,Z770⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5509,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2587,Z6759,Z2587,Z2587⟩,⟨Z3564,Z7771,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3835,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1031 116),(R Z4893 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1988 101),Z5871,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u116 Z2904 116),Z7115,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u70 Z380 70),Z4168,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),Z6238,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),(R Z7286 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4480,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1470,Z5337,Z1470,Z1470⟩,⟨Z2414,Z6534,Z2414,Z2414⟩,⟨Z3384,(R Z7560 u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4737 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1752,Z5578,Z1752,Z1752⟩,⟨(R u116 Z2683 116),Z6798,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u21 Z1151 21),(R Z4937 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2054,Z5990,Z2054,Z2054⟩,⟨(R u121 Z2944 121),(R Z7144 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u94 94),Z5145,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2271 108),(R Z6358 u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u55 Z3219 55),(R Z7342 u128 128),(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨Z645,Z4552,Z645,Z645⟩,⟨(R Z1522 u22 22),(R Z5424 u22 22),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z6600 u128 128),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3446,(R Z7659 u128 128),Z3446,Z3446⟩⟩,⟨⟨Z885,(R Z4773 u8 8),Z885,Z885⟩,⟨Z1817,Z5649,Z1817,Z1817⟩,⟨(R u116 Z2699 116),(R (R Z6838 u94 94) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z4822 u8 8),Z934,Z934⟩,⟨(R u116 Z1860 116),Z5734,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2800 u102 102),Z7043,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z190,(R Z4040 u8 8),Z190,Z190⟩,⟨Z1219,Z5003,Z1219,Z1219⟩,⟨(R (R Z2140 u44 44) u46 46),Z6122,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2980 121),Z7212,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z491,(R Z4324 u22 22),Z491,Z491⟩,⟨Z1394,(R Z5220 u22 22),Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z6461,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3277,(R Z7391 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z727 16),Z4636,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1606,(R Z5461 u22 22),Z1606,Z1606⟩,⟨(R Z2567 u52 52),Z6739,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3519,(R (R Z7726 u94 94) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R Z4855 u8 8),Z1003,Z1003⟩,⟨(R u37 Z1959 37),Z5773,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 Z2862 55),(R Z7084 u94 94),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4120,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1242,Z5077,Z1242,Z1242⟩,⟨(R Z2194 u44 44),(R Z6190 u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7249,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z548 91),Z4424,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5265,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R Z6502 u94 94),Z2389,Z2389⟩,⟨Z3327,Z7523,Z3327,Z3327⟩⟩,⟨⟨(R Z774 u80 80),Z4700,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5519,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u55 Z2613 55),Z6767,(R u55 Z2613 55),(R u55 Z2613 55)⟩,⟨Z3572,(R Z7790 u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1036,Z4908,Z1036,Z1036⟩,⟨(R Z2009 u119 119),Z5961,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u57 Z2929 57),(R Z7120 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z386,Z4188,Z386,Z386⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5121,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),Z6254,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3150 121),Z7310,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4504,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5350,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2429,Z6539,Z2429,Z2429⟩,⟨Z3390,(R Z7635 u94 94),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4747 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1762,Z5594,Z1762,Z1762⟩,⟨(R u116 Z2687 116),(R Z6818 u94 94),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3891,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z4953 u22 22),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z2058 u102 102),Z5998,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u57 Z2948 57),Z7164,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z455,Z4264,Z455,Z455⟩,⟨(R u27 Z1377 27),Z5154,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2275 108),Z6366,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7348 u94 94),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R Z666 u69 69),Z4568,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1554 27),(R Z5433 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z6619,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3470,Z7679,Z3470,Z3470⟩⟩,⟨⟨(R Z904 u22 22),(R Z4788 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1825,Z5662,Z1825,Z1825⟩,⟨Z2753,Z6845,Z2753,Z2753⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),(R Z4827 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5745,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2805 u102 102),Z7050,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u70 Z284 70),Z4060,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5017,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u108 Z2145 108),Z6130,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7229,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z506,(R Z4344 u22 22),Z506,Z506⟩,⟨(R u27 Z1398 27),Z5226,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2368 110),Z6474,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3281,Z7503,Z3281,Z3281⟩⟩,⟨⟨(R u16 Z734 16),Z4652,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1621,(R Z5472 u22 22),Z1621,Z1621⟩,⟨Z2577,(R Z6747 u128 128),Z2577,Z2577⟩,⟨Z3525,Z7738,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1014 u52 52),(R Z4862 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1969 37),Z5787,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u55 Z2869 55),Z7090,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,⟨Z1246,(R Z5091 u22 22),Z1246,Z1246⟩,⟨(R u108 Z2201 108),Z6201,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3111 57),Z7257,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4444,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1449 21),Z5276,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2395,(R Z6516 u94 94),Z2395,Z2395⟩,⟨Z3341,Z7531,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z781 16),Z4716,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5532,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2646 u119 119),Z6771,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3579,(R Z7816 u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z4912,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5974,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z7128,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u70 Z395 70),Z4207,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1318,Z5129,Z1318,Z1318⟩,⟨(R u108 Z2263 108),Z6262,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3167,Z7317,Z3167,Z3167⟩⟩,⟨⟨Z628,Z4520,Z628,Z628⟩,⟨Z1506,Z5370,Z1506,Z1506⟩,⟨Z2435,Z6558,Z2435,Z2435⟩,⟨Z3415,Z7643,Z3415,Z3415⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4756 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1774,Z5602,Z1774,Z1774⟩,⟨(R u116 Z2691 116),Z6824,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z3988 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,(R Z4959 u22 22),Z1180,Z1180⟩,⟨(R Z2063 u102 102),Z6011,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u57 Z2952 57),Z7176,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z465,Z4280,Z465,Z465⟩,⟨(R u91 Z1381 91),Z5165,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6372,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3265,Z7354,Z3265,Z3265⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u27 Z1565 27),(R Z5440 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z6678,Z2537,Z2537⟩,⟨Z3475,(R Z7689 u94 94),Z3475,Z3475⟩⟩,⟨⟨Z914,(R (R Z4800 u8 8) u22 22),Z914,Z914⟩,⟨(R u116 Z1847 116),Z5704,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),Z6853,(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z4813 u8 8),Z926,Z926⟩,⟨(R u108 Z1853 108),Z5714,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2784,Z6875,Z2784,Z2784⟩⟩,⟨⟨Z181,(R Z4008 u8 8),Z181,Z181⟩,⟨(R (R Z1198 u85 85) u119 119),Z4985,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u121 Z2106 121),Z6102,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),Z7185,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z478,Z4300,Z478,Z478⟩,⟨(R u91 Z1387 91),Z5175,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6449 u94 94),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3270,Z7365,Z3270,Z3270⟩⟩,⟨⟨(R u70 Z702 70),Z4604,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1590 91),(R Z5451 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,(R Z6707 u128 128),Z2558,Z2558⟩,⟨Z3495,(R Z7700 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z977 91),(R Z4836 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z5750,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 Z2824 55),Z7058,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),Z4084,(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨Z1234,Z5061,Z1234,Z1234⟩,⟨(R u108 Z2157 108),Z6138,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7238 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z511,(R Z4364 u22 22),Z511,Z511⟩,⟨(R u27 Z1403 27),Z5236,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R Z6491 u128 128),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3289,(R Z7512 u94 94),Z3289,Z3289⟩⟩,⟨⟨Z765,Z4672,Z765,Z765⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5506 u22 22),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2583 116),Z6754,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3550,Z7760,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1028 116),(R Z4883 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5851,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u116 Z2897 116),Z7109,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4156,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1252,Z5104,Z1252,Z1252⟩,⟨(R u108 Z2251 108),Z6223,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3136 121),Z7269,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4468,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u21 Z1461 21),(R Z5320 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2406,(R (R Z6531 u94 94) u128 128),Z2406,Z2406⟩,⟨Z3357,Z7543,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z790 16),(R Z4733 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1735 u38 38),Z5540,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2679 116),(R Z6795 u94 94),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1140 70),Z4920,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2045,(R Z5986 u94 94),Z2045,Z2045⟩,⟨(R u121 Z2941 121),Z7137,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4232,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1330,Z5141,Z1330,Z1330⟩,⟨(R u108 Z2268 108),Z6284,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u110 Z3201 110),Z7335,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z642 u5 5),Z4540,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1516,(R Z5420 u22 22),Z1516,Z1516⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6582,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3441,Z7652,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z866 65),(R Z4768 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R u116 Z2696 116),(R Z6831 u94 94),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,(R Z4818 u8 8),Z931,Z931⟩,⟨Z1857,Z5725,Z1857,Z1857⟩,⟨Z2792,Z7039,Z2792,Z2792⟩⟩,⟨⟨Z187,(R Z4028 u8 8),Z187,Z187⟩,⟨Z1206,Z4998,Z1206,Z1206⟩,⟨Z2137,Z6107,Z2137,Z2137⟩,⟨(R u121 Z2977 121),Z7205,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z483,(R Z4316 u22 22),Z483,Z483⟩,⟨(R u91 Z1391 91),(R Z5210 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),Z6454,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3274,Z7374,Z3274,Z3274⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z5457 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2562 u52 52),Z6736,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3512,(R Z7709 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R Z4849 u8 8),Z992,Z992⟩,⟨(R u101 Z1901 101),Z5770,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 (R Z2832 u53 53) 55),Z7065,(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4108,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1239,(R Z5073 u22 22),Z1239,Z1239⟩,⟨(R u110 Z2162 110),Z6170,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7245 u94 94),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z4396,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z5261,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,(R Z6496 u94 94),Z2383,Z2383⟩,⟨Z3321,(R Z7519 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z771 u80 80),Z4688,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5510,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2592,Z6761,Z2592,Z2592⟩,⟨Z3568,Z7773,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3839,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1033 116),Z4904,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1995 101),Z5872,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2909 u119 119) u128 128),(R Z7117 u128 128),(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u70 Z382 70),Z4176,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5117,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),Z6240,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R Z7291 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z605,Z4488,Z605,Z605⟩,⟨(R (R Z1494 u85 85) u94 94),Z5338,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2417,Z6536,Z2417,Z2417⟩,⟨Z3385,(R Z7565 u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4738 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1759 u102 102),Z5579,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2684 116),Z6801,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3619⟩⟩,⟨⟨⟨Z149,Z3883,Z149,Z149⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4939,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z2055,Z5993,Z2055,Z2055⟩,⟨(R u121 Z2945 121),Z7147,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1355 u94 94),Z5146,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2272 108),Z6362,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u55 Z3220 55),(R Z7343 u94 94),(R u55 Z3220 55),(R u55 Z3220 55)⟩⟩,⟨⟨Z647,Z4556,Z647,Z647⟩,⟨(R Z1524 u22 22),(R Z5425 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2490 57),Z6610,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3447,Z7662,Z3447,Z3447⟩⟩,⟨⟨Z887,(R Z4774 u8 8),Z887,Z887⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z6839,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z4823 u8 8),Z935,Z935⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5735,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2802 u102 102),Z7044,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z191,(R Z4044 u8 8),Z191,Z191⟩,⟨(R (R Z1222 u8 8) u22 22),Z5005,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2141 u44 44),Z6123,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2981 121),(R Z7214 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z497,(R Z4328 u22 22),Z497,Z497⟩,⟨(R u27 Z1395 27),(R Z5221 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2358 110),Z6462,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3278,(R Z7396 u128 128),Z3278,Z3278⟩⟩,⟨⟨(R u16 Z728 16),Z4640,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1609 16),(R Z5462 u22 22),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u116 Z2568 116),Z6740,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3521,(R (R Z7731 u94 94) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3813,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1006,(R Z4857 u8 8),Z1006,Z1006⟩,⟨(R u37 Z1960 37),Z5778,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u55 Z2863 55),Z7085,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨(R Z326 u5 5),Z4123,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1243,Z5080,Z1243,Z1243⟩,⟨(R Z2195 u44 44),Z6194,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7252,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z550 91),Z4428,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z5266,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2391,(R Z6503 u94 94),Z2391,Z2391⟩,⟨Z3331,Z7526,Z3331,Z3331⟩⟩,⟨⟨(R Z775 u80 80),Z4704,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5521,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2618 u52 52),(R Z6768 u94 94),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3574,(R Z7795 u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4909,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2011,Z5962,Z2011,Z2011⟩,⟨(R u121 Z2930 121),(R Z7123 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z389,Z4192,Z389,Z389⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5123,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),Z6256,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3155,Z7311,Z3155,Z3155⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨Z1501,Z5352,Z1501,Z1501⟩,⟨Z2430,Z6540,Z2430,Z2430⟩,⟨Z3403,(R Z7638 u94 94),Z3403,Z3403⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4752 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1763 u102 102),Z5598,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2688 116),Z6819,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3976 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1162 21),(R Z4954 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2059 u102 102),Z6000,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u57 Z2949 57),(R Z7166 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z459,Z4268,Z459,Z459⟩,⟨(R u91 Z1378 91),Z5155,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z6369,Z2276,Z2276⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7350 u94 94),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4572,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1558 27),(R Z5434 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),Z6620,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3471,(R Z7681 u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z906 u22 22),(R Z4792 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨Z2764,(R Z6847 u128 128),Z2764,Z2764⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z947 27),(R Z4828 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1878 37),Z5746,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u55 Z2811 55),(R Z7052 u128 128),(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4064 u22 22),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1229,Z5020,Z1229,Z1229⟩,⟨(R u110 Z2150 110),Z6133,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7230,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z507,(R Z4348 u22 22),Z507,Z507⟩,⟨(R u27 Z1399 27),Z5230,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2371 110),Z6482,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3282,Z7504,Z3282,Z3282⟩⟩,⟨⟨Z738,Z4656,Z738,Z738⟩,⟨(R u16 Z1622 16),(R Z5488 u22 22),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u116 Z2578 116),Z6748,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3545,(R Z7740 u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1018,(R Z4864 u8 8),Z1018,Z1018⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5788,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2873,Z7092,Z2873,Z2873⟩⟩,⟨⟨Z335,Z4140,Z335,Z335⟩,⟨Z1247,(R Z5092 u22 22),Z1247,Z1247⟩,⟨(R u108 Z2203 108),Z6202,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3112 57),Z7260,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨Z1450,Z5297,Z1450,Z1450⟩,⟨Z2398,(R Z6522 u94 94),Z2398,Z2398⟩,⟨Z3351,Z7534,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z783 16),Z4720,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5535,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2674 116),Z6774,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3589,(R Z7847 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4914,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5976,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z7129,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z398,Z4212,Z398,Z398⟩,⟨Z1319,Z5131,Z1319,Z1319⟩,⟨(R u108 Z2264 108),Z6263,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3173,(R Z7319 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z634,Z4524,Z634,Z634⟩,⟨Z1507,Z5371,Z1507,Z1507⟩,⟨Z2443,Z6559,Z2443,Z2443⟩,⟨Z3417,Z7644,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z840 1),(R Z4757 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1775,Z5604,Z1775,Z1775⟩,⟨(R u116 Z2692 116),Z6826,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3642⟩⟩,⟨⟨⟨Z174,(R (R Z3992 u8 8) u22 22),Z174,Z174⟩,⟨Z1182,Z4968,Z1182,Z1182⟩,⟨(R u57 Z2067 57),Z6018,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z7178,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z469,Z4284,Z469,Z469⟩,⟨(R u91 Z1382 91),Z5168,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),Z6381,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3266,Z7357,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z672 16),Z4588,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1580 91),(R Z5441 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z6686 u128 128),Z2541,Z2541⟩,⟨Z3488,(R Z7692 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z918,(R (R Z4801 u8 8) u22 22),Z918,Z918⟩,⟨(R u108 Z1849 108),Z5708,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R Z6855 u128 128),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40650 ok40650)
