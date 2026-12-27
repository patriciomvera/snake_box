import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s40552 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424567) (lf 1153018270220681264) (lf 155655)) (node (lf 26940786647049) (lf 1026906486611935260) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 6862999537914772619308) (lf 745551) (lf 745551)) (node (lf 139104127590605) (lf 7986610236) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720901) (lf 3244399) (lf 9445804944504986124382) (lf 86321394720901)) (node (lf 7449485359) (lf 1117015862554853472) (lf 7449485359) (lf 7449485359)) (node (lf 14967038151) (lf 1135017069340753972) (lf 14967038151) (lf 14967038151)) (node (lf 8389566565) (lf 8191047997842755108872) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 109964250284060) (lf 1677910025) (lf 1677910025)) (node (lf 134152566751396) (lf 9150341751067296202780) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103322218653) (lf 1117019164847833190) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 8781388846397831544844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362313753) (lf 1135014321366990912) (lf 4362313753) (lf 4362313753)) (node (lf 68723570810909) (lf 9371720695450234617886) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 891811141905858572) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 8781541976481743814682) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1153030364848504892) (lf 11074084997)) (node (lf 792726454291169416) (lf 1026913083681701928) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738445) (lf 8486367059599694495788) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538181550126) (lf 990900781685899334) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 13892968593) (lf 3375485) (lf 13892968593) (lf 13892968593)) (node (lf 11215908654132681343016) (lf 900805697581842456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711852233) (lf 1008916280176803898) (lf 16711852233) (lf 16711852233)) (node (lf 1040503) (lf 8191147077034557440008) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 878307491728326696) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 6862999529118679597084) (lf 2023575) (lf 2023575)) (node (lf 52232909938719) (lf 9298276029010826690656) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358887615) (lf 1152998479011217420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 1117009268907638868) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 6641602578033813061672) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 1071955127001006092) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195149) (lf 8117360116132747804708) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3244369) (lf 990900775847329862) (lf 1630343)) (node (lf 3288703013) (lf 864790094165835828) (lf 3288703013) (lf 3288703013)) (node (lf 184724396580942) (lf 9298167914032467279916) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 135805524607056) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570256915) (lf 107214061830190) (lf 5570256915) (lf 5570256915)) (node (lf 97318390276241) (lf 7084360455804573614104) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869851) (lf 1117002671636545600) (lf 6241869851) (lf 6241869851)) (node (lf 8523833451) (lf 9445624753240890982408) (lf 8523833451) (lf 8523833451))) (node (node (lf 237581) (lf 1116999921515298860) (lf 237581) (lf 237581)) (node (lf 16711688377) (lf 8412580074508629049372) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 806234502379896840) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590881) (lf 8707863078881247084556) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229436579) (lf 131956831969382) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 8264952085320225423400) (lf 8657575997) (lf 8657575997)) (node (lf 197920146898984) (lf 1112485875990003748) (lf 197920146898984) (lf 197920146898984)) (node (lf 3277083) (lf 8781541981979301953572) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261111941) (lf 3162463) (lf 1062970465587003472) (lf 110512261111941)) (node (lf 59927477723173) (lf 131954281414720) (lf 59927477723173) (lf 59927477723173)) (node (lf 696403) (lf 7084387492795500675124) (lf 696403) (lf 696403)) (node (lf 2007251) (lf 6051162634893771505672) (lf 2007251) (lf 2007251))) (node (node (lf 1677910023) (lf 878300893584719896) (lf 1677910023) (lf 1677910023)) (node (lf 483379) (lf 6346391615862070296604) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 9298276011418640646208) (lf 1810525) (lf 1810525)) (node (lf 70926889607261) (lf 6493947545257412608012) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 9371954881531346681884) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490653) (lf 1071955126732570632) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224751809) (lf 792718202181648410) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154452519) (lf 109961364504600) (lf 3154452519) (lf 3154452519)) (node (lf 2654308) (lf 1135017068535447592) (lf 2654308) (lf 2654308)) (node (lf 1639370194860933164) (lf 1112497971423395888) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3195179) (lf 891809487940714544) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 9445723854422925869104) (lf 1106053)) (node (lf 3825606697) (lf 1144000076923781148) (lf 3825606697) (lf 3825606697)) (node (lf 1695949) (lf 8486313016404165951532) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 122057803939900) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049477) (lf 3391859) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 131956697333860) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255893) (lf 1080987067951611956) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 738665109706276872) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893321) (lf 131954482839580) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 7084324429206577840156) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 139654084493438) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609606910172) (lf 792710505600253964) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1297071879068287000) (lf 123158725681248) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 95509714816837451367415836) (lf 8264979101420431556638) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497681061) (lf 76973800554508) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 1062934181703188506) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 130849266335804) (lf 1543577607)) (node (lf 3959808045) (lf 1134999474738790440) (lf 3959808045) (lf 3959808045)) (node (lf 5436465223) (lf 9371810775139363586092) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 1062958375723958342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113261375897744) (lf 3539325) (lf 113261375897744) (lf 113261375897744)) (node (lf 1369129474381414440) (lf 6420223625954293252120) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101141145) (lf 1117002671233892410) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 891787497708158984) (lf 2089207) (lf 2089207))) (node (node (lf 981886983818403986) (lf 1008913530189774888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 8412526031313100505116) (lf 8120639541) (lf 8120639541)) (node (lf 105784551419033653416149022) (lf 1117024664285020260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106334) (lf 8707754992490189996044) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 1117010368419266646) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 8264916056523206393896) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 806234503587856410) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 9445525689442251440164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 1153030364848586822) (lf 22541666164743)) (node (lf 4094009381) (lf 131953476108340) (lf 4094009381) (lf 4094009381)) (node (lf 22549364817) (lf 9298185928430976794668) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363505) (lf 999920075568562268) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 945853788618670227) (lf 13423370384) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030833297) (lf 9297969744653746339864) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255135771) (lf 9371900858127027437632) (lf 8255135771) (lf 8255135771)) (node (lf 8255135803) (lf 1071931485487497224) (lf 8255135803) (lf 8255135803))) (node (node (lf 6241361933) (lf 1116999921649516590) (lf 6241361933) (lf 6241361933)) (node (lf 9150449853405299277976) (lf 9371810766343270563868) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 98415417982984) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680482238152835136) (lf 9445795892225754628108) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 99517145063557) (lf 138554572824700) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197744817) (lf 8412553059507934543912) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255299691) (lf 90165322604580) (lf 8255299691) (lf 8255299691)) (node (lf 3211553) (lf 1062939679261327396) (lf 3211553) (lf 3211553)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 1071978764487606352) (lf 110512261243017)) (node (lf 130304007577765) (lf 123158725263456) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 9297996781644673400884) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 630578719991365640) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 8264852999531353325596) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 1144030867007455316) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 8117261023746805940236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375596055) (lf 1008913531397734458) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860085) (lf 1080990364875931676) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 1153057303420731400) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250849) (lf 8781442897289941483546) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745435815) (lf 1035911486843437080) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762757849094) (lf 9371954888128416448552) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507057873125) (lf 135801497845808) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326251) (lf 1062946276330930224) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 8781713125362212110384) (lf 1204359)) (node (lf 92919941079177) (lf 1144001176435408926) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 900822191598682156) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 129750358917180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 136355549151352) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 9371972909123995729972) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 8191093033839028895752) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 878307491057238046) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564851) (lf 1080958479038251036) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 1080987070099095636) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023825007) (lf 8781442889593360089100) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1297089473536032792) (lf 136352865214584) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592303) (lf 1026930676807270430) (lf 4362592303) (lf 4362592303)) (node (lf 129757741858980) (lf 990868891822161932) (lf 129757741858980) (lf 129757741858980)) (node (lf 3408135) (lf 8781641055673546145818) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 1071977664975962172) (lf 4765048839)) (node (lf 3959808035) (lf 109962706681900) (lf 3959808035) (lf 3959808035)) (node (lf 7449731143) (lf 131954818514988) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 1153030368271532102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1080956279746527256) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008923978503880856) (lf 1080987068354265146) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 1062924286098374664) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378253) (lf 1135014319756378152) (lf 1946378253) (lf 1946378253)) (node (lf 8120639529) (lf 7084387479601361141788) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 1144050660901109880) (lf 140202833862815) (lf 140202833862815)) (node (lf 9408965512754617893054) (lf 999876089399083020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923201055662114) (lf 1117015865977405536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325167) (lf 900815594260381736) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 891811142845382682) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277077) (lf 999889283538452516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972293469052934) (lf 3391835) (lf 9445723866517553774662) (lf 1188972293469052934)) (node (lf 7315365933) (lf 1008908580776837178) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 9372062976718496792620) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837104) (lf 1062971565836959838) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5704491033) (lf 125357412974692) (lf 5704491033) (lf 5704491033)) (node (lf 132504104607889) (lf 7822284261949826400280) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846135515) (lf 1080987068756918336) (lf 16846135515) (lf 16846135515)) (node (lf 16980598971) (lf 8781641045777941495816) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241624093) (lf 109964250480692) (lf 6241624093) (lf 6241624093)) (node (lf 8254873627) (lf 1117002669220626460) (lf 8254873627) (lf 8254873627)) (node (lf 6510338129) (lf 135798813491208) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002337) (lf 7305649328194964455450) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229502117) (lf 1144052856904466556) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 1080969474959999016) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 990890335318802468) (lf 16040960235) (lf 16040960235)) (node (lf 3326241) (lf 8707854084876131860516) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7379454317793297612932) (lf 3178861) (lf 1153052355081388112) (lf 7379454317793297612932)) (node (lf 129754184655012) (lf 136352864796792) (lf 129754184655012) (lf 129754184655012)) (node (lf 52232641470535) (lf 8265006135112823734324) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 8781280757807751200776) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 131954482806808) (lf 10671546515) (lf 10671546515)) (node (lf 4094074917) (lf 6641584557038233780252) (lf 4094074917) (lf 4094074917)) (node (lf 123709890978005) (lf 1135030264822464608) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672121417788) (lf 9445426597056309575692) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14966579355) (lf 1144021520219095098) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977645) (lf 9298275991627431346204) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 738667308125552652) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700960) (lf 990876586591354906) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11745419399) (lf 756690508969213980) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 1135039058768003112) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307900350637) (lf 1112511165563125808) (lf 130307900350637) (lf 130307900350637)) (node (lf 3211569) (lf 8191246178216592326704) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 990900775847247932) (lf 1597587)) (node (lf 101716168319113) (lf 864783497096069160) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 9297996777246626889772) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 140749501890620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671497351) (lf 3449251) (lf 10671497351) (lf 10671497351)) (node (lf 26941189365801) (lf 6346382606463792283672) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868569) (lf 1080969476167958586) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 792708305234821128) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426366930962) (lf 1116999920575774750) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564823) (lf 7084333436405832597532) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 1080990369439334496) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 990868890009960460) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 811043) (lf 1008922877850550356) (lf 811043) (lf 811043)) (node (lf 8523341883) (lf 9371954882630858309662) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1062926485121556492) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 9445795899922336022554) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 1153043558988234812) (lf 11208302727)) (node (lf 1342130966965370924) (lf 1135001673762045996) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695943) (lf 8265096202707324796972) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017742) (lf 135804584968272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 188435) (lf 107212585435160) (lf 188435) (lf 188435)) (node (lf 106114751783057) (lf 6862963498122637312024) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867118911640) (lf 954873085050912832) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1153058410315284664) (lf 8117459179931387346952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093878299) (lf 878307491996762156) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 630578722608611336) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841345) (lf 8191345237617185357836) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517145063587) (lf 131956697751652) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592305) (lf 9150368779262130241576) (lf 4362592305) (lf 4362592305)) (node (lf 8121016361) (lf 1062947928685772826) (lf 8121016361) (lf 8121016361)) (node (lf 3326231) (lf 891802891542118436) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001325703) (lf 3195229) (lf 8781713137456840015942) (lf 92919001325703)) (node (lf 33538393350157) (lf 109964048859200) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 1080969475362652206) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 1112519965682810988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243039678521868306) (lf 138551552508028) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 8855301943827497320592) (lf 1080987066072563736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070875) (lf 1080989267780206656) (lf 14967070875) (lf 14967070875)) (node (lf 16846250171) (lf 8781713103371979554824) (lf 16846250171) (lf 16846250171))) (node (node (lf 14765236378) (lf 1026927929504596020) (lf 14765236378) (lf 14765236378)) (node (lf 1126004372998078618) (lf 8412724189696705167388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 1062924286098300936) (lf 8657838173) (lf 8657838173)) (node (lf 141304358904033) (lf 8707601877799440515098) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412490009117514285188) (lf 774702708455473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1026930677478359080) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 1112518861339328548) (lf 16846282987) (lf 16846282987)) (node (lf 3260709) (lf 8781650068370359042084) (lf 3260709) (lf 3260709)))) (node (node (node (lf 17985404941) (lf 3309933) (lf 8781713149551467921500) (lf 17985404941)) (node (lf 1062946280693858444) (lf 1144031962760986710) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856248573974) (lf 9298023803242437673012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 693629113432489992) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 878288799225069596) (lf 14429642887) (lf 14429642887)) (node (lf 134702591025317) (lf 8264898035527627112476) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103053766813) (lf 1117018065336205412) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 738667310071709708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509813789) (lf 1026927930309902400) (lf 6509813789) (lf 6509813789)) (node (lf 68723839311917) (lf 6641602572536254922782) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 806241099718197260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770504547611443392) (lf 891797393983979546) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1384489) (lf 864776900026302492) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 7084333445201925619756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057823917) (lf 1153019922709741616) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391797) (lf 990888681219424304) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286727) (lf 3506487) (lf 8191345257408394657840) (lf 286727)) (node (lf 3288670245) (lf 1035913685866692636) (lf 3288670245) (lf 3288670245)) (node (lf 876623) (lf 7084360466799689891884) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 16576544828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 3285391) (lf 9445804952201567518828) (lf 95117487743109)) (node (lf 7449600047) (lf 1135030261064368224) (lf 7449600047) (lf 7449600047)) (node (lf 14967038103) (lf 1144024268595511348) (lf 14967038103) (lf 14967038103)) (node (lf 8389566549) (lf 8707556831907562078216) (lf 8389566549) (lf 8389566549))) (node (node (lf 204809) (lf 954870333855924252) (lf 204809) (lf 204809)) (node (lf 516119) (lf 9297915703657241051164) (lf 516119) (lf 516119)) (node (lf 139103053717661) (lf 1144040762612105318) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 9445471633052583362572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509797401) (lf 1144021520621748288) (lf 6509797401) (lf 6509797401)) (node (lf 68723570745373) (lf 6862999530218191224862) (lf 68723570745373) (lf 68723570745373)) (node (lf 958565) (lf 1112497969007476748) (lf 958565) (lf 958565)) (node (lf 3252619) (lf 9445624763136495632410) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 120952453726268) (lf 11074117765)) (node (lf 828755251310133384) (lf 1035920282936459304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480269) (lf 1080969475228434476) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735787) (lf 1112510067527876678) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95668115996806) (lf 3391869) (lf 95668115996806) (lf 95668115996806)) (node (lf 1369121227842879528) (lf 8412417942723020161048) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295834777) (lf 1026930678686318650) (lf 14295834777) (lf 14295834777)) (node (lf 974951) (lf 8707655911099364409352) (lf 974951) (lf 974951))) (node (node (lf 837756402579759250) (lf 109964250382376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 7084360458003596869660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451359) (lf 9372063005305799114848) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578824415) (lf 891789697402585100) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528088969251) (lf 1135023667417153620) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 6862963506918730334248) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 1112519959240359948) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244301) (lf 8191147092427720228900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 999907975236288582) (lf 13355901063)) (node (lf 4094042157) (lf 109963243552820) (lf 4094042157) (lf 4094042157)) (node (lf 184724396580942) (lf 9371954890327439704108) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 130853897093200) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 107214464483380) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 900818891721572376) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087635) (lf 1144024269400817728) (lf 6376087635) (lf 6376087635)) (node (lf 8523833435) (lf 990866690986868744) (lf 8523833435) (lf 8523833435))) (node (node (lf 499741) (lf 1135014320024813612) (lf 499741) (lf 499741)) (node (lf 12416524441) (lf 1080969474154692636) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 738665113665699848) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590849) (lf 8781650055176219508748) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413531813) (lf 1117019164512288870) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543153) (lf 1080962877890134056) (lf 4362543153) (lf 4362543153)) (node (lf 1925227) (lf 98417297031204) (lf 1925227) (lf 1925227)) (node (lf 3293467) (lf 9445624768634053771300) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92919001391241) (lf 3211615) (lf 1071977664975962192) (lf 92919001391241)) (node (lf 59926403915789) (lf 1116998270368809024) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 900822192135553076) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 878304192119652376) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 6641539521041959993372) (lf 417811) (lf 417811)) (node (lf 51133398294557) (lf 9372062987713613070400) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492573) (lf 693631312455745548) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080595991) (lf 878307492936286266) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311931) (lf 8486529180390187106332) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 1071931486091722760) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686305) (lf 8117360110635189665818) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6912548903) (lf 954846693550620696) (lf 6912548903) (lf 6912548903)) (node (lf 21744091220) (lf 1144024267790204968) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399517228) (lf 96762392371248) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3244331) (lf 96762392444976) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 8707863098672456384560) (lf 1204357)) (node (lf 3288670217) (lf 756691608480841758) (lf 3288670217) (lf 3288670217)) (node (lf 1679555) (lf 9150395803058917769260) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 135804584968252) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093893) (lf 3424627) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 1117018061578109028) (lf 12819243183) (lf 12819243183)) (node (lf 14430150857) (lf 9150593965840568942644) (lf 14430150857) (lf 14430150857)) (node (lf 16712114405) (lf 7305649318299359805448) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 1116999920441557020) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 900814493943431196) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 1135043458961997944) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548161054703836) (lf 8117360102938608271372) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089471254331416) (lf 125357748936804) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 95509714830349899516968988) (lf 9371783745845017919518) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134706081079461) (lf 135799081926668) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326211) (lf 1071941381092147226) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 140746078945340) (lf 2617319431)) (node (lf 7181033517) (lf 810742500590780460) (lf 7181033517) (lf 7181033517)) (node (lf 6376005711) (lf 1008916279237279788) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 1112518863621029958) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113261375897734) (lf 3359103) (lf 113261375897734) (lf 113261375897734)) (node (lf 97318524526761) (lf 6641584554839210524696) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950489) (lf 1135017069743407162) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 74772159889416) (lf 2023655) (lf 2023655))) (node (node (lf 981886983952621714) (lf 1026927928699289640) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 1080962877084827676) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 1144046262049292388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106302) (lf 8781541968785162420236) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 1026943873429831776) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 8412490009113151242280) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 806241100657721370) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178773) (lf 891802890870947876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188972293469052934) (lf 3408215) (lf 8191345269503022563398) (lf 1188972293469052934)) (node (lf 3020201997) (lf 1116991673299042356) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 1080990365949673516) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 1112518865097424988) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5704458259) (lf 116561319952468) (lf 5704458259) (lf 5704458259)) (node (lf 106114751733905) (lf 7084387477402337886232) (lf 106114751733905) (lf 106114751733905)) (node (lf 104576584825608357357961242) (lf 1080981571198697536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114833147) (lf 1152996279988125704) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 1135014320159031342) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 1026930676673052700) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 891811141637423112) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680481138641207360) (lf 9445804899425009385484) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 125906229469349) (lf 139654084452478) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 1080966176425066536) (lf 141300197695665) (lf 141300197695665)) (node (lf 909419) (lf 98417297195044) (lf 909419) (lf 909419)) (node (lf 3244321) (lf 1071946878650286116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 6198790635083801870468) (lf 3309923) (lf 1153043558988234832) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 125357748519012) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443482325) (lf 900825490670485556) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 8117197971152999383048) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 963877532842246168) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 9371657643955939688476) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 1144031966519083094) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 8191048000041778364428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6375858207) (lf 1026927929907249210) (lf 6375858207) (lf 6375858207)) (node (lf 33539064438813) (lf 9150620974244193681436) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913024035) (lf 693631311851765772) (lf 6913024035) (lf 6913024035)) (node (lf 141303956250817) (lf 9445525683944693301274) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15503532199) (lf 131951597060120) (lf 15503532199) (lf 15503532199)) (node (lf 1468229558850871302) (lf 1080989266169593896) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104396091627) (lf 990890336124108848) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 1071953475719888944) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3326269) (lf 9445795912016963928112) (lf 1335431)) (node (lf 97318121824393) (lf 774711504548495400) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 8264979109117012951084) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 135805524607036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583343) (lf 1135043455203901560) (lf 16040583343) (lf 16040583343)) (node (lf 15101255833) (lf 1135039059573309492) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 8707601867903835865096) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404224882845128286226) (lf 109964250300446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466535) (lf 9150359765465805717532) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 1080987070233313366) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 9445525676248111906828) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 138551888470140) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 1117002669354844190) (lf 4362592287) (lf 4362592287)) (node (lf 134155788370084) (lf 1112510063635562508) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178761) (lf 8707863086577828479002) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9666409167489918369799) (lf 3195211) (lf 1153042459476590652) (lf 9666409167489918369799)) (node (lf 7181131823) (lf 1008900884195442732) (lf 7181131823) (lf 7181131823)) (node (lf 7449862223) (lf 1117002670294368300) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 1153057307581481030) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 9150341748868272947224) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253227672) (lf 9150593969139103825978) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018101) (lf 1071931485487333384) (lf 17249018101) (lf 17249018101))) (node (node (lf 4093878299) (lf 1144021519011135528) (lf 4093878299) (lf 4093878299)) (node (lf 8120639513) (lf 900822190524940316) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 1144052859924365436) (lf 140202699612375) (lf 140202699612375)) (node (lf 2105473) (lf 1062926485121794060) (lf 2105473) (lf 2105473))) (node (node (lf 10773348927599370608674) (lf 1135030264486920288) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325151) (lf 7822203205952626606120) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 1112497969947000858) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293461) (lf 1062939679261163556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 145138219417609) (lf 3440987) (lf 8707863110767084290118) (lf 145138219417609)) (node (lf 7315234829) (lf 1026922979286351930) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 9372080991117006307372) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541424) (lf 1112518865231642718) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5704687641) (lf 126456924602470) (lf 5704687641) (lf 5704687641)) (node (lf 7084346957107568115856) (lf 9298023787849274884120) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853147) (lf 9150593972437638709312) (lf 14832853147) (lf 14832853147)) (node (lf 17114816747) (lf 9445723832432693313544) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569869) (lf 954870335466537012) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 1135017067730141212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 990890333439754248) (lf 8657838175) (lf 8657838175)) (node (lf 141304359002305) (lf 738675006653104154) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229436549) (lf 702645114417414168) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922736) (lf 9150449844055423057960) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726115) (lf 1112510065246175268) (lf 15906726115) (lf 15906726115)) (node (lf 3178789) (lf 8781641061171104284708) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793767399558) (lf 3195245) (lf 8707863122861712195676) (lf 7379454317793767399558)) (node (lf 1062946280693858444) (lf 138551888052348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 8412580087702768582708) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 9445363544462503018504) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 7852236853) (lf 6862945485923151052828) (lf 7852236853) (lf 7852236853)) (node (lf 139103322218715) (lf 1144037464077221984) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 6493992581253686394892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14966579351) (lf 109964250579008) (lf 14966579351) (lf 14966579351)) (node (lf 35738221977629) (lf 9372062967922403770396) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 806234502648332300) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171700928) (lf 1062934181703024666) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503581351) (lf 774704907478728732) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520135) (lf 9298275998224501112872) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639725) (lf 1062947930162167856) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244337) (lf 8707755012281399296048) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 999907975236206652) (lf 1597603)) (node (lf 101716705222793) (lf 109962438246440) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 900825490133614636) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 140754065293372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11745239175) (lf 3539321) (lf 11745239175) (lf 11745239175)) (node (lf 35737416622125) (lf 6641530511643681980440) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101239497) (lf 9150449853951027707962) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 7305703361494888349704) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421711769747) (lf 1144021518340046878) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023615) (lf 900815593455075356) (lf 2023615) (lf 2023615)) (node (lf 69825498701903) (lf 1117024664016584800) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304358985967) (lf 999876089398919180) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11208532131) (lf 1026937276360065108) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 1144046257351671838) (lf 4228243487) (lf 4228243487)) (node (lf 6913024071) (lf 1062947927746248716) (lf 6913024071) (lf 6913024071)) (node (lf 3293449) (lf 792723698397610020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 1071986461069115452) (lf 13355786375)) (node (lf 1342130966965354530) (lf 864786795630952494) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16040845519) (lf 9298113870836938735660) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 129749620490291) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 221203) (lf 107212853870620) (lf 221203) (lf 221203)) (node (lf 132504104607919) (lf 7084324427007554584600) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 1008916280579457088) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 8191246156226359771144) (lf 2056315) (lf 2056315))) (node (node (lf 6241361947) (lf 109964250415148) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 900825489059872796) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 1112466082901360648) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808609) (lf 8707854071681992327180) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 8657575999) (lf 6862999535715749363752) (lf 8657575999) (lf 8657575999)) (node (lf 8120999977) (lf 1071955127940530202) (lf 8120999977) (lf 8120999977)) (node (lf 3162395) (lf 8117459195324550135844) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110511187370119) (lf 3277149) (lf 9445795924111591833670) (lf 110511187370119)) (node (lf 59927477755949) (lf 1008911879311720512) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 1008916279371497518) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 1153051255569743923) (lf 2023669) (lf 2023669))) (node (node (lf 1243039680132513810) (lf 139651064135806) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 8855301943827497287824) (lf 1080989265095852056) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698569883) (lf 1117024661869101120) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 9445795890026731372552) (lf 16846119099) (lf 16846119099))) (node (node (lf 120956816408716) (lf 131954483036212) (lf 120956816408716) (lf 120956816408716)) (node (lf 137451504287898) (lf 1080987066340999196) (lf 137451504287898) (lf 137451504287898)) (node (lf 8657838161) (lf 1062947927477813256) (lf 8657838161) (lf 8657838161)) (node (lf 141304358904001) (lf 8781388854094412939290) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8412526037914533249156) (lf 810731505474502680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1035937876733116456) (lf 1728707) (lf 1728707)) (node (lf 1126030764565946594) (lf 98418102337584) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3309861) (lf 9445732855025110859812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 17985536013) (lf 3342701) (lf 9445795936206219739228) (lf 17985536013)) (node (lf 1433647) (lf 1026943870007279712) (lf 1433647) (lf 1433647)) (node (lf 14967038163) (lf 9371810779537410097204) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 7305604282303086018568) (lf 8389599349) (lf 8389599349))) (node (node (lf 7895918115861830975622) (lf 878294296783290396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101167217918116) (lf 8412471988117571960860) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709890928797) (lf 1135032463845720164) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719085) (lf 8117306059743079727116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362330137) (lf 1035935129564659776) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311901) (lf 7084324430306089467934) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1112485874379390988) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 8117459189826991996954) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2751782949) (lf 109961632940060) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 900815594528817196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091597) (lf 108863664209980) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522869) (lf 999895880608383024) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 8707854091473201627184) (lf 286739)) (node (lf 3825541157) (lf 131951865495580) (lf 3825541157) (lf 3825541157)) (node (lf 876635) (lf 900818893063749676) (lf 876635) (lf 876635)) (node (lf 130307497500845) (lf 120958292295740) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567662002214) (lf 1144037460319125600) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430036119) (lf 8412724202890844700724) (lf 14430036119) (lf 14430036119)) (node (lf 8389566517) (lf 8781343808202534502408) (lf 8389566517) (lf 8389566517))) (node (node (lf 466969) (lf 1008913529384468508) (lf 466969) (lf 466969)) (node (lf 93696104730989123072213014) (lf 6641602571436743295004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053652125) (lf 136355549610104) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975724) (lf 792710504258076684) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6510092317) (lf 116561655914580) (lf 6510092317) (lf 6510092317)) (node (lf 95507501207548606221221916) (lf 7084360459103108497438) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 827429) (lf 76971183071244) (lf 827429) (lf 827429)) (node (lf 3260675) (lf 990876586591518746) (lf 3260675) (lf 3260675)))) (node (node (node (lf 90169349832837) (lf 3293509) (lf 122052099571772) (lf 90169349832837)) (node (lf 828759099802173576) (lf 131952670801960) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129757137707148) (lf 9150449846254446313516) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507192090799) (lf 999907980940656710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113260302041222) (lf 3416479) (lf 113260302041222) (lf 113260302041222)) (node (lf 1369129474381430828) (lf 9150287705672744402968) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711852185) (lf 1035937877941076026) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 8781442887394336833544) (lf 974935) (lf 974935))) (node (node (lf 981871590655615122) (lf 954870334661230632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 900818891990007836) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 9372081019704308629600) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824383) (lf 8117459182130410602508) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 55528894275619) (lf 1144030866671910996) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 7084324435803647606824) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 1153019920293822476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260685) (lf 8707655926492527198244) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 1062958370958999622) (lf 13356032135)) (node (lf 3288702989) (lf 1008905282241953844) (lf 3288702989) (lf 3288702989)) (node (lf 22549241934) (lf 8486529189186280128556) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363565) (lf 135805658841168) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 107214867136570) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8412526029114077249560) (lf 106114751766673) (lf 106114751766673)) (node (lf 8255168603) (lf 8265096213702441074752) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 999873890375827464) (lf 8523833403) (lf 8523833403))) (node (node (lf 761885) (lf 878307492130979886) (lf 761885) (lf 761885)) (node (lf 16711622825) (lf 9150449837458353291292) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 806241099449761800) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889394241) (lf 9445732841830971326476) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 95119098552453) (lf 1135033563021803622) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575985) (lf 7084387486198430908456) (lf 8657575985) (lf 8657575985)) (node (lf 7449976939) (lf 135800692375588) (lf 7449976939) (lf 7449976939)) (node (lf 3326235) (lf 990882084149657636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 1153042459476590672) (lf 110511187435657)) (node (lf 59927477723149) (lf 1135012668878323776) (lf 59927477723149) (lf 59927477723149)) (node (lf 761941) (lf 8264979113515059462196) (lf 761941) (lf 761941)) (node (lf 2056439) (lf 630578718649188360) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 878307490654584856) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 900806797361922076) (lf 1482931) (lf 1482931)) (node (lf 68725987057749) (lf 9372081002112122585152) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492541) (lf 7305604284502109274124) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4228112411) (lf 109964250529850) (lf 4228112411) (lf 4228112411)) (node (lf 33539064504365) (lf 1080989265364287516) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248821469) (lf 1112519958971924488) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 8191147086930162090010) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3154436131) (lf 1008889889079164952) (lf 3154436131) (lf 3154436131)) (node (lf 1630279) (lf 1080987067146305576) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 98418102501424) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260715) (lf 990888681219260464) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 8781650074967428808752) (lf 1335429)) (node (lf 3825541129) (lf 963857191340261406) (lf 3825541129) (lf 3825541129)) (node (lf 1794253) (lf 9297969755648862617644) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 129749620326451) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 3506547) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458762415) (lf 1135032460087623780) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868629) (lf 9298167918430513791028) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 738665111048454152) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165338640520) (lf 1144021518205829148) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515671) (lf 8264916049926136627228) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 1144050658216755320) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609204256988) (lf 8191147079233580695564) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1297089473536049180) (lf 126457260564582) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1564735) (lf 1080969474288910366) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 990868890009886732) (lf 134156258156770) (lf 134156258156770)) (node (lf 3547567) (lf 1153006175592775706) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 999920069864292412) (lf 4764803079)) (node (lf 3959791651) (lf 837764098355052588) (lf 3959791651) (lf 3959791651)) (node (lf 7449747535) (lf 1026930677746794540) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 1071965574978715718) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 7084306412609045069848) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711753881) (lf 1144024268998164538) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 990866690986704904) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 131954482937896) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 9150395794262824747036) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424395685918) (lf 1117024664419237990) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881521099733975230) (lf 9445624755439914237964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 1035951072684589152) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 1080958479843557416) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 1112485875318915098) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195157) (lf 90165322678308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 145137145552902) (lf 3424599) (lf 8707854103567829532742) (lf 145137145552902)) (node (lf 7315234853) (lf 1135006071808557108) (lf 7315234853) (lf 7315234853)) (node (lf 6107603027) (lf 1144046258291195948) (lf 6107603027) (lf 6107603027)) (node (lf 140753663541484) (lf 1062971565098647603) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3557007379) (lf 117660831580246) (lf 3557007379) (lf 3557007379)) (node (lf 132504104607913) (lf 1080966175351324696) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967087323) (lf 8412724209487914467392) (lf 14967087323) (lf 14967087323)) (node (lf 16980599019) (lf 8191345235418162102280) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 878304193998700596) (lf 4093878285) (lf 4093878285)) (node (lf 4094124059) (lf 1035937875927810076) (lf 4094124059) (lf 4094124059)) (node (lf 6510338141) (lf 1112497968739041288) (lf 6510338141) (lf 6510338141)) (node (lf 141304359002361) (lf 6493992588950267789338) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905424130181) (lf 1135043458626453624) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624272048) (lf 900825489865179176) (lf 106115624272048) (lf 106115624272048)) (node (lf 876643) (lf 90167940087844) (lf 876643) (lf 876643)) (node (lf 3277089) (lf 1153011673150914596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379382255801213173892) (lf 3211625) (lf 1071986461069115472) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 126457260146790) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 7822284277342989189172) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 8190984947447971807240) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 131956429357152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419772) (lf 8707556834106585333772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671579287) (lf 1116999922454822970) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 1117024659453181980) (lf 68723570860077) (lf 68723570860077)) (node (lf 13060772241828668530722) (lf 806229005090111500) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 141303956119745) (lf 891797393312808986) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745419427) (lf 1116976280136253464) (lf 11745419427) (lf 11745419427)) (node (lf 118211393167559) (lf 1080990365681238056) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507057873069) (lf 1112510066051481648) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457327) (lf 891809488611885104) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 9445804919216218685488) (lf 1597575)) (node (lf 101716705222821) (lf 810740301567524904) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 8486340038001930223660) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 130849266171955) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1071961176731410598) (lf 1144050654458658936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711868617) (lf 1144046258828066868) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 8781388844198808289288) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033204142098) (lf 954870333990141982) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466519) (lf 9297933718055750565916) (lf 1466519) (lf 1466519)) (node (lf 53332690001999) (lf 9150621006130030886998) (lf 53332690001999) (lf 53332690001999)) (node (lf 69826438225983) (lf 891789696731414540) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 303139) (lf 139651400097918) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1144024267119116318) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 999897532962947084) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211529) (lf 8781650062872800903194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 3244363) (lf 1062971565098647612) (lf 1122439)) (node (lf 1342104577880981538) (lf 1026915282704957484) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14966972615) (lf 1144024268058640428) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 120958292295760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96766755176584) (lf 3277185) (lf 96766755176584) (lf 96766755176584)) (node (lf 97318524493969) (lf 9371702677753190219800) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117010369560772760) (lf 9298167921729048674362) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114361) (lf 1152996279987961864) (lf 16712114361) (lf 16712114361))) (node (node (lf 6241361947) (lf 878300894926897196) (lf 6241361947) (lf 6241361947)) (node (lf 12953526453) (lf 7822257242551085383708) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 630578718045208584) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841401) (lf 1071933684510752780) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10773348927599370633253) (lf 1144037463741677664) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1581121) (lf 8412499016312405999656) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 98416626106394) (lf 8121016421) (lf 8121016421)) (node (lf 3326229) (lf 1071946878650122276) (lf 3326229) (lf 3326229)))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 8781650087062056714310) (lf 84122371432583)) (node (lf 33538393350181) (lf 131953878761530) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 7084360467899201519662) (lf 14698602707) (lf 14698602707)) (node (lf 140753663525040) (lf 1071978769118249054) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5704687645) (lf 16107724944) (lf 5704687645) (lf 5704687645)) (node (lf 8855301943827497320616) (lf 9371810764144247308312) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070931) (lf 9298167925027583557696) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 8707863076682223829000) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466155454618) (lf 1144024266984898588) (lf 104466155454618) (lf 104466155454618)) (node (lf 70925010313297) (lf 1112510063367127048) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969585) (lf 8117306067439661121562) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6641602578041397330052) (lf 711652313672171544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231119024) (lf 9371810772940340330536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16846266603) (lf 1112511164757819428) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 9445723847825856102436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7379454317793767399556) (lf 3244397) (lf 8781650099156684619868) (lf 7379454317793767399556)) (node (lf 129754184654988) (lf 139651399680126) (lf 129754184654988) (lf 129754184654988)) (node (lf 12618104422856248672278) (lf 1080969475765305396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 6051225685288554807304) (lf 1728691) (lf 1728691))) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 7852171301) (lf 7084306414808068325404) (lf 7852171301) (lf 7852171301)) (node (lf 123709890977949) (lf 1035953272043389028) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768237) (lf 738667308729532428) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14966841503) (lf 954870336271843392) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311925) (lf 9372080982320913285148) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 738667312688955404) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171569856) (lf 1071941381091983386) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503515783) (lf 810733704497758236) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 9372080988917983051816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 1112518862144634928) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260721) (lf 8781541988576371720240) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 1062958370958917692) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 954855489643642920) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173398220994) (lf 7822284272944942678060) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503516619794991923246) (lf 108863664291910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11745353873) (lf 3187075) (lf 11745353873) (lf 11745353873)) (node (lf 35737416622121) (lf 6862891440528599253016) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950549) (lf 9298023806540972556346) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 792708306576998408) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 9150368772665060474908) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 1135039062526099552) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985951) (lf 1062926485121630220) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235063971) (lf 1035944475614822484) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 1062926485860220940) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 7305703376888051138596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3178833) (lf 1153051255569743932) (lf 1237127)) (node (lf 1342130966965370914) (lf 131953073455150) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1827023) (lf 8265105209906579554348) (lf 1827023) (lf 1827023)) (node (lf 8855513644349823500462) (lf 129754385449040) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 679955) (lf 107212988088350) (lf 679955) (lf 679955)) (node (lf 132503030849681) (lf 6641611576436974796824) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376104027) (lf 1026930679088971840) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 8707754990291166740488) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025421) (lf 1026927928967725100) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 7822284264148849655836) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 806229004821676040) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808577) (lf 8781641047976964751372) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413499043) (lf 1135032463510175844) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 7084360464600666636328) (lf 4362575921) (lf 4362575921)) (node (lf 197920146899044) (lf 1112519960179884058) (lf 197920146899044) (lf 197920146899044)) (node (lf 3195163) (lf 8191246171619522560036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 84122371432581) (lf 3293533) (lf 9445804931310846591046) (lf 84122371432581)) (node (lf 59926672416781) (lf 1026926277821235264) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 1144024268192858158) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 1153051255569834092) (lf 2056437) (lf 2056437))) (node (node (lf 1243039680132513816) (lf 878287699444989976) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 8855301943827363070096) (lf 1080990364607496216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846119067) (lf 1135039060378615872) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 9445804897225986129928) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120956816408716) (lf 1116999922052169780) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738222026805) (lf 9150593952646429409308) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450695248) (lf 1062924286836965384) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224751857) (lf 792718200839471130) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113556504708) (lf 837753103238774808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 131954818482216) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 135801497681968) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 8781713118765142343716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 147337511141389) (lf 3162479) (lf 8781713150650979549278) (lf 147337511141389)) (node (lf 3288719399) (lf 1035951069262037088) (lf 3288719399) (lf 3288719399)) (node (lf 14430134471) (lf 1008916279774150708) (lf 14430134471) (lf 14430134471)) (node (lf 8121131093) (lf 693629114774667272) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 878300893853155356) (lf 1253401) (lf 1253401)) (node (lf 134152768102578) (lf 8486258964412544385052) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218701) (lf 1144039663100477540) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719069) (lf 8191093036038052151308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509813785) (lf 131954483134528) (lf 6509813785) (lf 6509813785)) (node (lf 33538661785629) (lf 8264916051025648255006) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 98415686418444) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 8191246166121964421146) (lf 3162371) (lf 3162371))) (node (node (lf 3288670247) (lf 954848892573876252) (lf 3288670247) (lf 3288670247)) (node (lf 13490512009) (lf 8264925065921484406828) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091565) (lf 5369200691) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 1062946276331094064) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 141839281831942) (lf 3440955) (lf 8781641067768174051376) (lf 141839281831942)) (node (lf 2751766537) (lf 1116978479159509020) (lf 2751766537) (lf 2751766537)) (node (lf 181426532859982) (lf 8264952087519248678956) (lf 181426532859982) (lf 181426532859982)) (node (lf 139104127393965) (lf 135804450734140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 1035953268285292644) (lf 11879702695) (lf 11879702695)) (node (lf 9076798001593970114710) (lf 8486511179185817124916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 6493992579054663139336) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410057) (lf 1026927927893983260) (lf 3825410057) (lf 3825410057)) (node (lf 1515699) (lf 6862963500321660567580) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 138554572865660) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609606975708) (lf 7305703363693911605260) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092313) (lf 117661167542358) (lf 6510092313) (lf 6510092313)) (node (lf 95509714830349899919622172) (lf 7084387480700872769566) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7315693605) (lf 98415686582284) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 999883785980477466) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3342661) (lf 129749620490300) (lf 1105927)) (node (lf 828759099802157192) (lf 1116985076229275688) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695823) (lf 9298023798844391161900) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1112511167039520838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113261375783046) (lf 3441021) (lf 113261375783046) (lf 113261375783046)) (node (lf 1369129474381430824) (lf 6346436649659320827928) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950537) (lf 131954818629690) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 9445525674049088651272) (lf 2040055) (lf 2040055))) (node (node (lf 981886983952629915) (lf 963877533915988008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 8264952078723155656732) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186958) (lf 1080990369707769956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140203773386943) (lf 8191246158425383026700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 900814494748737576) (lf 17114341567) (lf 17114341567)) (node (lf 127008828350631) (lf 1153057303689166860) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293453) (lf 8781442902787499622436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1071965570347958342) (lf 1122313)) (node (lf 7315267629) (lf 1026919680751468596) (lf 7315267629) (lf 7315267629)) (node (lf 184724396580942) (lf 9150611975841031946284) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 140749501890640) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161240211) (lf 107215269789760) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 9150395792063801491480) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087579) (lf 1080980471687053376) (lf 6376087579) (lf 6376087579)) (node (lf 8255266875) (lf 1062924286098538504) (lf 8255266875) (lf 8255266875))) (node (node (lf 4093878285) (lf 109964250431534) (lf 4093878285) (lf 4093878285)) (node (lf 16711622809) (lf 9298023790048298139676) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1112485874110955528) (lf 1843297) (lf 1843297)) (node (lf 70926620958785) (lf 8781713105571002810380) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125905692598437) (lf 136355549569144) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 900822191330246696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 893035) (lf 891811143516471332) (lf 893035) (lf 893035)) (node (lf 3178785) (lf 999889283538616356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 1062971565098647632) (lf 110512261177481)) (node (lf 97318390243469) (lf 1144019868133081152) (lf 97318390243469) (lf 97318390243469)) (node (lf 958549) (lf 1080966177230372916) (lf 958549) (lf 958549)) (node (lf 2023635) (lf 7305541231908302716936) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 109964250251288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 7895918118056491204636) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 131955624050772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889361469) (lf 693631313797922828) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6375596059) (lf 963877535123947578) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504349) (lf 9150611967044938924060) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 1153019920025387016) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224555201) (lf 8707655920994969059354) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6912598055) (lf 1026904287588679704) (lf 6912598055) (lf 6912598055)) (node (lf 1468229559387799623) (lf 9298167911833444024360) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1639378441399468076) (lf 96765009854512) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3309867) (lf 999895880608219184) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 9445732861622180626480) (lf 1597573)) (node (lf 97318121824421) (lf 1008893187614048286) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 7084387488397454164012) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 129754385449020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040468655) (lf 131956831551590) (lf 16040468655) (lf 16040468655)) (node (lf 15101255881) (lf 9150611980239078457396) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 8117306057544056471560) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8412490002516081475612) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 1144052857240010876) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089087) (lf 8707655913298387664908) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536049176) (lf 16107765955) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592315) (lf 1008916278297755678) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 990890333708189708) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 8707854079378573721626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1062970465587003452) (lf 4764917767)) (node (lf 7181131821) (lf 864785696119324716) (lf 7181131821) (lf 7181131821)) (node (lf 6375989319) (lf 1035937877001551916) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 1112519963132674118) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 8486258962213521129496) (lf 97318524526737) (lf 97318524526737)) (node (lf 1117015867253227720) (lf 8486511182484352008250) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2039929) (lf 999873890375663624) (lf 2039929) (lf 2039929))) (node (node (lf 237595) (lf 1116999921246863400) (lf 237595) (lf 237595)) (node (lf 8120705081) (lf 9297969746852769595420) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 1135043461646352504) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881518900173848766) (lf 990868890010124300) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773132750418941878306) (lf 131956429316192) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12819226783) (lf 6641611585233067819048) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 98416625942554) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227925) (lf 990882084149493796) (lf 3227925) (lf 3227925)))) (node (node (node (lf 145138219294726) (lf 3490135) (lf 8781641079862801956934) (lf 145138219294726)) (node (lf 4094009357) (lf 864793392700719162) (lf 4094009357) (lf 4094009357)) (node (lf 14430150867) (lf 9298276000423524368428) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990128) (lf 1062971569863491678) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3557007385) (lf 123158389719136) (lf 3557007385) (lf 3557007385)) (node (lf 132503030800529) (lf 9297996766251510611992) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832853203) (lf 8486511185782886891584) (lf 14832853203) (lf 14832853203)) (node (lf 16980599003) (lf 8707854069482969071624) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361933) (lf 878307492533633076) (lf 6241361933) (lf 6241361933)) (node (lf 4228341787) (lf 131954818383900) (lf 4228341787) (lf 4228341787)) (node (lf 70925010329681) (lf 98415418146824) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002353) (lf 738675005310926874) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517413499013) (lf 1144050657881211000) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 8265006128515753967656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1007723) (lf 135800692539428) (lf 1007723) (lf 1007723)) (node (lf 3293473) (lf 8191345250811324891172) (lf 3293473) (lf 3293473)))) (node (node (node (lf 7379454313395251101828) (lf 3309929) (lf 1153051255569743952) (lf 7379454313395251101828)) (node (lf 96768634421388) (lf 16107765904) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 7896071253637961613364) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8707493781512778776584) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1026927927625547800) (lf 14429659287) (lf 14429659287)) (node (lf 4094107701) (lf 6420223628153316507676) (lf 4094107701) (lf 4094107701)) (node (lf 12839492374438441811996) (lf 1117015866312949856) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 8781343810401557757964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095707) (lf 1135014320964337722) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 1135039057962696732) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 1112473779751305228) (lf 15504023779) (lf 15504023779)) (node (lf 141303419248833) (lf 84667764539418) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503515811) (lf 711654512695427100) (lf 15503515811) (lf 15503515811)) (node (lf 113812943986823) (lf 1117024660258488360) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104127639781) (lf 999897535378866224) (lf 139104127639781) (lf 139104127639781)) (node (lf 3178801) (lf 8117459201921619902512) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 108857020432444) (lf 1335443)) (node (lf 97318121808009) (lf 837761899331797032) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794243) (lf 9150422824656682041388) (lf 1794243) (lf 1794243)) (node (lf 69826438324327) (lf 130853897093180) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 6198808653873847435288) (lf 1450033) (lf 1450033)) (node (lf 14430052505) (lf 8265006138411358617658) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 9445471630853560107016) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426501156891) (lf 1008913529518686238) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564839) (lf 9371720694350722990108) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 1080989269927690336) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 76971183144972) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 319523) (lf 963886881576763476) (lf 319523) (lf 319523)) (node (lf 4228341807) (lf 1080987066475216926) (lf 4228341807) (lf 4228341807)) (node (lf 134156258156708) (lf 1112511163147206668) (lf 134156258156708) (lf 134156258156708)) (node (lf 3227913) (lf 8781713113267584204826) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 1071978764487606332) (lf 10134560903)) (node (lf 1342130966160048162) (lf 131952939237420) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040714439) (lf 7896161321232462676012) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 122057803939920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 3309953) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 6641602569237720039448) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117015867253129368) (lf 1135039059975962682) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018041) (lf 891787498379329544) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946378253) (lf 878304193461829676) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 8264979100320919928860) (lf 12416622761) (lf 12416622761)) (node (lf 122609976598687) (lf 806221308240166920) (lf 122609976598687) (lf 122609976598687)) (node (lf 70927023841377) (lf 1152998479011381260) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 95119098552483) (lf 1035953271707844708) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592317) (lf 8486285992607378423848) (lf 4362592317) (lf 4362592317)) (node (lf 6913040425) (lf 135800021450778) (lf 6913040425) (lf 6913040425)) (node (lf 3227927) (lf 1153011673150750756) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92918464454791) (lf 3178845) (lf 9445732873716808532038) (lf 92918464454791)) (node (lf 26941055082509) (lf 1135009370343440442) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 9150422825756193669166) (lf 14430134419) (lf 14430134419)) (node (lf 1007733) (lf 1071986465699643500) (lf 1007733) (lf 1007733))) (node (node (lf 1243022086335823890) (lf 136352529252472) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 8855234388183685070992) (lf 1144024266716463128) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846151899) (lf 9371954901322555981888) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 8781650052977196253192) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537353356) (lf 1008913530995081268) (lf 10537353356) (lf 10537353356)) (node (lf 137451705688242) (lf 8265096193911231774748) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321745) (lf 999897532694511624) (lf 6510321745) (lf 6510321745)) (node (lf 141304358969537) (lf 8191093043734633545754) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8412526040113757855906) (lf 756688309945958424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441873584) (lf 1008916278968844328) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040943843) (lf 1062947929356861476) (lf 16040943843) (lf 16040943843)) (node (lf 3227941) (lf 8707863092075386617892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155085) (lf 3260781) (lf 9445732885811436437596) (lf 1155085)) (node (lf 129753983254668) (lf 1008923973939626070) (lf 129753983254668) (lf 129753983254668)) (node (lf 12618104419007622332438) (lf 9150449850652492824628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 6493947543058389352456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 1144021517937393688) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 900812294920142876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766869) (lf 131956697792612) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768221) (lf 7305649320498383061004) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581552459926) (lf 1008913531800387648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221912093) (lf 900812295054360606) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772442787) (lf 1112479277309526028) (lf 15772442787) (lf 15772442787)) (node (lf 9482770506746634698944) (lf 1153006175592611866) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8486285992611741450374) (lf 837755302262030364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 6641611587432091074604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057823949) (lf 1112519961656279088) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309873) (lf 9445624775231123537968) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 9463472261) (lf 3195205) (lf 1071965570347876412) (lf 9463472261)) (node (lf 828759099802173604) (lf 1008898685172187176) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906611405) (lf 8265006130714777223212) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538449985582) (lf 135802974240838) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13892837521) (lf 3219847) (lf 13892837521) (lf 13892837521)) (node (lf 35737416605737) (lf 7084252369413516525592) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 9371810782835944980538) (lf 15101239449) (lf 15101239449)) (node (lf 991351) (lf 8117360100739585015816) (lf 991351) (lf 991351))) (node (node (lf 120407194837147) (lf 878300894658461736) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023591) (lf 9297942725255005323292) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 1144046261780856928) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887647) (lf 1071933684510588940) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 131955624009812) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 6420241649148895789096) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 1112518859728715788) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 792723699739787300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3211601) (lf 1153052355081388092) (lf 1368199)) (node (lf 1417261) (lf 837768496401563700) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 9150593961442522431532) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 129750358917200) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 107213659177000) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 6862999526919656341528) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 131954818678848) (lf 8255152219) (lf 8255152219)) (node (lf 8389615675) (lf 8781541966586139164680) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 1035935128222482476) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 738665109102297096) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 9445723834631716569100) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125905692565667) (lf 1144039662764933220) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 900818892795314216) (lf 70922862567473) (lf 70922862567473)) (node (lf 197918938923048) (lf 806241101328810020) (lf 197918938923048) (lf 197918938923048)) (node (lf 3244315) (lf 8707755005684329529380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92919001325701) (lf 3342685) (lf 999920069864292432) (lf 92919001325701)) (node (lf 33538124849165) (lf 1035933477075992640) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820755) (lf 1144046258425413678) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 1117024659184746520) (lf 434227) (lf 434227)) (node (lf 9224371956933029675162) (lf 1144046259633373248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 6051225687487578062860) (lf 2072701) (lf 2072701))) (node (node (lf 14765236364) (lf 1135014320561684532) (lf 14765236364) (lf 14765236364)) (node (lf 35738222026797) (lf 9298167905236374257692) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321437) (lf 1071931485487259656) (lf 15101321437) (lf 15101321437)) (node (lf 141304224751841) (lf 7305703371390492999706) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855876) (lf 864774701003046936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 2654292) (lf 1117002670025932840) (lf 2654292) (lf 2654292)) (node (lf 1639378441399517284) (lf 891811144321777712) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162411) (lf 9445795905419894161444) (lf 3162411) (lf 3162411)))) (node (node (node (lf 147337511141389) (lf 3211631) (lf 9445795937305731367006) (lf 147337511141389)) (node (lf 4228259887) (lf 131956428898400) (lf 4228259887) (lf 4228259887)) (node (lf 14430134423) (lf 1026930678283665460) (lf 14430134423) (lf 14430134423)) (node (lf 8121131061) (lf 8117261021547782684680) (lf 8121131061) (lf 8121131061))) (node (node (lf 204823) (lf 878307490923020316) (lf 204823) (lf 204823)) (node (lf 1098979476296319140) (lf 1080956280014962716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890863261) (lf 131956832010342) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224653533) (lf 8707601870102859120652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092319) (lf 1116999922857476160) (lf 6510092319) (lf 6510092319)) (node (lf 68723570810925) (lf 1080958479172468766) (lf 68723570810925) (lf 68723570810925)) (node (lf 893029) (lf 135799081762828) (lf 893029) (lf 893029)) (node (lf 3195139) (lf 8707755000186771390490) (lf 3195139) (lf 3195139))) (node (node (lf 2751782921) (lf 1008892088102420508) (lf 2751782921) (lf 2751782921)) (node (lf 13490503816) (lf 1080959579623637036) (lf 13490503816) (lf 13490503816)) (node (lf 132507057627309) (lf 12013142076) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408183) (lf 1071953475720052784) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p40552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c0a58877219613aa8e0c3bd085a478c04391d7052e109c2018421099a479c82e905b07a6178c439889f0fe20a9413d80ab0022005420e85d9238238c4393862306ae3264095834d1f05479e21383bd0806479c38f905923f7178c8fcc873113e1fc48ed51f78ac615028fac40304f647ce1a68238a3e313342a051d7852e109c1de91d7113e1fc4152827b23df02a48f6c0ab23d700d405a51d7880621cc2f191d6a3d33aec75f8ec123cb133438f91e4a3cf13348f2c5610a81478e12182472039478601a80ad014947662af91d8810f100c04385e310e6227c8efc83f23bb156c22451db84160aa28ecc421183e021459f870d23b604cc7be51d5878a0a92043d01d077e109c8ec91d50856414c399829707a6156c8e88a5b12ee307c826808723b713348e551d9a03a0a5c2138f2923ae227c3f882a5055209ec0fc80ab0022002400980351d7a080403d8fbf0f4e219440891d9025a054c09e904d0e1a3dfa8ecc38b05da09d40ea51d79e521e848e951d58856414c2a391d10abe41328e9c14700f9474680e8151080213ac42d8883108611228e7cc27010a29928e6c40320a6406c12d85e2a397150466891c98c4619428e3c449238b0aa48e1d18b108947062af8540a37f151c285845d229d46f635686a90a7546ee2bf85851fb946e618986730b5946de2c282070b7f16fc1f051b580f21e7c3d0889d113e1eec3ca81150002013a83bc55b20ed46ce23586b50965468609891a1230546c644187c0a35f01f43cf91ad913a46ae3dd91a9869a045a8d3c6490c7d4696240853aa3471c7c2a050df8406437a8d0c79f113a1eec8ad519f90f221943d38078a33b464c03d519b8dd209940a991998bc6428c03e485d8bc6150c42e51978816465617582e90039464e85185e2a323029c3148a6ea1bb082c86e518f828201f28c6c6df0bc5462e43287f6a3131c7c3b85187908e217c221840109d146160058423012d460e0a08078a303155c224517f80fe428c2f0454390ca21e229fc543082614fa8bec415083614f2311c62b0c4610723fec6a9075a1ff2396c6a90e5945ee1a2822485fb0b9419c82fc86ab0b9c1aa5179832a45de2c290c0a2eb22743c9483b9076101a8b9c81f107d45c603d916f888645b63d48815108d0d561d58354a2d70e9c1e75169809e44be4488796915744bc4555167913e21ca8b2c68d0d71458e1d3875b07a945862498544a2bf05247b1435385c20d4a456c8ad1155457618c83d4a2b702ec08a5159a29601ea40fc89f103d455e43a83e0a2ab1e7c03c5153822a4546852879ea29f01e48a6c3df22971ea440a8826a293218444e883ca28f07ac2d75145863204328a1c0e5089611da885c6a722154506240853ca27f11a433b513d8d4e0d14885513b876218f289cc3170612089235cc6a7068a1ae289bc6a70d71212689788488ff71a5417f478d8f1a1fea89ac6a90d961ca2899c141025e0514774513185ca0cd434a82fca21f1aac887512f915a224a896c5fd0e11205e40b88979132225a895c6910e0d0c061728300a23b0b9c88e512985ca0cd417e51278bf2076a892c2c90ca9448e3d0889f0f911c0e34885f50b1a19ac38151218d2a1c1a40cc78d1031447e2b7858ca23b0e841aa511b866a1a6c88cc2e505f9445e03583fea22b1a9c345910f06161ae2889c6a70d1e0cec35c511186160c24395866b0b59443e2b785ae8ff322943fc47fd8dae1cb23c7c78f0ffa0c12857d0af213544360f986290b61442e34486b8a2131b2c33b510785ce1aa436b867685ff0b9417f510584a6440e2e385e2a20322b442450ff8d961caa87ec3df21f743e406c41f7833607da87cc82321ef220c3d8470d89a6049217dc2e505f51c26386865d0e1143d657a8bbd06ce2f12879c2e70da20d6a5eac2e706a9165e349870a8b231aac0f785750b590f5e2c8865f0b2d0f4e1eb830907a52f4e5ea8bcf0e762f4a878c309062e088a698ccdb1a5e1ce469850ef8d2e1632876c343044943ae1e583c9064521be24083f68b7f20942df87898f1221ba874c26d0846008c04950e7a1a2439686a887590ea20864488820a1c70c5c1e744798d4a11e23f5c285060a1fac44c880087f30f641fc488784ce024a3f6c8870fd9089e0f585b0844308841858226a1c307cc2b785aca1bf095c86ec07b0546436e3d0889f0fe1436605280a700de01b407b83af0686425a86bc89d0fbd43562bf83e0a1a701ec3c1c7a30f0620841f050d18afe1782867c33507a143363d290cb9106216a864c58707c1431e103804ea18b1e243f350c38ba21072860c3e1036642fe41287db90ca1f6a85ec4d50ced42ee44f87e0a173136420e50a1a14201ea85bc02d009d42d62e58281046d42ce1018585036142c619f83d488eb11d4857c659109642b645288889053227441450ab842e01ba854c1030315429e3ef889d0f3d429644e87baa14721e443287a6a14306c43d187d791221f5a84fc5810bc1427627286830ddd219e4348866a137112c23a50998876190284bc6ab03d60c8a84ac3ad0dae0d62849c43f015542460dd81cd003934b60f985b297df34b42db8beea11f07ac2d6508d890e03bc25c508b810a057a68bcd170b6a346268ac6a30d4a345262bc38f0722315a844c04307f5421e193835d078d07160db81c500394216193832d158d) (ReplayFast.packedGroup 6 0x22743f787c7055206240fc80fd02063afc8ecc035003e02b403547b1899a466421080870dbe1ec40aa855f0a191ec604386df2332478c3d886e50ab60a5c39983d3077e10ac2138f7f23fa02a40558011002a47623d8c4cd052e109c3d891e507a60ef40a18421084e47a40aa812511fe2d0c008841d0c4a02aa8f4ce31084e3e0c8fe80a90156005420e85d906b60d34607808516611ec6213842d085647848f484cd084241742b083bd0a1a141c096815508ba3e0408180bb01b21ebc3d8889111061fcc3cc82a504f602ac013804ca333021c8cc91ff244341143749040a3ff021c8cc922123fe0a5c2138401077a051c8e987a70f3e1e84432889d113e1fdc3dd87c9054a09ec91191ef02c205c490f855723523dea910cf290dd23c9290fc3bd031946fe20080bb069a04628d5c013015546668ff9227233247fc04386df052e109c26691ab208a3c8c37291d3077a41243d3856110ca14343fb82a504f648dc21380b5006a48ba8d5d19923fe0a5c213842d0286487c7949059077a474c3d0889f0f9246fc05a91ab247e156c0b0818ca37f47fc79480870dbe00d48df521fa332021c37292212357050c21684cd23fe021c36f8427243e0ef48e987a70f42219444f87f70f920a9413d91ab0151488604386e5085a46648ff86df052e109c05a8035237e487e2668f2d1e5615848f2922b0a1946fe1de8143099a109c8e987a70f42219444f87f70f920a9413d80ab235705840b8818d02ae46fa8ccd1ff08064664911904524423c8a8ccd21f23fe109c200814323323c8c03e83bd0f4e21943fb82a504f602a40b0817123423de28ccc14323fe0a5c2138401085a46647949059077a01f491f879f02c205c444e91ab1efd4666043840d0dbe46645028297084e0ef44fc83d30ede1d6c285853b091627ea8ccc42d23fe0a5c21383bd247248fc0b08171233248b291fd1e507a609d45175239884e3cac03e87a710ca1fdc152827b246f48ac054521fa3fe487c913d223208a3c8c0a39238a44747fc2158f2720a6051c91b521fa3fe100c0a19223243e4112911c2970286489c05a8035081a47fc04386df084e488c79483bd00fa46fc3d387a110ca227c3fb87c9247b0a940c6923b84f605840555223885a050c91391ff244648ec0b08171233247fc916523b828647fc14b842723ca0ef41e982751611489e8ff812d244e48e4822842b20a548e62019237243f487c7915237880610ac793921fa43e01f291ad233208e10cc8215233885a10ac82a5227825a0a5c05a803523fe109c9138f29077a01f43d388650fee0a94918c27b245f02ac915c17102ad489e0968297016a47fc913922309fe04b401a91ff080648ac0b0817123324342916c40321a148ae20691ff052e109c8f2854101560ef41e992298c5a09d46115227885a3c8c03e83bd0f4e21943fb922585020a92911c4031e5648868e9921f8f4e219443c90d0a43b0bb40ee521b8176035a90cd1cd1ef5485e3938540a42b197c335870aa4271c7c31f521189f21072907c6d106ad483620e920b87ba19da406c89f101945d68ba87dea3f70cfc1e651f98a9613aa8f9c40323e546b686b8870a33321e48d688651dca1e9c03e4087810e405c0a18087233247ec8fc8161077a48342019043208a178c4398877235a227c4418f790f92203c0c4818d070e15341a5904108420554269812900160244081920ea3f30ef40439199241a482c2138403208a178c439887723f2227c4418f790fe2203c15282a907160e1c13d81f904020bb41a580a901563ee400880090026048c04281d4a413082c75e51fb810e47ec80b520782663de28fdc143010e47ec80b5203800a42d28fdd199010e100c906920902c205c41de9207240647ec7bf5207810e483420191ad240d483e0568eb6a413021c90683bd2411483612d9044a413021c21384032412481c4398877113e220c3f8880f054a0e1c13d834b015600447bc84d90255482e21391e11d6d482620191f9240d46668cc814302823c528ccc4032412407478a825d233148260438f2323fe021c201807d0f4e219443c92078bc64112902c883101d47fe12d82591e5147e643b8883101e47061a683868f5320543d44087810e05848f1842b2382406c80e817123f23db28cfc131233d47e620185e310e222743dd91d7825e4736200915aa383478c2158427238247341de887310f2227c43287f10f4e0a9413d91d71d7600d405380ad23a63c9a8ebd1c1085647341de91e323f147068e091d68f9b220c3e651d7a3c6021c0b08171077a475c901813323fd480e21384031efe39ec2f18035015a21cc053889f04f648063f882a4a3ff0ef42138403235a178c75e8035015a029c8fec27b23ea0a948f3c7df113a1fba8ebc08702c2478c8eb814702663b928ebc40323ae3b948cc8f7ea3af100c20091ad0bc6468479451ad880246b44384859913e21628e0c08702e2478c0b08403080247f42f18f7f077a04cc8ed87f1113e1ef48ad4087885a478c043842b084e100c8e0901b2042407480f85e323ca21dc80c888310b610042ab814509d54746105804ea38310b48f180870856109c201840123ae47848e08ebd23d2178c8f38eb8a383478c21583bd238247e48e651c1a382100c8f191d123fa178a8e8d04d0aae47428fec3bd23f147468e8904ca3cf)) (q (ReplayFast.packedGroup 6 0x1eec3d392248c673cbc8d78f8489ff021c214817904b60ef414b827509fe158c1e98709184e1b94374906489ff0a5c214843109fe109c8f782750526096c3f383bd0c66056c26c91a324411f9e0a3814b1e5d18ce5848ae1161a0f340be833f153113fe201906323363cd20bcc087085e10a4213840302f2151c27f919f0fce41ac83386e5077e096c2f1887310ee227c44187c90fe2203c3198161028606323f3c55f02f113fe2a38429052e109c1de84ff1e6609640a387e723a513fe21484310a8e1fdc2b083bd099a0a5c213840304b613fc0b0817124521b942f1887310f2227c43287c90f4e474c90f862582663b9a27fc3d323de050c8c98275184624e4584862509fe10728c9d0710ca21b945a1850119b91fde2178429052e109c798906704ba051c1de92370fcf1e9c3d08865113e1fdc3e482a5031a09ec0b091ee82f3021c8cf81788f8323fc20e4179a3260a5c1e9842f0852109c201817920d6419c37283bf04b6178c438887310ee227444f88830f761fc4407863302c2050c2178431085241a421383870f82134c8e68f868f830d2c71c8e3708420d347c38155168e23fc0948509083a031c34991fe8c670a9413d80ab002218cc09681330e1a3e1a319c38707160bb49224179a3260a5c1e987c1077a090c214843120da13342108427080205e40b081711f1204cc31986df069a0e1c08b90a5101518ce09984290842109c283845d239a02ec3e1922310ca3b1c3f391f5247d05e62a081790c5a18cc4be841c8f8313348c98421052e0f4c213840304b60ef43e085e310e621dc44f88830f921fc440791c902c205c42149242a3930a5c7b681798a8202a40558015239647240bc47c1884210a421386df0dca1434283812d02aa11747c680bb24463b2c8f0923f02c209ec8e687c123e6220c3f25193a49210bc21484031e6241ac833825d0dca464c91b524988520a5c21384cd077a4884923cf3304b2474c3d388650fee0a9413d91ef02c205c48d78f88a4430ef4214840304b648840b0817124521b942f1887710f2220c432880f0f4e474c77391c182664702914cf37235e3e32910c25b077a0a5c2188429084e100c8f7854104f6488437285e310e6227c900522187a648a4838519f810e10c42178429052e109c910906720da47941de816102e23e2409991af1e6610848cf86df239a1eec44e880b048647028d7c133080209648d75245877a478476282a5055209ec0fc8201015202ac7e380110012004c0ea80850e1a0d347c3524382860ef421382a504f648fc1c38189069a040c73e4179971a308c0bc8085168548de217842923a63cc2912d1d31dce04cc8e65223820643f28cfd19f02e24792910c25b2355481e8ab90d0a3c715fc869451590b220fa043c515202e407404391e32032155c903521982b20242903c40321a211248fec873113e20fa7b6c27b0549021e28a90170856406c216901f23c6021c36f84271eda157c21084cd052e14340aa919f20420f4c1e2855b183e021452d519fa3ca05d49114f6d8a2a405c215901b0abe145480b8f150856406c216901f23c640747b69021202e0a5c1e983c50ab609d460f4f6d884e100c8f281711eda467c86851f78f2a1eb644f87ac8f2f1fcc448879700a547a618c83cca3530ecc39651998eee1dc41a083cc8f5f22443d74b7f817604625bec7bb109b227440e47cf913221323d8c1e905290d5e17383568a2b021c36f91990f624114910825b0dca41243e784210dbe145491b8161077a109c9038f7923fa48fc75b8ae982064734573c1890a371eec44e87c68a2b108491b842720860ef470f8401240e3de40b391e9015202ac01e85150a8e46a228ac4210a3602142868ae9099e14542438ae68a372dec5be8b7f0a361d6c5c051e9a3fa3de23e7d0490ac21084266850d077a05547bc812d0a0e117421387cf23d205848e687bb113a1fbc3e382a5031209ec081923f1d6d47a60aa8f79017604b48f08eb7020603643d788910fe648923e7d0490ac21084266850d02aa109c82391e502c205d48f447b1810e10ac3d887cf20961ba482947cf810e1ec48f19199084e47dc0b08171243241347bf83bd0aae052c8fe921f247e1f3c75e924190ca1fdc8ed5219884e1ba47bd83bd026647f491f8eb904160aa43f8889f0f7a486291fc035015a029a8fbc7b123c6466421391e12356413475e91d9877a082c15491c3230146ae20190e69efb1c7c8fb47b1a33210848f1842b010e1b7c3d890530dca415c8d5816123b23df291cc035003e02b403751d9877a10ac09991cd0f7622743f787c7055206240fc80fd0206476475d51ab88561b9482b84210dbe46ac7becf7d246f0554269922f8aca14328d5c42b235548b62249227832246fe42387d1902a1f428d5c133084e478475d83bd0806100405d8103237e22443d780d705da0da417881191f7a1eec011889d10e21fbc2f082a5055215ec13d81f92356076a8dfc7bf237d1ec621691e32332021c36f84010f6205840ba817123d21b947bf855b026646a690f87c9113e1ef48d451e988420a5c21391e924463e0c1de8133239a1eec44e87ef0f8e0aa40c481f901fa040c8ec8ec0a44713342b0871f0a0e14ec356844f091a11ac3ba83cd060e47fc20e83dd0cee2f5436e51ff8bb2175c33b51e99f020ef409991cd0f76) (q (ReplayFast.packedGroup 6 0x4a5294dc02304ce023a94cc45301911e2e3c58826a52f1c7c29d529581764a4e09d8114a5231b6c1ac528f8b8e101a946c32301eb03c407a801ca51707e415152898d2e11b2943cb7d24954a160ca8236a50748cc40e5281819a06ba85cc43b217149fe01d801ca4fb1e2c41d527b8b8e200293cd26307c149de2048090a4e349c411b527590ae13a2939c03900d549c63f4883aa4df12f441d526d8872010413d80aaa4d7130408b5269829e01fa925c46507c548d6442861c8f6f1edc458523389821ee290bc4c116fd483e2ce83ea905f1874442882ea3cb008410b806aa397171c3dc51a3898e454a8c8c28f0151450e21b83f6a22310fc0544bff85022ffa86cc4cd0a7a11bc1f4509b88720104055508d8a82421e36b83ad06ad084e109821b06452ba621c8041014922de21f9190916b00d486c48778cca21da452c12f15d1228e356908c913f10a4222489d887e468a44cc43b242d22463529142911f1aa4888486f886a21ba446c6a521351ac634f86b088ef1a9423b47198d421c6238bc6a10e2d222e2da8d0485ef0b7c17b4883871e421a43ec2e7241d21ae432923490d310f48e54865885248ca41ac43b23c9205644c88348f6f22643db40e7902a039a3c5c8150f15204e40a88128fd320543f447dd902a1f723e2c8150f891ed640a87b49003227c400477f913e1dfa3eac89f0fa9132e43484ca909f21a442744ff914a13fa418c8a51061218645288a28adb21942b6485590ca22da408c8651021214e44188b48f0b22443c2478191221e02416c89110591ee644e87b88efb22743be4851913a21f241cc89d10c119664478658906f223432c4835911619622b6c86b0ad9132e42a84ca9067214c265483190a2132a203c837080d200e41a8406900320cc20347ff9072101a3dcc831080d0c1640183048f6f200418247918ffe0c12073c7b901cd1e163db80e680671e4401940078f0a001a3bfc77f000d1e2e3c580068f0f1e1c00347818f02001a3bec77d000d451e3559146a1ff1aa487f510d8d564432870c6ab21c1089e355822687f70f641fd43f587b20fd2844c3d921111ca63548728a10b0cbc842435b85ce0d6a398c6a90e611cae354872a88b70f6c22d472f8d521cba064c2eb019116be35585ae9a5b1aac69645b38d5616ca2d5c6ab0b55423e355908e8b5b1aac2d645b18d5616c21fbc3d907ed15e61ee8578833f0ba40cf44878d5a121a8dcc43f249519a633491b8a4cf1d7489e4d158d3e3452932c45d0a11454e09b80bb22a601fa931c81f0f29498621b841ca48f1344923525f886a45028bfc57f22fd497620484130a1107de14381f6a4b70a1c191488590ca22128bfc5c704a645fa92cc7130c3d495e21f9255851e18f2929c25323c500e601b80390645494636f84bb0a0d493e03a84448f3b20543ce4075907e1e8403c407380e6002403a524d8dd213aa856c5630ef1077e1828659215a1ffa0ebc1df001a075a925c03f0522029a924c16d0645491e2678676a48b000c0255235a46a10bc2189068a487042c0354625828e189291bc239103743143e14805860a206c4025229869a2942912c15f16111ef644f87bca4470cf41e647c1878a1f028e5c4d902e2472a910c20b00a547d63ca87a1913e1e828f9c1c7044147a61ed841ca12b0b9c84a51d392ee260c39d897ea39f100423284ed07be216e42d88831045472e09291c9802202928d7c6d50e592fd6105807b17e7436c154484d97e62f9c39d8bf48fbf21343ef51a38e420a4c31f4a63867e47a40864889877a22221acc2e707560d62444c34d149d21de33585d90b5e190a439ca6714b61cec531480f8ab213aa3fbc2e706b11f86185829482f3113c33b4087810e10a40bc9027048e021c0bc84292356409a3ddc20b216d13fe444865882f3021c2178429084e100c200817909fe1eec82f90670dd2052c12d83bd0bc621cc43b889f11061f243f8880f10b60e2c27687e102c22a623f0c3bd23c2476c76247bb810e10a43dd817909fe468c0b88f8904860ef4830814b069a10a421387f7247e1f828d1c42904860ef4830814b052e468c26c91af07a61c2483786e7239e2d1a8d7c429086241b42138f7ca34710a47c4834d077a052c2148f89084e47843f0cec70416100c20082a90fe2227c3de87e123370464002823a8fef100c13d82a50fe242ec11c47bb89fe05e404387f7085205c43dd87e78266052c7c247bb8fee05c40b083bd04b610a420184010f76178c4398877113e220c3e4880f10b60e1c3f3919b09d9467e1a68e7ca3370ef41c58a9981a606223ddc3bd04b610043748f850fce045c3dd889d0fde109c15282a904f6082c91f8ec28fef050c1de825b086210a420187f709b2466c54c85e310e621dc44f88830fe2203c1c3834b025600447b69092a3370ef412d84270806418c37485e310e621dc44f88830fe2203c152838704f60d2c8c9c0ab15c3004409547f7884e47841de825b0852100c3fb8a99884e478421486e91d8600b41de825b04160aa48b487f28fef178c4398877113e220c3f8880f0fee0e1a43cc34d1f191fde1de834d23b639f23f3c34d1f0918ce00981d889ff05e4043842f0852100c27f905f1e62466c83344ff810e10a41de8297084e491c043842902f2100c12d84ff02c205c431986e90bc621c443c889d10ca) (ReplayFast.packedGroup 6 0x10f46fe8e0107d60fa42b5846f0a7a058408a8105099219640ca878d05ed4e3e755802d06a21e643e68795103e1ef43e08421020616847b7815509a602440578fe310ce4366284845d07bd219e2a3856526de06422d0c0bb26791576755802d06a21e4c414902908620fa423783eb0b421e643e687950f7a1eb481187c1087a13342ae8f6f02aa05c486c81270a8a15841d6c6d7075a1caa2aed023099a10f428987c108423aac0818dfd1c0202ec06c845d08ce11842af85070a7a14ec0b081750d961cac0c581150e6613242ae8867106d4e361a8926325894e2e21e817123c14e26059938784d6024a9c2c17109b20294054841d00220a2c9a6812aa32302bc8c85383805a0d443c98829241d4e0636c936b01554dfe0578886a6fb012c17681f903a94dee0f78575033d4de62af8506a6ef4a94977881d0002429499e4f178e0211ac28747c18f823c5a9bac10b02120c8a9adc21324854836266841f0abe1424286846b08d21be4982920ca65f059c8d047c18f824c2e95288270f52460a3e0c7c107b24cbc01a8f1702824d6c9859023230621bc3d2902521964dce2a684bd26d31194274530ba65e00d43e0843926b63eb40108dff21563f8c78b814126160f6470184d323061e9c3d190c50f5e4dcc03880fd26ea409c122841f262210748149369018e4d8c2c59304a6eb4cbc7d6935b21563f8c78b825d84ba478a9b9d32f006a1f0421c935b1f5a0fe478b91830f4e150c98584d321563f8c9ba9027083e4dca9bac25d21a14dce1ec9311083a174c847537188661ee29b7c3c5205543462e390d0a6b74cbc1fe87c0a6171f0478b8f6f026202ec9ad83d9265e00d48c1879f214a4cf4985535b87fa4cba9aac0a526aa029a92dc45b0ced1e0e3c1807e8f83405c92d87c11e2e4d6c96b9022a6d70ea41ab5369a65e00d400e819321694d6e269935b1f594d8e00b80b703b60bb406b535b9e2e05048a791830f4620841f0857b08ba1e7c41487a7218a4cbc8558fe3006a37fc701917f204e107c9b4936b26b60f7420c893b25be17f49b188c90a0e018c2559365924616ec4c85363804201c447380d3038625429adc41f083a17449b847c19f5a496c78b8f6f026201e43d290cb0f461ebc3cf90a501761f0481184c108ca4a54274817d01b11f067b78f17026201e43cf90a501764cf481281570f524d9499790ab1fc637fc70184cd0abe4d6c20f85090a1a11ac23486ff260a40ac1e987c0a6b73c5c7b7813126b5496e78b92d724b54d7614882930645496e78b814120463c5c7d69017229e01e49ae936309a61e8c41083e10af61e7c41487a7218a462c22e932f1bfe380c9b4925b1fc64dac9b79371a6da40a29b7cfe3083e15ec6ff8e030ba210741ee92df0c8a40ac1e983c512720aa42fe85bb0a0e129c4bf536d8f3e20a43d390c5241e000c85a536b9fc6091478b525b806a02c49b380a5014e0424085816f24b54da6997843f2052483c0019369047e09a485a8fe2a6d310fc20a841f0c224bc4380821726ce075c0859118a6c7408c9ae841f1e2e01e43cf90a526c6453a9b3c035016247929b2c427087a10fc8129029098e172c41d53639ede11740ab80bb267a40949b0c4cd26bf157c284535d9e2e4d6e8bf9026a6b305cc0ba8322a6af11bc1f35355875e496a855c021006a02c485552af8a9a4aba9a9c4bb08394d460b7934f883a04a49a6c6d906ad4d2e41090d4a69305848545347838200729a2d0bb04754d0e0b384c723414d061038052a67f0c240bb533d82ce131c08a533b8aca141a996c14126594b6e0a092db06a14ce614991eea66f09ec1479029266b172c11b5333887e0292998c03d007e0c8a924c16f24914cbe78b8eab02823c5c8bf8079204e1e8c89787af10420f84952857b1f5a0d44000810300a6035c0fc820b05da3f8c13481d6a65b4b6c995c02d06a1146e28d818aa653004c0ed531187b24c42082c10503120c9c06b5327808a0c8a992c0bb01b14c8e1d58356a64311ec22d531f8ba242e298ec3ab10f94c6e10390b6a6331e0c03c53178f42460a98ad12f06a3040c026434f869e0d440ef5313884609b40118096a6231744930530fa296492a986c25700f54c2e4379024a61310c42ce83e6a60f095c2c290d2a60b1754981c5d30ced4bc620f92f0a603183c20e86df097613b297fc69906014bf60ea81d90b16446297dc1610e194be6009806aa5ef491c33b85d508394bd62bd83e0a5e7172c40052f18c1a184437f8652a5df10c495152eda21e18f2975c47d08b54ba62db83eaa5cf005c0ec52e58f424b8e122807aa5c3136c33b52df883e18248f4c7010df2491c8f48676a5bb0ea443e52d9a5b21eea96dd1f500f14ace2e8826925654b668fa807aa5af053c232914ea5ab43143d952d3887e4782968c46501b1220630e887f110242ec41690b5259f000c1f552cd832a42ca965c6fb0ced4b2620f92c78dfe1822853c19500fe429c85a52c588ca0f7a961c6df0c114b063cf807ea57f1dec3bc86cb0e614af61d686d70e614aee2b785aca5731d34383520f8862483a95bc409082a183295ac5d12567191c30652b1a362101a957c4bd09d14ab641392ab8f5201e2954c7810f7e044a951c58525454a9e414881ca54b16141f052a387c2167440e882907d54a863498706a53f20a43c9529da50e)))) (q (q (ReplayFast.packedGroup 6 0x12f48fc53e5899a4f8e21d841ca7c310b422250998e3e42629efc02d27bb483c416889ea7b7099c04b53d987661cc29ebc56526294f563d0855b276d4f4e0aa8094910f008c44353d1882a4f3e8be853b07661caa9e6c4cd22e94f2e20d860ca793134c28453c7807a43aa9e2c46908d64c129e1d3c122da4ec29e0c14900f14efe9d68442a77b134c094529788764a5a981c6130c1a1b3498153bba262075a9c2c43d27094ee620d8608a76f20fc22153b589824ece3dc883ca75f09349d753b18aae110a9d7c5c70b0217849d587dd8fba21ea9d6c79d108d4ea681d903d206a40bc9b7c71f08764cde266853a820b04141f550a1840e092c85053158dfe141a94dc87d025520b64168840a5031744323828f087e46e4976860ca2eb10f429e50d9908a1112851c5e1214601ea3e0c7c1113d42ce0169029913e4c544204f6f888a1f0641f87a1231d04162db90b6819b1f040828f6f01993aae2b0850c819b033475587c1020a04b4812c01f015a0242811c7df2191405e0ca90b29fc700440384fad81664a6a066c1050f8203347b7c421275114862e8863e819b033421c83d9020a0514811812f1ede1484269841d020a04b400593370e1914863e08105025a02440578fe3012e08fc066812f1ede051481184d30206148498993111f5a40a41008195216a45d40294521820a04bc7b780cd028a408c269812d07b21f0421c841d012e08fc2e190e7204d0336082812f1ede0514811812d0a42002c386816f0f82008c2698129202e00b408183510f2a3eb4082812f1ede051481184d3025a0d5c43e81950cba143c286877f0602126c24f80cd1585148680b802d020a04b43e08091012e02bc11f83511fc61e543ea85211f5a08040ca92810efd148680b802d06a21e643e6879310521e5440f879d0f8202bc7f18105025e3dbc0a2902309a6040c0969313204e021c2e383e907be20ec22e90d90a1240942a385650a424dbc0c753818d324e029d5c19503614ea60a29022a46b48d43ff53a787c2209441387db0f3a06c49d2c003009d4e8e2e390e6a66f4cdc09453a1815e4a6a9cfd0bf0361434612390d0872f0e5c3f5539d88624bca9cdd355273305cc0525397903e0f829cac56f0ced4e4e402889aa723161c1f15189903e43521a7c48507ed07fe3249188820f15f408381ff069d4e060e882fea63b47841d7923e9bff10f40ba91e08f1704a498e8124820b1f04082801f1bfe1e2c80b80ad26ff0ff445ac43900760fe445a83f6a6ef00ec1ec83fd10dd4d7e32283d28f171f04082801f0f1602b49c590252486408c947c42102aa0242921c465258a216c95750d988ba4d7a701c6e30ab213ba3c5cf6f020a1f049bf84212702478491f83af015a007c049823f006a02ec86c8291051e3f8c701878b0006490a701c7c1020a02b401a801f1bfe380c19180eb02e601ac812821f0b42131c217826d23624a3c81350d99ede04143e0937f08424e04056801f012640a49bb90d8a71b0c7414a5377832a4ddc7d65381884e10f421f90252052168426391b10b96101a9bfc7c1020a02b47b780bb003e408c0ac92c50982024440e8409214a47840b08114a4871f040568035003e042c035821926fd43667b781050f824784218924302e6436481252438f8248fc056801f1bfe380c9218fe3047e4ddc9bfcfad21674a9485f90b2a6ef08fc3e0826d204e4d462e590e6a48700d4155924326a91e2e3e0801f021601ac10c8fad254a06543c550d98b421f1426387c126ee20ec7d685c504da409a700c4cd0902157420e857307f5157624085ad07f504163e08e01020a003c00590230842436480b84390aba3dbc0aa84d3269b4d44386533782de4d322aed0d9202e10e43e08e01020a008c7d680091d56040c05d855d204a16843e187bf218a44bc3d7804d00a6035c00193368abb02ec86c901708721f04700810500463eb400490231d56040c9c8855d0f2a4d0286cce01020a002c3e0902308423aac081802d06a21e543cc881f0f9a4dfc7b7815509a61c340b0818b0a8e43629bfc7951d5600b43e08e01020a008c7d692658176480e0ca877e90af20e442b4e019d56040c23292c51bfb208c41390f70f3a219e90180d88ad700b49c641059c023dbc08290230f820554269842108720f6420e937f02de02440578fe31d56040c2b590290bb20d5c09480b710ce37f2901c001009915ae3e09023084238047b781550122134c04b80af1fc608fc75581030ad6014c3ca88672176480a433c7c108421e543cc87ad0f9a03644339264a6ff010421c9381024d380608280410872408c9bf8e0127230f643e08421271f133420e862f899a12042af83fb0c5e14ea9bfd37f1c0340942d087bf225e380299bc201034e3f8c99b80af014d4dfe05d81050872408c755855d0f2a38063e0902308423aac0818dfd80a615ae3e0820704163eb49bf8fe28abb13343e0842102061eb440f80d908ba12042af853b0a0e14f41d990ff21aa1bfc8134105a02e1f048118421271e409421e84cd0aba04140aa8171024e1c3400880190156107414985d906ad041680b938f204a133421e8eab005a0d443cc87cd0f2620a43ca881f0f7a1eb43e081031ede02ec3bf80d901ae064c233846105da157c08291cd07c205842bd81a523223eb47f181dd04da021a082cf6f0176) (q (ReplayFast.packedGroup 6 0x1fc3d0883f07fa416c44f906e990b1a2437e86910e021a544fe8a47178240f401a806f00423f7c1788a4297830194a1280b10ca9292e0b09092948f27f438086fd207a1a543488689148e050c5258b29165a16ec5784a4b8e021bf481e86930d2a291c0a189fd0d221a2432e8a4b1db6040c54b8aa30b762a9259ac2c507a5292e81e82f11fbe00840ed80171496134c55ec12926460492525d03d1f320d6c1a68b3501a62a72523c7010dfa291c4fe86950d221a2436f850114962af47ef4ac58f4620849524abda07a0bc455e8ac504be09547a48ac7815e404a562c12d207a0e2c40887a700f23d240428ab71806040c1e980b31db52af681e82f1157a061c5e08c8b0b76321255ecaab158e16ec5624a4b8a0a13e4280812d0e021bf452389fd1cb6397481e86950d221a2436f867903ae08fc0428f4900fe1e9c3d188110f5e292c1c59085077a0edc80982c9055e32245558ac701ae2af40f086b101724e4a644c1871911519e00b81da949704b40eb80851e9208fc03f87a1107e1e943e687a3225e1e9c40890c5207a055c52583870696519c0ed8017025605840c480d32851519e005802102563b6c0b081030311292e17781d7047e396c72e835d077a0edc52581db00423b6c1a88003005200ac11d82350b961faa525c193003608ec20185c30b961074841843b20de41fc2a88442948f27f438086fd207a1a5434886890cba292c7a4842128ce291a525c9fd0e021bf481e86950d261a4436f814d28be274c03f85010f4e2044a358edb14960e2c1788fdf00424ca40354a4b877a404c52582f11fbe008499491e49497276c0c38a44948f285452585bb148d51ae34889fd0d12040c4f689d70b76279aa34c34d0225517e11f825f03ae3f7a4fec7010dfa1a5434986910d121974a2f946b13fa1084a34801f0122055481e94711fbe085c1e9865506b62922a38c2f10b0a291aa34d46b1db6108481e8143020651bc3ca87a10f5a51a24fec6fd0e023d244fe8edb207a053403c87a3225e51c2a39c35f148127f637e86930e021a5481e945f029a1a24348946b03f251cc4fe8fdea8e7097c178807f0f4e1f6c927c585036927f601a82170042404c03683fd010e493c83749d393a627d406989fca8d740f4a398edb00ce51ac7a4814d1e9207e481e947920260ef4a3b547980ce085c16082cf1fbe097c61854779e9201e43d3918b207a404c12c82a8a8d740f4059901307a6050c1de946b28eb2a7c5918b3d81a62cf2a39d03d28e21e543c987a10f5a1ef4081946d1e92050ca398501010a02040aa8f990176168406b907f05e23f7c25981dd0902064c82d802d0ef951ce210903d15360bc47ef8023012e0b0480983d3077a2a7aa38c10328dd51ae28084b8a8bf1c0437e869328be51ac81e814301fa3b6ca3787990f9a1e543d08343207a01e47a4906f015e108407e9013077a51c40c881890a0215440b0810d20fe03bc9e65471877a06442a385510a12133483f546f83f2014aa35c7010dfa517c76d80fd03f240f434a865d00a61e543d087ad28d610847a4946d828e01e2a35c0fd207a050ca34d03d00f23d24a32946785e23f7c444c8870046404c048815507a63e641ad8888a8cb27d406b815501763e62a31c14d28c3097c03f545f8e021bf481e86910d12197c837806900c6050ca2f937720fe1544534850113f5517e5388a6b228e16d4536545d8a0229a2a2dc67d0d615166298945787661cba524ca4914c20d7452a437786ee0df41b58c6098033004a2a8b0506ba2c22a2acc0106c20d9c601543b84d24fa26dfc0bb28760462600cb0718020dcc6074c1985e236fa606d455184e30341ae8c18a8ab51546078369180551561b183751801514e93c804ca8a303b4074801ca89f45cc221544d97b218a4a12544b825a142aa24d1b11085511e3d09445907e1112a21c64527d142fe85f81b4a88303cc00e543f8cbe4462a1ec5a307f550ee8d887a500fd50e6078801ca86f1af467a86ef10c222baa1ac517111950ce2d1908899570e041b38caaa863328c5a5836718fd50be8b98444a7ff4ffc222542d883610343228608a8571e344544b698b722da2a14d15907bd509e35586a90c714366152808723164362a12cbdd19ee16ec682542387b2010443751a78e3e469a296c16108de14b2866c14f278243342745421a76220fc40f92c4a83f121484b541d897a10ac40045118f461e84410883f07be110c22e85470a17142c2068510a8370ebc14a5419899a505e240929686b31b441ac541580da01bc0f49374a827432c277538582e24e1400a80a4a713007c9c454118e2614aaa07c3430445503621985cb24b1036e90b80db06d213b294ac4c12529502e42d84eca813204c42f54078f8a217aa02c3df10b613a2a01c5c70475500601683e8a7ff45cc1ef5277803e49dc91f53fd887e029a9c4c42327114fee21f923ea7f30ff4038849907ed184e88981d48c17182c2078612a7ef18a49fac1f30b594fce26c8126a7e31b34367841c8e2f0e7438b53ef8012004c0ee53ed850208e2851c581214534061d087f699f3010421c80a699eb1af438b4bdf8c4e1cba5edc6230e550d6608e835897b333d45ef8bdb0b6a2f6267accf90b7616e467a4cf99a0216dc67c53eba1aa439c4108403108211129f4c5d10c1d4f9e365872ca3f3) (ReplayFast.packedGroup 6 0x112498bd317107d330639f8cc08c670024319549b802616441fc482f886220bc993549980760fe28fbc56f0b55014602891f701ad525e94f8050809f4eb4027549587221faaa49c7c32923431411d548f869a04fc08c548d88420554447548b866e0beaa44c21103360752a2fc5cb28bd521e2c585890ced521635791130b8216f40fc857b03ad520e21e80a48c4310e4422883d110a20e4295852702c211bc05583fb04f6166431054818a9210ac22353cb881a4f2aa3fc43f0082168c1fc4105907e20f4420881f105244bc08283e0a8fb10b4223542f8b16162492347ffa85e4352203c5c704a20d3420387ff2362431408c8005280551ee1de82a8a5271304949524d8296153425e924c8bc347f42f05465806a02b4a0ad23f263a50529ebc41f083617ac2875327805a0faa8b6c57f22d94aae1ef885b09cd45b641285430bbd409e27592ab10bd21be1ec886e998b133465cc41f27ad0e5e11b839704752ef620f931496530394446432986521ac2021c043264d1f2e03c916d113d194656888890e022d0437e8ad10d121a4434987010d2a22243e583d316522ef403280b50842194428484cd277e31c466280d5167d194621084f9010a307c612893918461cec328862318512ef61e98b2907a631ac65c8c1b01aa5192594c0fd177a51ec813855b165231c406a8cc4a8f708fc07e825528fa51d4a3d53c982aa4f22a3ec0fd061a0c74084822528f7075c0a18b291f912ef67f48bbd28f3018c1a1947528ef0c741124bbd847e075c7d282f1177a31caa3ac06328e30d0c0864b41a8e20efc5a0547187823fa2a34c171025551968418b3aa8bf1c4c30d53d5869a303a916c3d316452b46444870115a248b4a2f80b127aa1004215842d08523b5476c8ebd015e0a3c0208e6f212605840b891a11d054f569ea946d015e39baa2fc0b11d6148b60588ec695a31a2434987010f962b449168143020622241e094650322011c34a86910dfa517c2598c8928d151963e487a128da5192a34c3c10aa651a2a35c171279951a625794690966050c5a184f919b63364023906728d616ec5e8546b86860ffc086843501d614f2a34c2c9059e075c7e482f118e6300c5dec1a91779517e081814307825194a3692db0f4a00b43e681910aa6517aa32c0af1e65517e822848120cd48b656888890782050c0818b298ab648b2568c8890e02409c023855b015e2ca45688448a77f156c2a99066a727133421a853aa6474efc0265261914612ba8b7c02d009945162dd8c24a10b019405a5083810a09d283fc2d107a53e6659d8b35161539761d28ac69cb7210c2214aa3874a05dc18683d08f97222434a87010d261bf428087cb154602c41e98ac11cb62d061e28fe8958351d456080d11681396e0a183c128e92a8e34986950f96222438086910dfa1a245514c6da2de01e25a0c0cf18d92b065608a9e967b0f649304aa38a0213f436f8aa2965305040a18f1c95a320fc42387a10fa201e478e8e6f07822a96081819095472b442a38b2915462a9459e8eb10abe033481a842b0886210489785bb00a52cf655183c1153e0f4c16585bb152d2ca62a381031d620f042af8ec71daa10ac221883f1652203411f8b35167a0e2a594c83f108e1e843de87d100f216840c68e6f1d06058404b800b0e192b460a081431e3a3ac40818ad1158202bc1e94ad1878a02bc7f44ac19582035456847cb89521f2a587c56903bd281e09880788f971a2437e86910e021a54444850109fa1b7c50380fd0a8e157c24987cb078203347589035161e10ac0fc8443275a014a3e5c0fd1682409c7638e5b16521f2c897804c978301045e04e5b804e00b45e09044968303f45a08eb1206a10ac2218841225e0134013802d203a2f0621c83f6968303f422488470fa22ca60a18190961f0f141e08eb11fd25094164844903ae20fc4208fb3103e44bc1f08053035606a46024ac7867e0f42503ca07028605045634a0780ca017403180fd0a8e281c5878191078a02c47f44b0f8f921e8403c8ac7815a3c72503c3c103221f243d0880d15ee281c5948b41166a2c3c0d38ac6940f281c5638b3516752b1e04b81d700f23bfa503c1a903560e2a4feca07140216ec4f8488f803e0242444c88f13fa1c0437e903d0d2a1a44344865d11123d24a2f906f0a8e01ec3d08a47907e1122444c4fd0a0240f40a18889015e404c1e983bd168a2d042dd8af49113222450089f513e206ac7ef488f948e03f44fe87010dfa40f434a86930d2219745e08ac7111e3d242108143111232247ef82f113ea2904a328a4502aa05fc3d58f99214a02eca34488f8e021bf45e08edb20de1a443498695207a27f452380fd158e198c32d945f028e01fc3d187a5225e1f340268027005a416c574843902c203ac053818b031215441de907f202613342409355051e0fec447853a990b00249944ac781fa2b1c81e8f49028e517c03f879f214a1e8c89787a1107e3b6c83780b5009a009c0008445080210ac216907f21060a3c849816102e204547cc4ac79db640f464283bd158d32160578c8499130cfc8a283d0990b41bc81e81430842404c1e98c851fbe075c0428509167e13342a8907e990b0bc41008bbc9783291c4fe87010dfa40f434a86910d1219745e08c8519123d24210903d111251c47ef4889911240f2644c14d28be))) (q (ReplayFast.packedGroup 6 0x547e204951eaaff10a4abec02d020955ee2c881d9042a425aabcc64b087a0a3c2e89212aaef5454a805575885655ce26387b8aae3075c9f782cf2adf0adc0535371897a172c9b8556d82060d4400080d6aad74d9c0859566aad310b4214904eaacf10f401a80b1273555962638167022d558e43384eaaac30bac1738128a0ef154483b555f814a05b49aa555d8a9e110aaadc55b1c31556628395578a1655562698156aaa710f40b880a5055e02aa970c4dd25c1452e1f0914b25c555461ef954fa2e61122aa6c40d08361842aa5d0cb23f1552634a9118aa8f11f433b5545801e006c0ea5543887a02aaaa0c409082a1842a9fc69905fd54f632e866b0b2554ee0208ae92a730feca9bc6ad01ee0c8aa9ac33529c554ce2c2950caa630b5c16c833d044554be87582d4a4b310cc92c552d958e0b72a1cc03504260184a1c552baa2a227aa94d3e12a4f20fc3d093c0aa4b0f84a7bd173290153c698b93e0a91f02c40534389849e0e22a2fc243291d5156219945e86ef0ddca2a53f988524ec2851c03b27f136fe09b8dbe84c7098c85150a7848a429a2aec4350ab918be21a862e8d031a04a7b5489848e4e8aa1ec02129111b161ca94f087330e643625433886e50f2990c437286549de0569276a42f13549905191887e464209dc13b242d548e21e8175076202aaa90c69505f9547e20a860eaa3b172c11d551baa2a1112a8cd11903ad545e2698b3caa2b45cc1f055138f4e172ca485511a18a500aa86c3e122e64f82a32c4bd0a514ede2e58549283a4eda8a4d1490a5550462a59410a89f1a642c6513ba27618e29a6c79f2781490e98793c0800f43dc003503d85c60b7c81cc10301ad40ce2149326a05713349bc5021885a513c9524fb7828a490a7bbc54d097a433270cce1920553c868a5926890ff207c43f4eb58b3a16fa70dc59d151d386670c8f21262e1124a86889f204138668158e19034a3ad470d84292699386e222883f103e386c86a92a5207a43a47db4e1b834a02b475a4e19a05640cc7bb81a51d6a007c70d8e1928ca10f481c950faa025124550550d834a3ad42a8937720714f2621a841ca69b0ff48105033834a3ad4056938b20724d344478421019a40cc2a8842b097a069475a80ad111e108c81e80cd271f171c9d9534d834a3ad49c59039025a055492190328faf1f5c3f15141a4f620fa279c4f3083906960d28f212282482e0a09318a283069479092db005a408401380cd22821e8c3d08821107e0f7c224845d0aa2155c81c903322fa107c2bf903ca28306948c18f20a20712f427550a1832a161485050fd848a437281fc41d15870f6c90541a5834a40aa366c00b001e4d320d2c7b52066108436685470aa240e426681a51eee0554284845d07be209c3ce8351005a408421e81712281069608180bb025e069422e90fc834b1ed481984210d9a154481c812f0176040c26685470a0e142436f8ac306a21e4c3cc94530efa1e5487b903f01ae4f240d2809300463eda81fc23f22ce1eb440f80d707c21dfc0d28fb704da440c81e4ac3804e00b48be90208d9b40fc221883f103e0f7c22e8841225e1ef43da90330842040c1a88053004e00b4810843922fa40e436684d31eee2a8609785a08d9b0f6440f845d07c2108470d8e19083a170c40084c71eee055428785090d9a4e3c1fb83f908fa124c2b9867715421a5406a8ac2a71f12a425390d50b7640f49eb8adea2fb0f6421c84cd0abe120420e917d0a76141c317817521fd40fe3da90330842109c2158429085a40e4810903f00820f649c7550b84da18428c3c0af27f9219e20084428f6b155c2328103028a461c3ce87b510cd4c960979324aa13000c0d85507897a10bc3dc55058c7a18ec1d985d92a0714c439653af840e4ebaa80c5510891396e274842b2196396a9e4c57b025a02040aa8f7701761df406b819305da06940ee8fb6a52310849e4412182424a429cfd39f07c153fe01a80b127f9190621a843b0b5518ee32084150c7553f6241853c8ddf1afc37754fb8a322ca2a7cc69b05f953de1bf81ad05ed516e199945aa9eb0cd43fd43298cfe0ca2a79c3b10e5d53c639c94ef8d7a1c62a76c3a90c7d53ae86b90a5047208d42028005023153a635886ef10c22252362c6c50e3150ee323943aa9cf0cdc34c81cb05fd53962bd9318a9c70e941e854e186764462a6fc33b0d1e0bfa1c4c13d069a01fc1c492050f49537637f8274a4fb0ea45ea422d845a08bc93e54db832a4302a6cc8211005535e467801ca2d70d043ab916aa1b7436c15254d58552436e86d807ca9a71a2c35c548f89820d34a47881b27d953461a18322a99f4c5c22354cd82aa025aa65d2e5107d5326020801ca98f0954a3d54c58cee47fc1ee93e4a987040c9135241a482211294fd29f06a14fb62e593eca4a302ec3d687bd101a036408c838708ba4942027c02d009d530618e821c809f013c44f54bf825e473422254bd816a33e2a5dc33905f552e689794b78206014aa5ac19505461fc48c590bb108a08dc20184448c4301044228621110a52ce202861aa96312049c954af869a08eaa56c28f015e33e2919c5cb246552ae05d87ad0f7a203406b94a9822605ec1c245158a2a13aaa53c0af01295296287849b0a19528e1478cf8a7674ecc22054a1a62e1112a4fc68f05f94ff614793fca93b) (q (ReplayFast.packedGroup 6 0x29bc01a806b144a12b454885bb07c157e601a801f015a23548ca843d1bfe4e6491f95f907ae2a24afe81e9043e0d141138a910b6a2a3aafec3d7151201ac51284ad2bf716ec54855f997fa01ac8b98a25095a07cc54885b9151d57c600f80ad006a10fc8dc931d2be237cc9528fa522e62ff40b9816d2016543c7b3484390865402af8d3fb04f610fc98e80ad2372007c01a95f12bf257dc0fc889f254a21148c582a304863ecaafcc43f2bf24fec13d931d015a46e400f803522e6086403495fb24920b948ca88c31172034c1ef55fb83f210a444f884523160a8c11f8093084257eca108f8eabf7227c41f87bd085250845509072abe34fec13d843f263a02b48dc803527164e64af855f9803e02b401a941511924652af8d5f10d823d643f78fb2abef01ac9ba91951bae080c45f55f1803e45cc5fe82e7232a36e4462834d1c1d45ce035937505ca0ba433186730b1a076a05cd5dd2be23ca405c86c11dfd42be01790ae8d83227c07fd173254902e6af88f0f01723d1c9f08845110a5774794842901cf1674ada40b9abe21b04149829104f610fc78795dd1e5236646ce8035113e20fc3de95fb01ce17342e780ff01723d0268bc24328f502e644f884523161e442a888470fa220f4414883f103e10a41ef80b907c2119c230816b09fe08f23c8c3c304120a9a11ed5f70f2200c41f5416b877205ac0c680d1031d03fe794843f113e211442a883f103e10a4a108d17099a3cea073cf0f113e20f4414884510aa462c41f881f2176211c13d84291b3236746cd8801097657f47a09573098a130c77683df07c2119c2be937509fe02e407395f90645039e06180fb025611bc1a583e9000608f205cc0b9005e03fc0b4847301cd57f625d8d179e1e50841f08f3b0af620d42af86551e9215041e2855b0e1e18dc68b8748abf700846cd8035013a4dd4035821917fa49240b98eed15423d02360c035212657c4aee8f290852227c41f883d0f7a207c41c86c12bf52ff610c821106451b062e1840502c210fc30a8f0f1b323674a1083df07c23cec23384610afa456c77681711e821544295870f0d8218fc40a865511621ccc2b287171e3a09d41218bfcabf757c4aee8f29113e20f401a90930852366cafd821904224924776957326b23d02afdd5f12bba3ca401a8021113e21148c5883f103e42ec3de8841107a424c21483df07c2119c230857d02c257ec7a081711dda02ec0978113069a3c72afdc7b90af620a40b08f0f1b3236746cd9573098a3bb427f816d02de1e14afc8323033609d40ec55f99b323674192827f2bee0fac001823704863c72afbc59f0b6e1e441dc82a684ff09f413f87908f0b02e401780ff08e61e12afad5011e1957ce2e39572a1b30ef486c4a9987be050c54c8384abe35224aee95ed1e0d57beaba883cabdb10a43ff55eb8b3a33faaf4c1672bad578e8fe889eabbb00d41ec95dd015a007c8ca937eabc3171c1269284abbb5774af095e31dfd579e44295b4abc71614abb93771e815786aee95e31de6578486455e58b8a481aaf1d5dd087200d41fe937707f216642bf95e32aee3bf2af1c2030b7d577621c83d92b5257741fe9414a3fb47f486855ddabba3c3c86a95e190422104a8093771e19577e1d482948fdf090c3f755dda91210e401a83fd26ee0fdc1fc8f4108de166421585512a02211441e8885107214a477693391e8e56d62e595b4a67310e401a83fd07f216a41fb848507b256a4010933900e2086484b92492ba5576e0b0926cabb3005c0ea55d78266487aaeac1752ba70a4c84d55978872565a968c135020602ec96851c9887a05c48e4812aa2b704bc8ad487b8b6e0a8a3eec7dd0bc9187e140861e9027204c43d55bf89b2157c84695be89d304d427455d1802210840aa870d01320242addd5bb0aca1bdc37e913f2521533621094ccab9f429455055cd852605d484955cb878a154c0c655c9aa0e49d625e854d028a119493a55c7818604aaae2c4212b870554269850ea673042c9ba9249267157061218133069a4fb440d95648a53059c2638528a49b131c9588aa090bb4934374885c880f04cc20347ef877a04cc1a682a529d61fba9b9c14526e556fe0aa84d3024d56f6244850eab7710840aa95b98aca56baa0dcae9283633e2adbc8452a0156d6140861cab6705dc08d801ca82b00d4056801f282956c61e282a88bc31784a8055178842545aad7c50d0a1611ac92355ad828e0632ad5c3c1031956a601a80212329529620984092949569e14580a9074a0b629a3c1d3268d4b9e00592e6ab4b0b9417481dca91f00d4a475399807a4e62ad1cfc51f6e3f1aad0c5851f952b860b88ae12125567e1ec83ff11915676206841b0c1d566e01f9354ab330a2c05455978d561ab402083faab2b107c30593d70c21564e2329404a29b453403f5513827a0d34a89807eab23092c1278fb480c30184039558f898212f47404b7da58a2df494a558d885a10ac83a558b885a10a475f5589885210ac75d4f219e424b12ac3c5310a7212caac2c5852b0706549cf54398d560fea030c0b119f20a2c574843929fe00d410d943900c20fe41fb866901ee425aa1cc21b016233e4145828715d210e41ec94ff006a465445a953707f61aac2c89438a66b065499a52f7883e4bdaac0c41f0c12106c28353b9883e420437f93b91971) (ReplayFast.packedGroup 6 0x32e31793e4806721148c5883f0f7a00cc200842b1daa3ac41de8243054a09ec84d816102e2456c7414033907e207c42387d1108a462c40680331d620ef412182a504f608cc84d8161153100ce41f881f07be211c3e88845231620341f28801089a3ac41de8243054a09ec13e909b02c24b140a18a990196062490f86c9069a038401985511061032e41f881f07be211c3e8880d107a050c54c81890462032c3be427f9d7a227c75e885d0b9a173c41e8829108a462c41f881f08520f846f8802f04fe37b41f3427f907e207c1f083df0d0e21148c58d5d1ab2112c27f8eb1077a090c68b82a5041209fa6f8c83f103e0f8441e8829108a462c21483eb1bdb16dc68b8eb090bb3af441f8429100221148c5881f1aba35641f083df0d0e113475883bd0486345c152883d105220fc85d857d041216dc1f58003005e08ec13f86c909fd06c642e81b11bda36b47884ded90ba06c4af68f072386540422491811e1a151c2ad8f0b099a505c78947158e2a077a6d6c42d0ffd2176a4481b1817239bc05a81b11e8e10b49f08845110a3d1c78782812b6a1674105864f1e52289451e81e9283506c605c8e6f016a10fc78781b105263c7413a83bd048628bc1e6833d0416284a0d8c0a719f2009c8148f28817302e40d88de9291239020d8c0b90362384c6fa8dad1bee171418f831b052a007c056831b064200d491f80a3081210f40498df102ee08fc6ee885d291a37b26d6cdf51bba09442e393fb04f64b4c21f95971bc210a40568dad02e252346f8885d1bd936b612886a906360c843568dad02ee04cc1a6840729d612ec41e853b0a8e1102709d489015a436418d830f1c260f341de864f14c14366acb93fb04f6384c12190d8836302e46cf8d7b2b2e578c6c140b9817206c47848ffd2bfa3ffcb058ffb0b8a007c056857f2bfe5822b05d5fd087a47840b080ad003e4e2c7b08fff0b8a15fcaff8b7d1ff157fe2108093047e481aafed3fb04f657f48118f9eabfb4b4c21f95ff1ff6582c0758fb71ff215fcafe560b9ff610fc98e92d3015a05dca4696099f6e3fe2affc43f263a02b48dc801f1bca00d4aff9607a6ea01aaad9c31d062e066cad95023a04657828b9cbfd22e557e60cd81da8363522405c81b11e655776aee9066836306c40f6cfc9038f090480b41b1815a06c483681c720ce07b4aeecfb720c107b6a4680cd2b823e220e3c01f015a38f401a843d271637fcaff91e1247e50547c4806b22e605842548497094607b45be960720c106c600f80ad1c7a00d421f92d323724c748b982192bfe2ff4924906701e23e247db90610842024c06683cd17aa07141de834d12c502e6aee80b9038e06c2af2c16116f94e3618c938ca473150c2f35237874a0f328abc5872bc925ae91b81128c2f030c00e418f878a156c0c741c7a91225aca8386172a0e071c1eb857f22ae5454b0451578212007c0568421111e024c0aa823f2bf2455c209843f0dbe193cb018cf6838f541cb058109003e02b4210888f0126055411f95f9082610fc327857f22ae1b7cb019239038e33dab01c4a90946141a8abd1570bcd541e214842b1fe1185ea44896b2c06185cb04883f107a207c8648fa31f3a3e842e39506ac07580cb05d1c32c131104a8096058aae400ab01c57f006a02b400f806b0842024c0e395fd087e193c54455fd806a02b400f806b0842024c0e3888f02aa4784afc80f111a207124b5c0ad087a37fc91f9605021657f4b0481e9043e25acb0155fd885a10a47fa8ddf2bf95826b029239095a12a421e91e102c248fc6ff938b2c16185cb048dab16fa37aab04c27b26ea0a440f9864f2c11185e0568616ac17581491c84a3095a125c254843d247e09ec6ff801f015a00d48b98313052207cc0f6864f2c0e5826b0485571a322f942dc8d1aac133fbc80385c710ff167430e887f21a9581e00f8421099a141c29d952121fe1b2c0ed86fd0b1a2b0c2b8841cac0b007c056803500d61ffc2148ddf2bfe3e7412691aaac07007c01a95ff0cc619bc33991951bd6376c2c6870b0afe1ba44de496b815a108400f8093271600d4aff81c705ce46546d58ddb0afe0d344b556018386522aafed1b926e957e698e817723c157de2ab95f188ca55428e1d189107d06c605c95dd036146ee9f0950120f9386e83e950f1f2d2a3e216842920b1185e00f842104e2024a0d8c617104221040d891e1087a2a3a0d8c617104221040d88a8faa02227c82941b182c2185c4128a8f03f24e2c3ed801f015a386c6f98f672bfe3e942c28195036208fc049842116fa4012856c71f2159386e4108841010e1112547c43d247e37fc00f80ad006a48e454782910c9e57e2547c06b22e64dd4afb8df28c2f185c056801f23c21024049823f006a028c13d92d30c9e109c54781f9044e46ec7f98e1b202146ee22291c305452a3e32795fc8c2f058405691bb1fe638a49528fbf2be24164327842d27c220f441c95fd0422089c10c8a8f24923dfcaff861720a557fe056843d1bfe4e645fe55fd815a007cafe55f19c52007c0568035087e4fec8dc931d04f64dd4035821924923dfc3f7901ca37757c43278429003e02b42228a6f107e1ef4afc95fd044e2a3caff83d7151216748dd55ff806a007c05688d5232a086410892492bfd185eab98551098e185c29555ff8b3a3e5c550907cabfb))))) (q (q (q (ReplayFast.packedGroup 6 0x20d6019883524a65312ac1d5ed1b5a3fd2a62cff3288b10a4a5048358066097441a8a8f291200ca41ac033106a51147bf94cb087e5404829817109b23df48ee905aa913511c97148358066511497187a1107e540441a9052a88b50240194835a812091497187a1107e111422491810802156c826905b106a05848a95409a996227a94ec4c125394ed667c81f328354e4622e9390a69710ccab952fb869a4fb2938c00524e14b46274940725294a462e2861ca4a34b1442d84e8a437058457452078b964ed28fec20b1bcd13a6260846509d1459e13d9022a1a309349034fe9885a3b5a7ccd371107937d693d882a9bcf1614120958290db1ba409f84ea83db1d4c87f41b1a9f2446434a850a81c31a9c25b40b987460a52019c0b9006606c443681ed1ffa03849d78f9e9bc7081c9d54d5d82060bc40a1929121812226099810305e2486a070c1ed1ffa21b40708ffb2c123fec0668421004635747b084d3251e055404b8103028608fc444850908ba3fa2444c0cd0aca22247cc4d5d819a04cc6fa934b0f7d03860f6886d01c237f47fc488987824002070c0cd03da3ff44368d5d01c23d8243ac3e110ea1792070c34d04a202ec0a181030abe10846f18de701c222241a887950f5a1ef43bf94ab24a2434408981190332065c17782f3076e11840b184c903bd22261288103000600b4a018fed0fc647f43d7845d21a103861a680bb0286040c2af84211bc6379c30a80e106a21e543c987bd0efe52ac92894eb0226065c17783b702c61faa070c027005a03847f644758266459a0f6c86d08ea5224833888903d94a4600280d6a2cf57a43e487bd1be9222601181031f6e418421080cd077a050c5738f89251e055404b823f1f324a4422e88890f2a1e643d687cd21a2062405b92fa9f3315941e98f9909522a7a573c16715ce2a82868c14301b1357621e90d088eb52244368d5d1bfa4182231c46308be11d26fec103258a11940a28dfca0534b1487c92d09abb3574836843d205243460b895bea05303347098f889abb040c81483510f2a1e643e6855f084210f406683bd0486050c0c481612b7e35747c45029804e00b4070904496831dbc1e9486d90da20942a18ec721a23a72436d0d51d8d06c601980b90362209c3ce8f09111239a2364c3a70e5d178ea04838a836300cc86a8f32806702e40d880330d9221b4a62842d0bc6462480345e38bc610b47f58b4108ba040c7f4c14320512d06216842b201a10a45a08ff48997132c41b45e39d4a10b42e285e31d42540441e95731cee540441f881f22ce3fa47db8e9e9fd3432474380230842134c0aa809707be08fc7f445e3885a576c74f94450b8a178aaedc42d2841178e40f91670bc546268c49417907e4602436c0330d9221b4a62842b282e3f9aa62c7ff0d913e96a809002914b1bdc37e94c490db3e9436480332bb6010421f848101c20fec2cc87ff231220fc43684030f6a43542bf8449104a16f42a3855b0a861abc80485df0e3e4a5c36f853f09b21dd40b08f63076a2292aedc6c90066576aaf1c81d21a9576e3ff84291fc2505e12893ea9f4b1b2401994172bb63a842158fa52a01576e02080e12b7757dc74f54178066505c364541da58a11940a29413a826208aa0bd5ed1d35463636c835a9f4b20fc93d84bb103e459c41e85c71f4a3a84a0e95731d3e39dc21081551d3209441ef8fe988ba46342874fa59f4a508474f4fa5903e459c2e385e388423a6412883df08ba09fc2f146c980661b248088fe92a663e9286cc167098e14aa7f4d01127c23a8c80893df1fe620fc42088470f5a42ec40f912f0fa20f7c1f0845d0af6505c8088ea308423fa45a0900b0aa2040c1a890d90286000c11f956d03220d74a8e4b41884247f2364c0330d923a8a246c507091a1dc2364c6c91fe601045a094178f6a40129e6c5a907f52d063648ff30842032c80585512a0220fc42387bd0fa22d02755c1331beb0d34ab24b419fd237cc6fa81031542050c0c88f6716823aac80946c9aafe1b249fc90048d9310a4abf84430ab6404c2a39501201637cc6fa84211fd2133436481030286141c22e9028a74b10ac3ff53798b3246da8fec4cd087201041ec84810abe45f47009393279a141c18e830b0e9a0434ac351c3a74a06ba8d5c19d0af14366081805303f2008c04b81d7025a0bb4ab64033a91200ca814cdfd07bd3aaea8b85d72b751e5e3f795db1149032e1ec80ca806700cc3cb8eab15324f848c090789d5710840198eab27c2540481d907d077a10f444f905907b2010470084810c9e0c2c18b83fb04160f340f58bd09d572a640194e1385021fba3cbc0330f2e2a648c09501113e1114224904d20e610042a3855b090241ec94b871f0416136429f8f8f02c240bc68b834d02661fc43de8116845708ac153479780662a643cb4df1869a04cc5984ded8dfa141a6aec34d24a11e5ea8084e10c2a111422480870a8e156c6ae8103077a090c105879723b5357681a8481275135661de88452316090c8ed4a99908244bc444c103244121762668eaa906301043bec48107f51b2621084cd252e11ec37b8889298909fe26686df26f100ce019827f088a091c8d5427fa3fa00ca070c3d901c100ce0198ed927c221148c58eb104fb0ef4118c28104860a92019c27f008200cca808ed507b2460476780e18842) (q (ReplayFast.packedGroup 6 0x56849528fc51f723f1c65c859d28aa3f32b2ac6ff2021588685580350162494cb1080a7084e594e0a0807f0f4620847b79651a54a3f2209bc0b1006a029c21e814100fe1e8441f9651084e028c08594ff24923dbc83690671f12172c09b56519c9e540471e564f8cd24dd2b0ec2532c3941de2ab9076ac9b156482f564b967e2d7c39c8b60ac930b9c1ab866526e92c26584964797aa3002b22d55b01992c265828129161221f41ba8b14ac43094cb104d059a0a33fc2dc8bdcac874b5c76156418226045c0028405047558fe09881471ee558861279620ac7b11a422d563b899a497ab1cc215041e0c8a501c9f10b6e280ab1bc301145556562bd845d2b29564611f841f256a53c4ac84049835e000402480d6ac6b093c70c5625883e182cace96250a1958ce12780ccac63159c615562f86ea2c92b16c4010806466aa57c195295d58ae37391f8a453156c91456298836143ab13c6e709dd589609694e4ac4704c47c7562184963ecab0fc57b2aed553eaa783e0ac3b092c7e4561b874e18fab0cc28705164dd2b0bc147019958461449610ac2b0b9417481d4ac2710f40b880a4ac230a34191560fa5ae3f12b06c14702923ab2b05c559283922de17288b6810f021c02956098082083c2d481f6abff0504081918326321e8c2bd912f0f5e014c043956cabfb22b438c55f9869a500c0028112ab9f429498b80aa87171b941e0838aab7f13642b1925eab0703ac08655738e1e21cc39e873f1501552e26f841ca5834dc40a992c0a9b31f7c99a54c5910a21149f054b98b0e21d2987d30f24d136f66dd8dbd064551ae03d81532a961e9206ec82321ee0372a26c2f11609506634c82fca6df1174096914ea5074a0c96253578b8a177a99cc6a90c754c5e0b081128997166426552e9897a3aba948c57b21a54a2e35386a90ef1482625d94d8a3df0d3493551e3a5c204aa8edc1f92755473614687210c7546ee1a6813d29d64b028d4c3d9167a18fc9f284d1235145fe283913f88d644fa881c13102ce572a407c6e3101d4046283850d08ba4016096914c8adb06642b64ff3ab2e388a7b4c13100e92fee2168f6e826f04dc9a592c095c3153488149e9869a53aa12ec4d915c1063e10c9096810f07e417681d68067063c0438ffd0066094c0c780871ffa478c01940878066063c043825d1d8e082c97194b90f4522361d0887c8f230bb49f746c7a492426a043c033010e0ff49bb818f0d8e0974833906d086610e401a83f90b32460caf387a68d8f00cc12e8033010e063c36393071f911b1e9bb90672b2e01dc99c92e31f12573c3cf45c9a14a456a27fc3dd033a0072043c03304ba021a25fc5c9098a1ee205bc5bb16c9021e0c7808700664114836824526da01ea043c18f208a02dc0434471890e12ba11ec4d3025502de238842f087e00cc0c7803500ee4c1c7e4802125c609143d3879f0f461e948c590c5105220843e683e10b0615f411e91ef02c202dc03880fd028222340c440b7a14a390471e8035042208649248f8913d23da44a38bfb016e0712238c43f0066063c01a807725c609143d3879f0f46462c862882910420f842c1857d047a47bc0538065097d08f671f8e3b04f610bc3c882a505460ee42db83e707d611cc2388003047a08dc11a86c709fd12fe019818f260e3f2497187a7231609140108035097e09ec04e928b00d512fe019818f260e3f24010843f006a029c03384be9ed304c499e44bf8066063c97187a310420f843cf8829214a1e9c8c58245085e12fc7c48131267a27a400092e9054512fe0b6816f097d27a685281312ae608ccab244bf8066063c97187a310420f8412287a50f9a1e7c41487a72316144c0bb888d0af650a422e93071f9210bc15484bf0b6e4d5a25fc1610a26390471e8141031a151c9df84b320de1adc3599249223257e2043c18f00664b8c3d1882107be0f842c1857d048a4b8c3cf87a7231641144f48087097d27a62db82a9111b0ef406644bf9052419c71f8e3b07ce0fac237844b005e223442584ff097e173c3dc44bf897e13248308f890abe51aa265c42d252102f605e80bb0995170612993ea831f00cc2e0818f00ee02d47f989e92b062ba4802842d085640340b88f69026245fa802c0330b82063c3ff8ff393d253c480849e993d2494c98b84492a0246042a3855b20164014a0c901293d3494c75190b31fe5063e019825d031d22de19a8322831f00cc2e0818f116e01dc05a8cf904f6091403d87a1107e4f8486e8ed8916f00cc03b80b50c9e0ffc537418f8b8200cc03b80b5116e2ba467c816104f627a407e824500f61e943d087cd107e111421590dd0892151c76a818f2302120476d936f1d9d27a61228cf904f601ec3d387a30f42462c410883f054a0a8c1f084490b6e061c4f5862913d122de0198077016a46e41ff88b713c243b450d9445241122de122807b0f4e1e848c5883f113e112475e818723b520d62c2939e8b8300cc41a85c126ee494c525900a8b8300cc12e85c1006620d49bb93172375170641a803326ee170445b8a4b8856528245bd3071fad170601988352b2e01dc0109339048a0ff401a843907f222dc2cc937700f650a43d3879f0f461e8422e8789214a208441f83e1088a11242bd842b0a8e3e4c0988a4b03f2018c2e086af0971292e1fe8439006a428ca268a4b2399) (ReplayFast.packedGroup 6 0x36140b6813703f608fc75a8161050e09ec68c8c4b1df2362c17a4c4ba9fe5364ac88845107a221441c8da726ea4d9c0308c4a9b4f365ca068da69a334e2475a948f050e02c432582dd21d61aac3538d8b2b2e34646824eb59ae6362601096149a33360c6bb8d970b3a4d9c2a884a91a31361609b94ff02ee03ac9b38f011df23bf476f94d92861311e6c18d812acd30561248f14975307ec6c281fb271204dca7f9533188d15b63de88630a5507de9c4813703ee085c60a8ba8840b161475a41f7982a07dc1458287026e4e241028d8b1b0e3be417ad37526cd081660a856d182a07dc1458287026e4e2421c843d03f608fc10284c326ce0084b0a8d88840b305417a8204982b07ec60a8d858492033260ac137271207eca7f8c15188f092478f4c15826e4e2421e84272b4204dc0fd823f087a4e24a8f8c15087a1bfc62341f7826e4e2421c843d03f608fc01a80b129fe028c16b81610c9636142b681f71df20bd4610456d826e4e2421e94ff1e020bd42b641f7826e4e2421c8427087a53fc01a80b1014605840fd823f05ae192cac8883d1072211444282d31b0a0e9462593670042585417a80eb2af607dc6c4d3751b06364c6cb85cb2b91312e77b8efd1e0616742a88713189536162138c471e6a3c8c7988f37254a16743898553104a207444288391897186c202852a988f109caca4ba9840a3be2141c82107c507ee9c4813729fe0a0c0fd90ab26ce008410b82692c2a0ff425484ad09462ea421e956b291e360c6c58da3237a09ec2ce85cb085230e625d9234975315b46108ba90aae119461c4ba99e721544a3e8ba9187e20fc2dd939683f704dc9c48283006a02c40fd8ef91df6130c2ab843d24a202940b88ede98433cc47db8f2e982b311479c8c098aae40823efd24d1dd115b679e8fb71e85130e77d8fb71df90a0e9c48137006a02c4a7f828321564d9c010821704d258541fe810902160bd4a479355050e0a2c355865b1b06368cb2491190b3a35fc60a8c0918960d7415d8c2085eb42ac9b384a304d2085c20f80b10826580c65c952103ae17d485f952c8507311c2699389026e00d405894ff03f63c0477c85cb040a523c052827b02e23bf42a8947d107e211440f888507be496422e8cb91e0508169c494ff026e3c0421685cb087210f477b8efd0aa21674a3e883f108a20f49ce8885105258820fdc13729fe07eca47827b27121f7a0fdd389026e53fc2138439087a07ec21e813729fe476a0fdc1951b0a3cd46c48f231e62172c95192a50b0a56142ce81fb005e209440e90c1040a15b486284bf0f720bd499a84c30506077a8edc19523b55686325959581fe56428edd38923b645dc78f51db988a3c6c8bbc2f122ed311e9c4813729fe476c6238edf1e023be46bb8d73085a172c9268efd294b055c9064c47a91e00d405880a502c209ec9c4813729fe5294623406181620ff403054d9885a10ac7a154a5a54a209440e90c5214a4a14202915a988f593c62351dba71204dca7f8427087a476c76f8f011dfa50c62e5924ca3b7536418481372712055c17d92a50b0a209441087db1082476c01a80b10516028c1d583a5087a109c9c490bf05a6192c2fc85fd2b225294a1880cca9b353fc09b938929b209ec3efc5850fbd536621e80350162028c0bb830d01d65362ac8c4412a02156c7a254d9a712055ca6c81f92b09536603994a50dfe538c16985fd05b531162a890208fbf0f843ef8c44a17f00d4058828b01460e9416d4c47a66a3bba622c195266a43041788f1e975731145d585b9188d3966307860b0ba6164a72bd2a50b0a42fa720c1492c452a3e37c87010be640fa4e9ce571cb20c8a15bc6ad09650aae27c8610826f0adc9b382ab026e0a2c143925329fe274ca788e3d1c824dd24e9ce571cb24dd215bc2ab026e09ec15b925329fe0ff44e9961d151e52824e9d4d900f61e8c3d08821107e4a949f08fdc8557274c10b82ab047e0084b0a813726ce0a2c14393750216196c88c81d7259f15ec90552918f42207c03c83e107be04b4aca49d3826e0a1ca7f82b707fa16c4155807701624a440af920b0282453c501845d043601a417d89d2a52358cc0a093190af65642155c2ab042e09a40109615026e4d9c145828726ea042c32d91192522075a155c137050e53fc15b83fd0b624b3c01a80b1087a02940b880770282055c03f87a310420f844f982ab14054d8620f9360a59f04dc13d82b729fe0ff44358f6f2c2e01fc3d3879f0f464314414882107c24a94ad085cb046e3ee42ce92ceaca7133420f85612ca9593e3ef92a4aa4f159437f8776a7f3128c03553bbaa4e4fe209bc137016200d4b2c80a6826f02c401a80a70822109c929964f26ce008410b80fd2776050403f87a30f5e20841f0857b26c600740cd81371ede39029ddc0350162593c0538217082a102413482d325224eec308557ba3ee55eab27c0b129fe00d405384272c9e3dbcb0b8035014e33e421e84132cad536e17894daaca30e940758176ac9f494cb2956218c36147c98442b7ac42593c15b80b114dd593eb10828b050e02c4a7f80731436593c53685b72415593e355964ea9b341b47e494d92ca158860588035014e5884b2cd633084e5282b10d621016200d4053843d0826109c67c90ab29fe05047b7965780fe1e8c41083df08ba0f843d388851e42))) (q (ReplayFast.packedGroup 6 0x394e9628d35a54e376206ec0dd07bd1b0e03086c31a6a4e0c7344d3b818e58f269cc16502c6077a0d8c339036134d63618e5307ca01849c181410b3a0ffc9298ec72c8653941348dff00c209a430a8ecb019a0f041278c1b186230bc16685b10b56075c185943e8913150424485448f6f05c40554415882a157c23d93ce85070a0c3d146c388620f94030944507fe4f7c69a8d390b3a1b0c73785c50afe43542df8825103a20842a188850f1220a442093570c3618742de920f2a021cd41ce86bd0e320784198802f0f6d1b0e03095db1cd6167469c8d3507ca185428f947d0ab634ec73991f70c9633fa28fc5cb0b3a10c441f8845107a207c9ce888510520f7c1f0844d0c36483c98484670afa1b0c28f90ae9a7734dc69d855b1f2639ca810c43d27353eb626c817122e937fe3258dfe9f27192c7254eff907e21043d0881f225e01e41ef80d122dd394e0308e531dfe3a349968ef89dff018475a93831cc13ad621894a09ca754cc6104a8f887a40ac2668a8e9c97159437f841f2b024f143044dff8dfe182a6ecc02d241d367e05582b5014915b60b38aa1098e15b2409c14305e2098437288129aef059c8d14d7386a24eb49f04c219aba130c6cf47e388464e1a261cd730985068e1248d76800f040c17880bb00a2068c00344c3815e10c40308ec7084609ac2e58095012600242618ec32b923b1421e9613014a39f40b08c20898704b40aa80cd1cfa092417880bb069a130c3f187e50f5e46c490294a90fbd375e6fe8f2e9b4f13640b881249b3f35cc6cf4007800e1f7a6cfc061261639a26c2c161290535de1a684c29ae700b49774d5d819a346612893508d9b108494784d302aa1b32625d26306a1311e9298e68988b00b41039497241d204e1c588130bcd308626092b1252913be37484ee9753432441190f70b0e09846ae4b7d8d2a0c025b2d1bf0315101e260840696af3da4a804b2b8ab6111a54ecb6515fe06ac595493d926a06ac49e487f82ae591a3efc14305e2035a261c1952a3907de2638139069a06542e5824929262dfa0d9c2f1036504de1a68a9c81631f543e4406181621f7c030813729fe3cd403094ff026e07dc7a390d5104221046d08da301625404ab58f42816353fc5be806103ee3f749d182511f6901865be81f70162018400f84c30fbe3f2443f8f5326a208fc049840908424784af28fc490ff4e2ca4695a2898736b426147df803e00d4058888721564d9c204840d232e21fc0588887081248fc143936723c203ac98e8035003e465c13382171f5a07dc0bb811b09fe042c8b9865b223216340eb44c380c2007c5be81f7006a02c4261888721564d9c204840d0842465c8f0923f263a0a1c3ef887faad612a48de47df81d645cc7258fb71ca5130e216801f03ee00d40588dd91bae172c2618fd7087a4e646ff8d1889873edc9268fd1291a3d62109c2512bf101865be813701622ea40308ef91b16361c85593670afe0f84412854326ae1b7cb0c8035014e1024209843d2c063082030c4c305160a1c13d8ba918962df409b803501621f7c21e939900c221fc9b3806b1aee35cc109487f885a171409b810b10fe311a3efc7df042e31123efc06b21aa4d44410823f10823ad4a808d9726e9130e01a8ba9189602c40538411232a10f4209840901462df409b87df02de05b426182171aee084a261c411232a1714037806b0952128c0858d8509864e946cb8f390646155c0a284652b662d5a6c2c06f00d6128c25484130812141c36f916d21a91f7e21685c521aa15fc41288210a8621049ab947d0dbe151c2ab87df02ae14323efc7df1e71312e21685c516fa04dc0108c4b04f64e9477e937710fe3bda625c137006a02c4053843d188b4e9477e4ba983ee2df409b8f331dfe366c6cf93672c3200849b390ab085a07dc09b8d9f1b3600d405880a70146104421e8f411f6e12a4251810b0b963cec92e924d2b6649247764b7d97522df46228c4a9a334d6cab34c4597522df400f80b10812024c11f93a297532ea45be801f03ee00d405894ff20da06542c292a51046432c6228093084241e42ab937309d241f4b098f96988b08fc86082f120752ea65be8ba9188a312e8b3923e988b2df400f80b10812024c11f935097532df400f81f7016253fc5d48287051601842d8953303420f5c822859d0b0a2a1a604c43d2731018601a83d92b2e01848ca937497532df400f81f7006a02c40538427081210f4049823f17525234aee8c45181241ca5d4cba920ce50c47c44ba98b9606545d4924d22ee40d25d4cc451f252df609b94ff16fa3cd4a7f813716fa07dc7a390c910422104a808f43087a459ca474b7d83ee04dc5be843d291e09eca9990231e652df60fb813716fa0bd47994b7d83ee04dc17a8c451e810bd62c385c521a1086e2e5934a83f735bc6b6832283ef2ea49c4813705ea07dc10b821b1aee35ccab341f7806a02c40fb80a505ea05c45d48161271204dc0fd86ad0d5235dc6b790ab26ce2df425493371b2507ee058813703ee2ea49c481fb047e3ad401a80a505ea05c40b0956b1dbe2df4a528efa85eb2ea40fb948f051600d405880a5271204dc17a8217043635dc6b9955f1b090bd65d481fb047e4e2409b8eb518962ea40fb948f05160a1c9c4813729fe3c046d182f4989700d405881f7014a4e24a47828b1752) (q (ReplayFast.packedGroup 6 0x35242ad89eb849e45c24edce29265a356a4ecc41f2621275626680410ce60c4c20f93110ab9274e38f85630eed08b62e08d94822301740fd8061062a0c1c08680af02224ff400487e323220a3c67c86730cc60b9c1168a5b13a634f46a58d5b085250846a984211a92221c1a685951a82161c52949d382060ffc4f0422d80120c4418a8d5702ee57443da8e48822302bc03082e70222296c6ab87b5157e3922088c67306260c4418a811102ee08b4020855c845b02bc0308307062a0b9c4f1822d022636c4086810313ba0d346fd422d86260c4418383151b7a278c0578061060e0c54173810d020627741a68e16822302bc030831306220c1c18a82e715d2278c1168dbd1c5a3954214802d087a029400487e313a6171c08689d502060d444ee879502222002116c0af15d210b40898e251b6210f405280a9004e2ba44f18061060e0c54173810d13aa040c05d89eb13ba0ac4088822d13b107ee02e8311062a144c4ed817703f602bc8c88ae913aa059c6dd81131b61275657489e300c20c1c18a810d020627520fdc1fb06220c5428981770aa210ac0308ac913da131c0b385510856144c337831116ae363c5678d8102263684147843f17061cb45c48647089245046cd4b898c7e18ec2e885991b3637d48194b8385ce15945c4834d1af92b3e289866f06222ba46e4909b051e0ae43988da1188a366c56795271b492b3e3898b9a9593533c6b649ed96ae34da4f1c0611ac2044c6a541fb80c207eca878d3c83f70c54188851302ee07ec0578ae9290220fc42087bd225e0d44550802d1b6107ee0fd883f2a0107ee1898311060e0c543d087bd23062a840fd49db80ba278c7db89da93cb0a3c21f85d10c8e18f24f1c06105ce0bac2698969025604b40aa81610aa210ac6368d371087040c0c587cd1085276e02e80611496363c0578ac91aa615442158513060e0c5417382e5020604344f289db13ba159c399849b094e278c4f680d50652226c40c88831597489c2214ac99aa60c1c18a810d020627824fbc2e905d60f6493f405d93ee37bc02e854708563edc2218deb107e1e843de9183154235e46d58abf82aa25a24fbcabf1a8a27dc3da8dea957f2b2421489f7284237aa52dc4d9239127de2af805c92df2d1c1b48b3080bb0c4418383cd00b91bbe34286ee80bb376c4fb8d7900ba0b9c172814712de2afc5278a4114b60d941b4855b0aae28bc5328df929ba37aa55fc9f700ba0b9c55f85570aa237ac6f784cd2392055a564d3771bbd2afe17382e514a20d7452249f79bb60c4418383cd00ba0b9c17289f71bd6155c5288a4506ba296a4fbc05d06220c1c1e68ddb05d20c5417382e505d627dc51f8a51149e231460c81870046277400e8035021927de02e8311060e0f346ed814312de05541a68daa92df0b9c17289f713ea0d744fc496989a65582282d36f0a190176183831505ca376c282855b0aae15446fc8deb1bde2b2c0c2817f030e01741ae836306be25a405a810d1536021455b4969899a0b944b7842112d237cc37f8ac92c0632024b7cd792ca600ca02ecddb05ce0b9402e8b83157e2c849158307062a02b4086405d86ea00cc18382e9062a0b9c17586ff12de2b3c086805d00aa0072565c5050aae37ac2a88def099a156c6fc8ddb06220c1c1e682e705ca45cc63089631596107c37f850d193a30641bf916718192b2e1738307062a45b46a2810d02062b2a8b9c5050aa237bc2ab8deb0ab637e46ed9173006613341888307079a0b9c17282eb083e1bfc2868c7906da300c042946902ad45ce28285571bd6156c6fc8ddb06220c1c1e682e705ca0d9c1b2836900661bfc4c08b47181a30648b3c08522cd45b66f98969a6ee57b46ef45059bb60c4418383cd05ce0b94282896918e2325c4bb836706ca2cfc8b68c1e92d30b9c172917318ca25a41b98371166e45b4609517385ca0d741b0835f180e2c9c4ab916d810a09e48b3d5a9016914166ed8311060e0f34337866305ce0b948b38df9078231c464b897706ce0d941b48b3f183e335404287070a0a17cc6bc84f9083a109c8b8516785ce0b948b68c71192e0d9c1b28369167e307c8b38cd4a2db0b9c172916d18ca0dcc1ba8371166e32d48b38c12a2db0b941ae836306c20d7c6038b27191a459e04286ff02bd434612792c0a17f107c98187010c1542be9748eac9b3f010421c9597041e08546cf44ef829613ba855c0030099367e9ac8d9ea0fb0abc84d4e53831637360b08dc995d20af484d4d5d8aae350e2a88f389a7f56f42864d398ae616b2623c6990ced31166d68061188e43542bf9351104a208c413854321ee1e749ab80cd02860dfcab64c2188fa34ea415d0eb257d1b0e0b0835d0311089e11391f70b22076228fc24925091326209850e85e70d3426392b12ac9065e20e87012609044e0cb811327be54cc17944c38b0a536a179c0611a8634fc28f93e083330f2c3bd41978d8602bc443842121d2044c03093df032e576c767419788621ffa089d07d1842044c83e8103188a394c7e24113a0fa308408186c3015e0334210907d1aba130c135809502aa3114081802d028637346e48f531bb202ec1a6882b0f5a1ef43bf80d701b22dfc089819703320bcc1778461099234e2610c06118423a32261d07d0d86130c7e4507d8d8602bc03090e9110e10846ae8ec720c2) (ReplayFast.packedGroup 6 0x332727d3fd23724f1a724d0351c5239247f34e2d8f8238b2724c0cd24a63c6c4438fb105ea432481b88211082227c716d4a3203538a675780cd052e42cc105901b006633e413d90fd1e3643a46f3cde71f61389621493229c4309b43064e178c7244ec8d74bf5878a2fd2707c3c51c31381680d8cf91bf709ec87e4df98c5a0ec43954df5801600440374df3802600340374def9a6237bc699c73d1a6537be39a8cdc9a671d0c6994deb875e54da6efc73719a5374639a873b19a90a0e141807e9b8f4ab41f146318c6207cc69c4dbd815a52326ddc6ff245d36e62a484bd1cb536c624384b29b5f1ef45504dab82be4fca6d4c4d907b24f22452d53d0c1100feb09817114b600fcaef80a8891b158426692970e3e11ec452848c9b4b05c42a04da189aa135c20d843b0e3e1914a21860d0c721bec9ca4b03960602145144d9b806a550a1c2c34d29d6202c1c24c0183de15d42d74b318ed644da1bbcc0106ee2cc4590835f16452cc61b88365166103b607580ed01493656ab98a849b1f174c2bc4d8981e2046c94c4d81a4c64a926bec0a7075e02926bcc021265201c26b6c41f0dfe510a6b0c43b1ef9356e22b80f30191355e01193da9a97091493447e98f8a1fa48cd4d45808210e41fc482f994a08a44174d418b3256d2633c313060e08945dd4c198876484a5ddc2e905ca008c13681d497370ba417583d929912e262e8841f27c92e0e10f806a959301840194abf84063502024c0030091299613d90de810342d414091e7054500960128297010200ca131c5c704c528de3d091de93db10fc4f69092942716bc32149eda3d602a243fc45d27fd144698c807b025a14420d2c11f02b50206012887f01020a5c0d2826f06220c1c1e689ed004a21fc1de8081052e06941888307079a02d453285fd14c127b601283bd05ce0b94ad4894f12c60da44c085fd12f921fe0408025052e069413789ed1afa21fc50987c11bf5284e01089f690ff284c43f8dfa942702046be89ed0f8121fe0408d7d13da00946a4807b0f4220fc14b80b506260104a0d87b52a023814704841f01950696040887f1afa009404089ed10fe0a5c1888307079a0c4c50980b51a9228bc03d83c50f42069441f889f1bf6506c3228a36942727b403d87a1107e1e9c3ed8a1313ee227c6fd4a13804a00849668dc290ff009404089ed052e0c4418383cd05ce0b941de8c01181a28bc49c887f02be08f4269841f0a06140404e809f02e2307c5fc841d0ab6154414085ef0ba217ac9dc49ed810200944edc245048635f204cc5572842119420094048103009414b80810132276a4f1c4292841276e00f830705ce0b9401a80ad232a104446288c323c248dc463835d006643a46e14099810204dc00f8025052e0c4418382e705ca00d40569195118a230c1e688c706ba1b046fd408181020c1c1898025052e2b2410e809913c6276c6e182010482284a4f1c23f004a2b24040809913b6370c100958493b700941de80251592020404c829706220c1c1e68313043a0b9c5278a19069a08046d48abf1bfa374204cc29706220c1c1e68313043a19cc33182e51a82352412a83bd145e276c5328a5d0c061652040c025052e0c4418382e70102020c042809913c634f41e68b831a91278e0128ac9052e0204042808301322e2411f8307062608741888201079a27b46d783bd13c527b60128ac9052e0204042808301322e24100823f060e0c4c10e831105d20bac1e68b9b025e23ec4f6801c97370b9c172834d13c62bcc1b98bba97130a5c188830705ce36a41e68b831b85026617382eb0246558404c8417232902060128ac905d20bac0408b89003a01045cd8c191b8e013c0124c19959200945cd820104820ba41758b89003a01041838313004a0a5c564821d07fe2e9a5c4c3070626009414b8ac9043a2e245cdc1c71a812e265c482410486370a5c4c91d04020a5c1888307079a370c555c3bd127102060128ac901022aac14b8d4104820c4418382e705ca0f346008d4895570094564829706220c1c17382e5155608041e68dc304863002555c02515920c54183810d06260a5c10e8aab0f6a040c6e88a97157e04bc6d44aab85ca040c5538aab00a606b493c4b83877a37c2564cac904da009456dc29700652b3e1de88fe9593008c1748025052e0c4c18382e5044a07524ebc10313ad013e105804e94cb0b9c1728a539482293c1b48a6493db01040278dfa93c70b9c1728ba521ea021450c49db943206ac52049d586ea0d8c633423d85ce0bac11e422d84ce01720fdc195036504de00f89f682230434259405d842e3622012c11103f601740308025026e42cc6ab8d3724a6278c6ad413785ce0bac6c08e2525ae3884266946913b500964ea806107b20ba41758041003a009411681371b1e1ed469b413780c20f6417482eb008200740129253026e09a4aff92d71aa5275603083d905d20bac020801d004a08b403083d905d20bac020801d004a10e418a8307021a19cc33189d5026e31149298d371b42040c240855f0b1a4e4c1fd857f0c4e2b6a09bc061062a0c1c08682e71b36356c0a095ff0206554c0ab8e0f026e36e2116cd571b2a08b4aff82691c9d276e030925313b613344f1932d1b6204c403c914f0f42117441f8449083e151c2ad85070dfe38c24f1c06113c6352cabc84291ace)))) (q (q (ReplayFast.packedGroup 6 0x461c75985cb1f6609ac04a800f1fee42bc9c281589fef10e475985cb0d9a39e49268a7b09c53f9e7f388211082171c0668ff71d1209348734ff79f6202bc443842127623ab27f3c0af21923a244438421258a3ab27d9c0cd0f7220747d992a51d113ece057888708423ab42ab93b29f6310b42148eb3295a3aa27d4c6ff0a153df63f887f30faa44bc8e14f739ed63e841058e8e9ed7080c1038e9e99ab1ef485d95f890370d3475581951036500a646cc8d06ba335278ec6710cd6137a2f2c5c7032a17948d6823a8aef006c0cf86710cd615dcaa54d2781d614c40bb4beda1e20b6a5f5cd2717d616d45f64d278b7616e4693421d862e0c2410e485f8fd2217a753c6f90bd61c0481f4e57815a1e12704c6e916a521a6979883e8437086c3cf477f8b960bca06ec4d924bd036605d813901b1001e72b8ea71c12402408188690842400401980dd1ed604bc05d851b201e13342af843d1c323c4c7fb802d22de514c3ca857b000e1eb43bf8fa92072064c136802324393c4e1ec9311090210742ea93ce9d6310f49064e579c1240244348421003e386472a80ad1f52024c71ec2f1047e45e2708c33703861fea706cac528c138267048fb7201d38264348e09258a208c86590010aae13a49c58f6a9c1337f47534deb96fe501c274486990d2402496b8f1290d33c4c0a08deb1d4e4cb47fb914f08ba38248078869083e00ca6f5cf131bd6403c0a08e0980f21e8441f9501200137ae789814126ee3fdc3e5900098df11ac8154c698526424a277d26b103608d206ec0dd18de3ea41038c6881bb13bc809842321d203741038fa889df43546348823040e432c7d48023251e402470c8fb708ca403c277843d09b205c452d8547211931be6379313152131be0aa8dfd201131a663480dd152231bc41388210f3a210485b8ff707b240049f09501202a4c7c8074c6fa54a0f7c7d4931302aa11948044c69884600ca06ec0dd1f5243a4011901301264a3c70c90d50afe08fc80488250dd248e206ec0dd012a08fc70c82f11cad037609681552012386423282f102060372379c69708da19c487746f183d237aa32bc6f10cae1bca1c1c2e5066e0c8a1bec74d22690dae1b5836506fe0df459c436b86d62c841c18c6886d70db41b58b2e970b31ec6378525170931861bf836d18c134ce1af837906e231a2698cdef1a6234cc66f451b82ce146a6f7c70f1bdd374639e8dd08ddf0da4377478597364dfa0b4c1690f0922d65cd88b49b1f16246c74b3186822cc269dc4cf1a75308626d8c209c030024ae84d61804a38f253dc4351c0121a6020917c8c4310cc310462f828652aa200c00b26c5030606080cc822f081cac241078da61072082c4d902e23582060cac91d62041478e80c1265a4072060cac91d6200cc0828f1d1c22383453d903b051e426c0b0862f080210ac27181711ee658fc98c8079229e46d43cf87a30d0e42948978117022a000405f80c1020e0132317c033020a3c7453d903b051e01049e1902f10d201e43d0883f088654042ad84e31c3218bc6f34a7b820a3c749f0883f0f4201e4434c10502823c72082cac91d6200cc7048a9110d240ec147918719f2009c80e8429020a110a434ca7b10d23dcc704842d0b96110c41f883d10024d2c26084e30abe40ba53dce0915923ac401987b5205e108454888871f660f5c2c28a7a9c1321a47b980330a8e15442ad8557205e10847048fb31c1702bc44348699c1600cc05788689c1704b40aa8099205d21a6705950110d2138a705cac91d6200cc420912f06a2382c016901c9e374ddc2714e0b9c161ed4817843915221b32704c4e31c1240742409533275138267048e0b80c23ac2704c0bb005a0d4490187948a372a842a8812f0206146a6f3c43b234d138e0668de71e363df481b84e31c163824030843f15923f9c2e893071f62091497187c121a61e8480d857b107e363c8c08449205a556c32292de9efb138c7be80611fcd405eaf388449efb379c78d80cd1d5f10b4a444de79bce138c72acac91c9302b48744de79f62379c56484e281ff03fc2224e058b0a553a6f3c4e327123f9c30ec423003e02b4049823f202d138e2718e051e3602bc7f3861d206a3abc0668e49205a379c0819221225e21049f08449206e35b4aad4de79c0a3c6c2718eaf015e3f9c105861d206a09b46f34e499d5e1ed40664e2d87c2216c2754e05a306138c03b8e050169363e0ce85a31b1d381606687a310420f842bd8e051f621e8441f861d206a38a4816841f25663df2714c7a1282d38163d1912f1d5e081ca5b8eae8c3b138c2ee861d1e362a4605780328c3b170406644e39d5e138c30e90371522107c211902d1e3638a47f38e05009e0332714c0cd27fa01049dd901a952340d430e9037019a00cc9fe80412bda406a30eca910c3a3c6a548c421205a576c066461d819a18742e090348c3b0334216841f084640b49e18f1a89c73abc7148fe71c9238b4acf80cd047e395478d8e091cb640dc21693e127be54342e5883f108a20f480d87b90f42207c4428cf9087212ec03c83df04f60a2c143841d025a138c22e861d1a7240b42db85b52a764f5c51283451521396e9fe8041250138b67148e5b1e363f9c066807b0f4220fc7168f7da7c240da716ce2d0199396e7148fe71c9239564438fb10fc600248c390372a66) (q (ReplayFast.packedGroup 6 0x37d42ed84a9092e226450684e31156026487390728363430c1d290b7151e06c4204840d2325222e1b69436836342dc7ae8eb129f206c4a9082fd1e0a0f4c34786992976222c3b8825b02be542c9fd864e81331ba404c906691572a3454985bb1605222e75881b11e0a52ec17e869900421a3c1e9876f095215940af942504eb070ca3a809284b7134c28341b19d6206c45a082750672430c1d291190d321a3c0478f5d04b622aca3a8b551116147457248ab93fe27bc28e8a0884b709d454790c3074a048c19c91190d321a3ca5d800b22624fcc0478eb109c6096c501439991560e62501ce071695096e19c81c3012e1844112825b00c627ca13aca8f21860e94093833922321a6432f94bb2262023c75882750c22070c1e9810d285a01941fe85b314062802445cb5d16b216ec57c4275951e430c1d283391d62043419c91190d32048c005806500d2024413a901c836342dc54790c3074a049c209812300220ce488c86990d1e197c8988f5d1d6218fc1e987710952124c445408fa1860e9485b8f5d1d622a3c19c812d011e0f4c3b7876d0362048c093911909260044209841b0cbe1a64254863f11170fdc2d984c9911633da0d8c08f1d620f4c3b3876f025a42dc7ae94f9067234a426481b10832103c5088097001200348464a11942252ea0d8c33929f23ac47ae90b7011e0f4c3b7876709922ffc74c9381205a15940d8502d8846182274cc0330846183a5ffceb114f317740194a1186724e04758808f07a61dbc3b681c309525092264c12d2266402c264863f14224b249c0841f0c1d132620484c8942309d45088a7904a204cc74c8bff028e3b8274cc1471ddd29e60cb824717fe3dd40988f1e94233a6406041b18362052c06041b1818204cc7c7408fa1860e9485b8f5d151e0ce488c868f29760434010866129f2023c0328055095e06c484d88a2836304b40d894bb27e6283c6949133012e06f400e8411082e1502047d4bb06720434010812d0362023c9f98a0f012244ca047d4bb06720434010812d22321a3c33094f914220244047840b081a06f40938d29211a016c01d9260942304b48168123024e004420980a6941f10242068540941b283c53c8a110a2e283253cc5190a3a29e2861c3391d620f3285bceb106720e8c1e650afa6660a52846c339003a52ec010810ca07f093c8dd48b7874a05da0f8c3a303e222da694c3391a5140ee1b68b0ca06f1cec5ba5035808a10dc9e64b6f8e822dba816c12d036244ca80ec12325ce52ea807c19b03b13a66b1f8e98a017103cb144b298c4a033253bc5251651283e5428a770a4a283a804c6a70d521dc27f5c68f22313f965a98b3306da2c2a5b4cb6d16d22bfa5a6caf70b722d327f0c45b0dba19da7cdc5f50b193d7635483a7116d0fce1f991110b613c6e2fb84249e2710dc31f841b25d647fa445c88b19fd3c1619c810c97df2fbc4e34eb1867201840864e9982663bb2712d2530181381e57b85bb16a134a688c866101912dae0988f4e96032dac2db8b0097df16ec4964beb97d62fbc6944ddd8ac61dc26bfcddd1b26052c6bf4ddd8292051c7034ddb87420d5a547c3390742446432e835684b7096c12c82652015096e786825b1e8122d69a3953e8b430d0ca3a80632981065e78981971fc2402478d8fe5116a3c14a468f5d003e033421485a11bba376ca0a806d087a3faca1884e2916b03342d08f1b1fca3c4c464900e8b43065c7f08f1b1fca03342d0841f2bda03022d0c0cd032e3f8480485a11e0a3c4c00f8093047e3c6c7f2948d1eba37746ed80331caa00d47cd92a50b0a065440e939f214a07e4550806b09c6128c54745a1832e3f842148f1b1fca3c4c6ee8ddb00ee1ffc06085a1006a138c758961302ad065e0cb8e9907fa22d20cbcf1b1fca03347128f05032e00ca45acf13203a3c1400f88b4a03b3c6c7f280cd26ee138c2a8902d299d3c6e78d80cca03718b414a50138bb2107278dc7b51d323c6c80d8f049e371ed474c80331e2643a47cd92a51042210478d4f13a03a404c0668f131fca406c80e4f1b9e364ec2817c6292135407674c8f131bfa3f92809c0ad1e093c4e8098f05015a40247f080cd20263c14548819788720f642108ddd1bb63c4c2719501107e207c1ef845d2a1e3d7426981551842065c2875013819a404c80e8fe0a05b10b4214842b1fd63f8427183d9171200ca80ec42900ee02d48168141203a31b2816c0770066107c05a84e30b43540441f87a10f7a16848c18f048b43007c0568dbd01223d7409685a0a03b151c80d8fe50ab638642828032a037155c0a78c6d1e3710a42158f1b1fc1404e80980cc9c4b03347128fe5202b38a49e04e25819a38947f0901387b2403e8c187a30f42208441f90d52a024f8406084e317123faa804ce251d314006abf95009c4b0334214802d2842040c7f28e25200215442715001819a00b480083df08ba040c712855b0066331470c5001805a312a7fbc01f015a024a036c43f006a46e4036806f1afa03b4a684fe78da61ca2282c41f099a1bfc2828cc49e27108c21a83d90abe1334789841d1972174c234846b25ed3ece21f90c29f6302bc7f380c108461f8c004800f230e3acc2e580cd1f623ecc25d8ff702263aa421c8cf91a8a10741438d389fef02bc7f380c108460ffc67c8287087203347d887e30012) (ReplayFast.packedGroup 6 0x5da022c0450b520fe257dc43d28292afe2bd92c8956b15cc2d74ab38976564a557c555089113f621d864524250b5e053803d05ae569cb1c44f389fa13ca556c3b10d964f9c87f870717121c1253bc3330cf653a2424c67d14ee21243584aa9868244da545c3a7235d015602a80b4950f0ebc9464a578d0a0dd417b44fb89f6159a459c525073e29dca77884f116528d634794e0944f04741aa40f981f25102510c2bf07a521367f391350c1d20be30a87330e2644d4684466f8dbe409a2f4c57b07c5163e2e584311075091e2c78d61004a17a46c38afb04d6108c123805d0ce6198c1898307015e43a472d8593044639643348beb05ba1d8489b45e98b1e009457d8d610bd242846e582692bfd17a61238af88b1f009406680250bba163c2f4855d1b9517a657d86730cc6008c133858d2b491576128855c8b1f0094580455d832a161c2e390c92972430441283692a21091e0308afa843f158c8d2405f8942126c3bd405d80be087c122805d15f5087e10f8d6100ba017c1238afa843f087c012805d1b0e372c174d0e9015a319a10fc05d00be00941208de480bb017c337866306260c44183831500ba087c323864b004a19a4721872b226e391c6e5824b1b0e4e246a78223021a081c0818aaf156a2acc30c873d15520aec556421f80ba017c6b08025049a372a02ec21f0c8e19a402e421f804a017c11f8d610ce6198c17482e524a616346c3802303b9017602f823f00ba0b9c32380251a9e390c10f8e1d07b2017c11f80250c8e390c2e5867306260b9402084390aba55c471b857b0bd217dc21983e12412107210fc5cb07ca16741ff882e80bf0094066884d00be163c10f866f0cc60b9c17282c905a20ddc6068d61022617ac2fd864b16061c1c1ec8439242121364268b03043e044c2c7484d80be087c337866305ce0b941ec843919f20aec1588c0d06ee358432585eb0bf64844383405f8bba017c326858f043e192c9a88d608b1f017c161c0251c8508b65e9884d0e721d0c3a28d22843f017c012821f03f20c4c18382251bca390c1898311006a0a0415187f10f42463c6c3801f015a0a544609194843f2bec10f805f004a082c6a78a270c9d087e57d802500be193c02f8e4300be19a4189831105ca0a0414a8baf173e2edc2fc8bb50b6a2ec45dc84ad09422aa40698bb280bf017c10f822d0c8e19140128af918ce37947238abf1b960b0c70e931b0f36462cad842c3845a017c10f8647060e0c4c1128a57086e08b4012805f043e191c6338de5157e191472383070cc644dc189822500820b0c053862914410b0e18883071736020c1ea83c5174908b69d18d60843f009410f8afd1ac219cc189805f026e16bc33183071bca02cc324822d226e163c6e58581150e28d454582c30b722882581c0251c39087e02f8297003e0c4c1838035015a2b248ca90e9144e087c45f405f804a017c57e8d611603494c6c34afd8c8e2bee0128de480bf2b6c32280251c8e361c02f8af9004a2fd46c3405f944e0f1402f4a27804a0ba417281f90406372c010912703a9288e2da88d69443289c51185b514412be60128d4e957f082c55f4a578ce6198c5dd8592949b29341ae8a5695cb14e41d980f70e5a19b42434a938736037c3c745338a6646ba542ca8115061cd454243e3a2b20f8a547c3db081614342364a1196b62dbc5b64a098dba2b0a4ffc2d107a927f61d182b907a927be1d182bb07a9026604c824504963e82480c6d521790fce01083f2916b2b2405a40a3874a0e8c051488b886a0ffa33cc4170039176e26984cf01910fce108900e80ab0154055438d863e566a13ac42b01fd06c673182071de5026678582411df5023e229846c80bf4b8c1228bf280b30ce47588059062e0f3202dc51d073e53ba02cc3391fd602640d881571a52023c758833900b20e34205805b116a0fca02dd0c3011e026469481b102ae3ac402c83a5216e017c1f7805b1405017e19c94f9151e430c18d808f013234a40d8815722623ac402c838d216e1a64a9f938100be12a42858f1b04e9017e57b8fe516362c2c14c819680b30ce410f90ed00be016403481b908e3240400e438d813206c40ab808f1d620e341f9ca03210a27f202dc05b016a0fca1f7c3ef16022d9a1f7c3ef15f616d457e43ef8b7216ec5b1438d813206c48988eb11a52430c1d2831b216e3d74547838d0bb6016c23883ef07fd176e19c86992a7e074ca7c82e5116a13fc20b8419092e3f82238c0b501510e3619c869927023ac489880990362055c04785db223e4aeca2183d284eb3d7417281cb16d2443c2b789ee814700d405141b1813234a486183a5071a3d747588a8f29f206c427084212a420bf478283d30cc219e4347869929760084399856520564cec13a8771082e106ca858471211a06f404980651116138c4ff8a090b762f845e3836d174d28266548d0b06da30ca4ffccfb19460db4616488b8c9e18544458a090a3a33f44ff8a0d8b762f8a504cb9113fe16ec5bb49ff97261474686488b99e63284678888b185511c601d805b08e127be78985ac91571d0439b8b7291332cdc81d8b5e8bb72d345a841b1867202640ac90b724ee043204cc08f21860e947ae8eb1151e53e40d885c3081e106c093812b2a420bf4782800b07a6197432f868f0d3252ec99d815f04ea4b9c11f908b04da))) (q (ReplayFast.packedGroup 6 0x4104217932687ef17bc30083f7167a1b3ca4346418c6a0444010800f001217bc300857b0c8221bc831905f07c210cc41085cb100610e49a946418af63b0c83190411a6a0f8231ac1110042008c00785ef0c021a4431a846d08a2113c20e86410af61fe421d868e8ff315ec925881d10522f0421e8ec520d23764821468fa4863cc2320c6350af612f422e86df019a0544a05924a8c6b17d42328ce689ef1aac00785890bde1804320841d27e20fb626a9486839b44fc90b41118222008c00785ef0c0215ec0e6841d09e6283427b85890d221e3492386a7095d07362fa81110df2073401185890af610fc21c91f7141a0fb489f86a71a090fb621f843923ee17d4088843d08261be437f81cd0046002c3008d050d4e521c22d84910a1233b409694e507da3cb4af58f4a87db0fb479395eb1e850fb6417854f1e6908f670c8259000d04460108023001e002c2c485ef0c02180c34885f5047a0fb429b841d09e61e3492384f706420c3c088453788720ffa1f6c6f90b121a4435384a1290e491c24a845a847b1bfc17383070622442c11e8247052e1fe44ed83cf1a92359c69e83bf27a908f61838675062a08f42698969083a140c280810d096614dc1f684868277180c2fa857b027618d437f837c8c6b0c44365800f0e5a43fc5c4837d8042008c12387f91a6e18d46a9413b86fa1b2c35481d300420734011800f001216242f786010c061a442fa857b290e212c347888b09761e3426d8451027646bc1d98c688a331194980413b8dbe1bfc3a9815d212a0ddc271913326323c6477191cf169a04ec941929d08ca08bc28c8c3691172cf41ff468f8d961aa4011800b0cd244d49ec8731257a1bfc8f1868f02ba44cc5b4484b8d522404445841c8c6b0914987437d804615ec50686010c6a1b2c35481cd0b1217bc34885f506fa521a31ac6cb004616242f786010d2215ec31a87270e3e212c506c0251b0e452c12346358bde18040e685890d2217d431a8d050cd31d34885830921fd18d6354800f0cd21904480841c86fb1b2c31a837d226a1cc43478d048c6b008c00783f7141a1bfc3a68d050c6a107426d815d22662d3a506c6cb10960c5c18485af221634124a5d1af11530c5c2d7913a87ef002421b83f708aa4c42425d3e7001e1aa4395890127c51fe60238297060e0c4c63382250416276c5d6478d8d5a1b3c58045738b5e16c42b98727087618fa347c3170e4216b2340c5fd0eba1c22181c517115a4404a778303286919fe19e82cd22c5185e345858c8673252c3a1894880e7086401080731be60ce40ea453f8282051478c439b806e185a1c9c4d9087a369206fc0df07261e3a1c8c67b0e821ac2182c761155103960728b311a110bde08e87f681cb1a3c64180e515ae1a340698ce881cb12ac67982f7172a03940bf8cc281cb1a34674868f19060bdc5ca86891a1e1acc2558cf3093233ac07294fb10961fe442785190a7e1a9416f868b19fa0e4462e839b0cfe1a041828c3503c228845f1467f85de138a17bc6b30d6a0bdca718cc285ef1a3467482f701d61a24687868f19061a2c67e832714ae06ac5f1947514e90bde3448d0f095633cc272878d11521acc3458cfd0d1e320c3448d0f1cba330c1ba82f70afe195a072c0df01ca2b5c24c8cea87230e8c1a08aa90cbe1a2c1c88be305660f521c8ccfd0b6e34249fb8d0285ef0d1c255910b19e61d1468742739a1a09cc64182f706720e4461a938119fa5804506439185ee34341398c83198633cc3a383912a421dd470c439186f2548468742f799e6330c0c38ad684e734346798cc30e8e0ca46618cf304e606145aa4273913620646868c4f0e8e0cbc139839102fe31746288b9484e73434197867f189e22543fc82f70342061c56b829714ea51e45f18bff034e342467e8c350bf202141394c51813a29d2627c37306ea0d745aa8d0f195a0d640bf8b948b2f140c2cb42bf867a0afc1e6439187220f1a5ffc5bb1a192fd619a83cc97e7511c03e44798d4a0c14427847897b7041c5ed4bd3a66202aa470c0d501a22382549c6a303ce2a4a0f9c63903e618fa5ddccbf1a0e0d8c6534bb9980216bc1ee801c976f1564b134bb58dfe107c32582691f26183cace858b260a11a465c4bb3877a051ca6a4bb18b2655025b3c36916092d8e5b38b62975f12c48b284b681c31ab40704b9f8ba2107c21f94271586491c7d94b9b9a3634743a18cd097270ff42d194989723189c3ba45e988ba17a2102c20304090fd635686ab07e92dde41f823f25212dce6918d250e86335a5b7c64727d11bbe3a084e50ddd2d9e5b38c270e6a30925b3c73d0e72313a5b1cc5318521d0c6284b6189b6521a5afc335067a076a5aec6f50df62b0a5acc5bb12fd13b641190cb104a150c0a886e909da10142ef4b51843a488a06dc0bb09821194962881d1046429487b90cb01b52d36307860d0dbe15ec71648678b0a4eaa273c8231042432c420886709cd2d2e06680611d122d2c3da8fae969703340308fb1015e2d2c7a78e010d9a461c21c8fb502263eaa5a5c0af0a36138c2108b4b01261f8c11f93a301812d2e05784211b8a370c004800f230e40847da830b022629ec7d54b4189b2049259bc43f23fe495258dd63905b504ee943813a96031154a434afd95fa2dcc39f8b5c95fb1cf43a38b608a0b158428243f99afa) (q (ReplayFast.packedGroup 6 0x34654791130ff21d0c1da8d031be637d44d080d119fe12a459c4df587b61a6c2364df3825a1fe468184170816143c24f818111e52a3e09687f90e8a37cc54788e10956255c06a89989be71d0c1da8d0312ba033c06a8cff093e2682470c8e112a6033c4744a8f893a2a3a6f2cd0f1306260439b89769acf359c4be4c37986e33a26ecc9c90e8a26ba4e7c9cf23a5342e68587430e7a27426e2c6a90d9601745614dc387ba513a30bc3dd0c2d36964d78747138d35a62dd8928939f273c4da873d1361273e3a3873f139d359e4e5873f135d165634c85949ac3005420880a5014e18b4a2c4d5387ba16326a4c9c713961cd44e44d3d8e76271a547c4170d1a2a3a4edc01b001e1a444ed4d378832104469ac3a32c353496205800f01220b1404b42c7858e0f4a691c5310ff933ee1ee83d919f5347648888d297df2fbc4dc495992b234744da87351365347639d874113a125664e689cf0e6e26c249ec3dd07b218a469641a9927a069c0d489589a1f343c4e8873f1365343e3a287391369340e68189cd0e8e26ca686c49b133d342e4e787391399341e3fc8d030e861ce4a2c89ce9a071d0c3a289b099ff23cc3a188e499fb26348a3892299f7189c2d54ceb8616438a506c3dd07b228344bd492d8b6e24b2674c6a90d962b0a673c97f0b6a25e252bc32714ad27be20c84110c8719fc19e89ef0c85314e629898a995b16e44c84ca987b2019c1ff49459322264c39a899486730ce44a24ca7994e25025ffcbff1261329e4e6837912fd244648888be99470f7400d800f0c263286345859299070ffc62ec4ad00d5314e2da899098a308a44a44c4f938e27042dc892c986f0c1c331913697c72f8c4e24c3580c20ffa49fc941127e16e448e4bff92421d0c4974be393861d0c4bd4b95938a2d864e685b912612d669ba91e496ab26445a6c5b913192ce64b989910e86264a580c9cb138e1cf44be4aab9392271c3a1897c92df26bc4e48741138d1fe655587f9160239cc4b790b31e6d2c065808b39169a263a59ccb4d07b22aac59c896f07ba2d5432385ab131a167483890b31db92d5683790b31db52ce69298b38969b0f6455583fe967315fc1f088270f3a25bc55587f9265639ca4b7c7f907b23cb44b7925320b525be1ec87f91e5a2c041ec87f91e5a38cc718841908160f74208896f23d241449e08e29209125be1ec896f0832102c3088b6f0af64174a86904895573864030800704862aaa598c34d2c812c0611e8aab800e25bc70c83d315552b5e4f18f36957b1174a144a2188ca240a274c4e9264a05f494a49118b72235a425c84b122e061c4884a0da28e24824edc69503b525be4b789db1c3208fc0a38a0d000e0f4c1de88ff1c320ef40a3807d0f4220fc3d3918b0ff2005420883d90f825404152923120ad283611f8061144201f43d1882107c2494c5064a21802a104415882c9014d28362bd807d0f4220fc3d290cb0832102c1ec8a0d0aae4eecab192c320b528360128a21265a35a45064a2188320f7420883d91c66416c96f9050941b10641ee84111db64b7c76949db8ff225bc20c801508220f6479689db00c2044c7398f4b005a4ff416492550b324a7c81949db8ff225bc70c800707a600cc1de88c712e602d4033892107b21fe4796801b001e1b044be8f030bf2076c4bc911316b125be11f87f91e6e38640a3807f12de0f4c00383bd0f4e462c7b6823f0ff23cdc0a3807f0f4620844b78007077a0f7c22e80330f4a1f3420b840b002a104405581612b5a25f42a385fd0a0e2604272906492df1fe479b83d9209201849968eca92d341947db906a922b1a6c180482f8b6e26323fcc7f9105e001a480c24904a23f7a445c88b06be0d8c4a1488b92720db44c0486f90de24e41b2894e90df0d7c1ae8934909705f40bd8976905f102c0078015082202bc05280a70126024444382ad144e231c4628e1906c60d7446c8b7d11851fe614b83d31c320ef4463882f0ff223fa417c085048624e2401c0ad07fd1fe60a18e188f1b23a448a817b12e91c960fc80fd00d5036e09c80da8d9f1a442c645ef887a135c80941cf837a073c00e4519861a457227bc96f06ba0dd459c441389a627621fbc2eb15790df6392852085d70bac063948682770c2c88c943c822304ec010800f0bde18040888537083904462bd85f50c0617bc088813b259e0df41fb86f50042008c00780090016180420984bb0f1a0ffc1fd86ab290e13dc3fc83e1103a208c85290cb0a323ba45bf834d1e31190629f815f140913de3678b6087ef13dc08880230dbe15ec1f0882110824b3c1fb88031e623cbc25e854b0c81200e5578f390efb10acaae43f79e8a3cdc1fb8f3e89ef04ec08880210012180c2fa857b06fa13dc1ff84350ef91fe6096913309b61e2a29fc1430a7d1a3e0f9910f0c71190623292aa8c6b1194a09924a87ef119425e8549255504ee31a813b0c6a0fdc01180090af654341f08821108252049218f4310de227c79543f78c6a04440108023001217d42bd83f70c8221bcac6951a8c8315ecab491f70c821a3ca86904e8d1f33fc2ce8f3d1dfe1112320ceb92bd63b421fbc6350277009409d85890bde17d434786ab07ee16bc21f81f28c6b04ec2f785f50c8218d4347c43f0c7118d63208635022200842bd85990d5638d476184f707c2417c40e882907ee) (ReplayFast.packedGroup 6 0x69c377877519f63472377c069001e0054acf806b00de125c084810b095a12a446c81a70e662354417875b00b21c5c4ab8809082e104429d83310d62224c44a886111661bbc4aa830312c122ce4d389b5116648dc48b46ef81aa1bbc4868967074247ea486d10129f60c0c48d8971121a0474b28495780d2003c00a959f00d601bc25188ca929326ec2dc89b6925324a42db89aa924f144c28b8919124d25162898517123223322cac1d10b29202640488d69283147445e49398832003c00a841100320f640f98bb90c71202603488088b2b0f742ca493587ba0f6c1728c46925f24e41ba893491e31a9c3548772889723c4225895a9257271c4e085b5137101a603488d4923f451c31e406980d2236248ec30d28ed24661ed83d901ee121a199c3330d610cb6199832d12fd1c5e342867b12b901a646480690e2e247448c8717118e0e54464806911720394399882f0832102c3b4849b11ae232ca2d889301a622b44618cf52c02539c30a86110c9d1c5e46480e50ede1dac19e8919105e006c0078015003201a446b94d711720ccc1c88893115a016c91b88bc8c33186438b491981ca246407288db0eb22474464806987b201a248ec01b001e005400c891c80d301a41ff491d918e535c0c388b892331d6c46d405580aa03944c040d181ca03444e8482f905e235400a84112add20be41788d71013567c0078015101120be46c80e511aa1abc1ee83d90c9216ac68e480998ba01ba1c7c38f06c60f1a3f6c3dd19410b8626782e08e6f106c9e8432b874e0caa181c73706051afe12192fa8cff108ca85461780c23ec22b4c37918c1016e39b805a897f10dc5c940e981d234a224ec55f2c750c163448304808b10dc02241ed874e07b2072c6df01c90b8e21b91a8817b0b8c05e40cb819629ea20ac40d1b410b863368414858f10b45954299886612fa0f3c12f15cd06b61279512834f2364072c2e10ff203940d6896f034e0b4416341a78036079c00782e10ff203940d6896f12b219fc8b1833503aa0c2c1d3901b093a189c2b4892f128225244ae89b10532069c2ad8f9e893b1fe407281ad12b225bc17083a722c60c2c80d81e70cfe0f741ec83ad0b6612742b4c741125216e44d642c78036003c00a801911ae1d04a6b41e785c21fe407281ad058e25ba0d6c1ad0952079a24ec96d18a225020f3c1e705c2034424e83d305a2236a24ec2e103ce06b41e9867f001e00541ec82d1222d079e17080d113960e9c0f390cf12b5079e0d681e7095223c20f3c1e70359112e069899e83cf034c68641ad931e039417087f9035a19fc4a241ad81ca06b44918cfb16a906b607289450ff106a60d4892b123e06b448e40e581ca263c25684a101ca15a407281e7133d039617080d10896127407284ad094223dc06989a4893b0d048b1867f05a22324168800f002a0f64641444b85c20d0422580d122262582225c2e1074e0f42170c0550c2e0b84472844b129e25cc250849c8c2f01544bf87f90896253c3a08977167212a424d88e5093b034c4ba444ba22601543fc8aab01a2260c225869919f6339c5f1444b8d520b945618aab12fe33ec5f18ce72a7a072c2dc8bfe85c312b44b940d180aa1fe438780d11a920b8439a897f0ff21cd41e982d111ad0cae20c841706360e8450442e186560b844e280d116c10cae02a89810ff203443878d49059a0f4a170c0d100aa26043fc870f1a920f741ec85af11b20c5c18589fe850b16ec4de41e781a623c2068c0d103ce12b425088f52226268c069895e83cf264c068c7f90e6e034425684a7094223b4889899901a6255a068c7f90e6e03444c4849d130903463fc8737131212ac88988e701a6254202ac7f9076a015438787391bca079c685405581a21fe41da8b3900aa03444e687f9076a2aac4e88cfb17c616e45ff8ca911b1034602a80d11366079e253899281a301544c984ad030e23d202ac7f90e8a034402a81e7050a343c6ec8df90cba1ae430b428583ce034402a849d0d7e0a14253893d132a12446fc865d0d761b5c25586b9124626144c588e7130e25944c6832b03c61a0c07186a508960b841c78b0e8d7f12ac19c899f11e2034c2b4d11312b5079e068805503ce15a435f87ed094e26523f6c41908220f64a2c84a70fda445419c863c8fdb263c491898b0c4e20ba35fc4a7132a2a3c32e86b88ad31fe43a285690ff2376468786178c2e26ac19cc1e10671185e4948cfb0b6e26b22b4d1130d72255c3468999131212b406988ec8673534c6514285894e263a0f3c015082202aa0f0c5f90c2d037e19683dd07b2037c54981e111a6451c45f410f87ba0f6467e40558ff21d0c1da80150822242c5558d0b021e01544b686d71bf202aa02ac10f0ff20ed43a181e719fe1fe414280550ff20ed455588d7057a194a02ac3b51556104402a42859a160ed455584110c5a015619c88d700aa08a44a040558592021402a41e78ff21d0c087817b1231043e3fc8d0b1a060ed4555874307b20ecc6838d230a622b945ef86150c5a25b439689a917c6345419c8c5705c21afc1b181e7021e23cc19680e3100a08a44a0828509f62682142c7430d06112c32c80d30ad225744dd81d12a79043e3fc83b51556340c685853107662f7c5f181e71a4e03ac08783531ac22024a3a87ed17fe0a741424d278766349a547c3b32a05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1404b815902560eccac393e68d0b119404c467d8166057c48746198bfa44922cbc05b00d232a4238859501262fba2cac00f002a00641ec831300ba145e5dc8c4e88e31a243a68c36878f006c00792fc873f1a1452b942b0dd90c9e1cf8981064e253a1cfc39f12be0dc44a1439f86f224ba1cec7e701990e4603482c9059e192c17b438f86360c445ae432b86220caa17bcdc30036003c17b435f91b2272a1acc9330ef21fe2198c97911de060448341ed87ba0f6c0f6432785da0dfc49742f783aa0f5a0c2c6a9126a1b5ca9e81d1126d043e0c388f281df02140d440938d2233a202dc093131203bc4b9898f021e016c4c887470ff20c9c3a7899312e6264419787470036003c00a8019030a05fc238891307660e4444d8819071e259436b82f6864f25cc4c4805b13221d1c3fc832f0036003c00a80190eea06140bf818708e2244c473952106b2254433e8965102e220a02dc973057a016c4ca42bd80ba1d5445f8054821f024c077897313120af4034817f122603aca3a8923053a043a15ec98912e6061c473410f813a251a02dc73f0ff2006c007801500321d744c9805b06f60dd41b1847112a22594a4f88e702fa289c489405b8e7e1fe43ae899300b622bc43086bd213a26140c384a511cd016e362805b0a26145c4898919130d03be04980ef021e0af41d387532162263c02e8ce90d261a2425c42bd81de024c4c48995131e1d943fc873b060a2642087c0ef00d20ae4162894712762234114896481df264c07280ef0eb6263a077c99301ca024c0778923057a043c4c642bd857a264c0728327132a26244c3851713261af4072873313221dc4198893d0722251c449839d2bf90af64c989950d7a03943998989057a263419389910ee20cc449e8391128e224c1ce88ad0e32016c289891912250c9e3b582cc857b264c072810f995a1dac4c740ef9326265435e80e50e66024c4c481f9067a263c02e876b021e264433d82bd01de224c456861900b6251c378891281df0ca4199895111ce03bc02c42bd932203943998987057a22c444b832918a6539c4a842bd8d7a039439980690c320af44a3809d1225024e049898e857b0e7c29294ee8127165449182bd13220cc404987330ede1d8c3ac8973132626541ca867b0d62226c40c936513160f1c19340938b2a248c15e899101ca264c04985bb13150af6491806900ba0f741ed86a70ed203944c986890cee1b444b2859712e60d7c15e82c9128e08a449d435f81ca264c353805d07ba0f6c34486770da2259432a85fd12760a7c1af81968b2f41fc03445958b2a26443b4926701ca264a2cac1f9021e1abc2ca80e51326024c629459583f2043c03487330ede1d8c3ac897313262654197867b0d7a1ac444988ad0d8a18644a3809d122614944c3849302f6239a1e3c093132603943b78973053a251c49e8b4c864f0f1c1bc8375127625442fc8594812701a402e87630d221fe467489950e7a41fc4b940699192024c25384a900d22024193869111a10c9e49388d5064e1fe403483dd0b2e1cf47cd89ba8b2f235402e806919d2165c4df480987ba003c00a83d907fe01ac8a38a2311a51a7e4bf8ce712f216ec506459791aa01a4284c3dd1f350c9e04980690ec623520f6c2e50d2a19da049c1ed118e006c00780150032535c0498069122e1d1c4174093812601a4284850311960f741ed87f90dfa1bdc2cb88c3064e1a7c1ae88c505ce0d648838677117a236c35686a7119a212446b469f80d2024c37b86fd0d3d14260498069082e102c45d85090d26233c3fc86f70b2e230c1b9869f9222017446a468186e224da2cbc06901261bdc37e83dd07b60b9433b830f2a910ade35382b687331b2c34492b881bf26844ce85b51335024e034800f0816246c049809103da105c00d83db002a104400c83d9118e535c46a85fd0d0244b446b87330e9e1a7c40488c307320b7c19486d106b24b744498597117a15044609101119653ec06f88cd1172125c451480992362354034840b001e0244049912d0e9e236c0f688c70d02235c39985fd0036006400a94d70d2a5484404870b1172232c35d893928b51bbe1a68f608cfb22cc19486b10cfa254a1ccc01b001e005400c94d711ae236c46286ef11860e641944939872a224c45686ef0e3124ce6d2897c919f245c467491b82be246a493c1ed118d247e35386a9139d246e0f6801b001e005400c88c711760614a6b491783da231c034873f11aa371446d491180360064007801529ae01a420b83dd07b61044674867711b646f437784e2921f14fc1f741a7834e24ca486c30f06360f3246ccd3d135d22fe3448ce891671a4c40448958d2633a2404c3db0a0611b238bc3dd07b6313c5f786ab059a1a4488442cd87ba0f6449c85aa83db0b34034871703da202446a482f8d12235a404c0690d961aa40fc83dd07b60174313867711a61a24488471791b6235403483dd0e2e1a447cd47178e2e2024467882f11ae0b342dd88d0905f129c46448098ff201a439d830511ad1c5e034876511a91bbe4a28940859b22fc37788d500d20b343b286528ddf22fc03483dd07b21bbc8a3876513dd1bbe45f89391a6e1bbc19e80690ea60f52377c41907ba10441ec82cd0566247a28ec24f032d069e493851d121d01a603488bf11aa01a4acf800f002a01ac03784a9095a) (ReplayFast.packedGroup 6 0x15ec04b80ad2a9e3cba04bc57b00ee14fc98c40198126005402a841708164cec3ba80d105ca105c00c81252266025a00dc093002a006c02a86b300b6354c0348ca903c21adc1e340e3802a024c4e2837912f5006e02d84a70126005402a86b31aa6003c20b840b267610641ee83db0eee183c883826d02be006420b832c801f0f7487785dd0d2e024c00a80550e6601a400d800f07b6016c2518ca9093612843ba877b0b2a1aa467d91070bf22b0c0ea86bb08da138407180e5030a258c471896d06f229da072c093002a0154399888b0cae229c44b80e51362043c4bf40e58126005402a87330cf60ccc358832f11c9038e0498b94802b0f7400d800f002a038c02d832901ca1a5c87785930bf2446c0ea40e581c601a414280e500b60ca43ad81ed002a117420b801b001e1044245853b05ce04b488d914f03b6069c0d48f3101de3f1a0d4c1a70036038c14280e500b60ca400780152236076c22e81ed082e1d6c20883d9091614ec0d48fbd08524ffa0d4c1a7002a117414280e501c6016c03482e7025a453c88d81ed082e1d6c208848b0a760ca40d495330d4202143228f42834f038c14280e50ed6016c194875b03da069a173c28501ca038c3b5805b03da0ca43ad82e7034f069c14280e501c60f6403482d107ba16ac322803285cf0b9c1ec805b100601a219cc5bb11f50b9e0f6828501ca038c3b5875b002a016c034848b082e024c205850d082214ec19482d108ba106445a8611047e50a479c8f310aae1a12071c05b05ce038c00a81ed00b601a4049828501ca0b9c3b883a707b20ce416282bf079a0c2c8878c4e8673106420583dd0c1e43ba173c4a100290a1600a8093050a2734166c4a100b50a16049801500b60ca449882cd050a0f6c94442cd802a024c88d805b05ce0ca449883dd08d616ec4de858d0bf255142c941ed802a126c02d40d18966561c48c401581a201a40f680150eb60b3200ac0d1065607b4034801505960b1417b80e286570e9c1a0875707a1005606883a7001e005400c83d922d60f34185833d0a2d0c660f4863c85cf024c4e442cd85a219520f6c09303da01a420c840b05a20b1430741ed80b60ca4068916b012607b43ad8cfb01ca2e520f6c0d122d60e9c1ee83d9189e16bc18583cc81a3024c03480d103da1db43b7805b19520b3462741ed80b601a41ec81ed00ca0ffa0f6c3d907fe024c0f682e7066a01a4068877105a2105c1ed841107b20f3418c83a50a8236c2173c0690126105c2058507015a14fc0af86c485cb02b403441ed8126034435980930de201841a0832b0799038e1ee83d91256451c5f7409791f20d7c0be88dc81271b7c03484170816006c007841107b2016c04980e3071e025c3fc89cf1ace247c933833905ce01741ff91130c32076c0d4859715923a9c7d784e70199025e1c7809701c6024c034850906b24a2c17382e50dfe1bd45ae81ed004a033471a8597010a4b5c6c342e785ce1b44340450980b60f641ff805b01c6025c096850915911a861649082834f1a140d389490b7616dc4e14685935635a44d845098652017403484170036003c20883d90dfe2d742fe85f507fe0c3c8de81d900ca1fec15b81a908ba374c6ea8db91b9d0e3e034838f0a121d9483f438f80d20b2c19e803307a60e3c1e645098a120a5c1e9890d0d0a0e3c16f8b5c8d0b142414b83d30ec20f743678bee8a13091c28483d3121a2d74019450987b230d402d42e585ca016a1afc90511da06044bb409780b6025c172c069152201a445a80610de1025e02d840b07ba003c1ec82e500ba0ca42fe85f5012e0d7c28486ff0c8a2d742d58d7f07dd14261af82e501c6024c03487f920fe273a1afc05b05ca0ca42fe800f003617d40ec840b00ba1b7c20b84110d4e1d743408ea7060a444c3fc86d103521bb42cb84e71f5d0b96071809305ca0d7c3fc83051acd0d7e35384170dfe1d845ae82472ac200941ce8acf01990b96071809306b20d7c3fc86ff071e0b7c5ae890d1a4a35fc48442df860e091c14b83cc81c7038c02d84a705be1a541728e110ec60c040e88bee872b3cd40898f2285cb038caa487f901c6016c25382df012601a419a861916010b7e02d809301c60b9416f8019001e44c420580970d2a105c58087f922320c3c0f686d10dee0cb6094913312110b7e00786950036142416f8329995201a2172c0e306521d8c3af805b07b20ffc172805b00d2019c38b432981c61a54280806900b6024c20b801b001e10443fc85670e12129c24785452a6a2c042fa8ca905bf076418040e380b60f6407183fe83c7140484540e380b601a403386d70a0212a404984a70936123c2ca80e30ece0f4c059815e81c7038c4a7896103c62572071c2df0652224c07180d311ee23cc47281e38e7a1fe43b1871681c726944748975124a265c34286a1072a0cb407187f90f1e1d8c0f182cd13390ca619480d311ee23cc38c88e48653268434283288e331cf419446f187b20ffa376c59701991b5e02d84a909362384362c90311fa034c46e4685934a268439e89748d031a9c3448ac28cfb41846fe8ec68b2f21bc4b186811299139e23292c50aaa139a238d60f1df1037e0128dca81271aa4365805b00d2105c205800f00320f641ff8ca900ca11c42ca8ac3112a024c4ed85970e9e33ec30c893f01be2b2438090870cfa)) (q (ReplayFast.packedGroup 6 0x221422e8aa10fca3fdc193823f01ce10847da8fd9077a09fc8e047e59d123a4435f844b1d291e1e3c3840529211f7621487dd13c61fb485987ff1caa044c3f247ed8fba3954198c9e3066200ca3f4c4231c151f9676786571da11f7621487ff13c610a4a8d90b30b0a3a3c7e887d7803e02b421192188f0304e405d8195069a1e043df8b7e8f6f0ffc50d478f81fe39d23c6d18b28f50ade21d82b686630f941ff90b308523a7c75684450d820ef44228e8f23164c4c874826d025a090c13e833118363b44322907e8eeb3a7c0e38e8e8ee3135c1d3455d9d2a1574759476f9fa6157481842e5827e0b923b0c76110891db61e986eb14b11dae21e87b68ed3192484c4767876614823b2c8470fa220f47858f1904863ba4899834d2bae53ac0b081f184f627b201bc013006e07c40ea47639caa3b5a3b0d18b04f91d7613e8e788eb7103c60c475988962b223aac44b1cdd1d3e2ad85511e891bc63788f468e7f1ef485d96408e4b174496340b38166223a38ece01230d1c6689f8cb88e2f0d349544327815a0c9a382c6ff2012392a378c11300650e1614083848ddb154423a46eb8c32001c1e081968dbb108436bc4cd087a0e9a368c5d3227d1b1605182be8d63156c2a890808d571c0463746a5874e0b8498246a39eb608c47a746a18ab615447ed469f866a0bea34ccb4b032d1a5e1de94c70e4a06420d9c00503651a162bf83d707fe29aa341c28f05990f9e35186a507cd1a060898ed88b9f173c400467b80163f8a32bc42304d602bc72d464f82962eda311d24913d916362c68fd28c330ef470745ef8876509c85e83a68bc7052c2f18ae08b2f02146114595829604d473c458d84fa3eba28bc24b0f81144629785350ef1073e31f809d141d003e00781ce8737003c1cd4509801e17ba279c00f17b513be00784f281eb003c07a44e7801e2a1a07cc00f01f113960078aac8997003ca2844a3801e3eca231c00f263d112e0078b88883b003c9a34419801e56a220bc00f25ed104600791948817003c9f843eb801e4f921eec00f269d032e00780ca87b7003c85c43d9801e188a1e3c00f21210e9e007841c838b003c0e2401d801e00721d2c733077e0f4c3298bd0873f09ec81f439184860a042e58880871f09bc306435f8fae500a0fdc5c7049207ea1acc7e9107506d60fc81b486730efc60f4333a02e4f8205fc0bf08c50cc66188085169d0cbe2e582810486517c260927086530d34194432d869a06542774329817625aa193c00f291a10fc98e8035003e4b4c8dc90e9171205dc18680ed17050c0e00792d308463ecc08f888e85ef1b6c1ad42e78fca520c8d8931683f71f740fd42e58b9613041a687e90b1d0b363559338857b09240fd42b78e3e1a3a142d35917a507d681581ef95a21c120f6c267051e02bc21f82d683c3081c9d341d1877e0aa20d4d3ad2901069e33084de830b2abc1df91c481fb12e407e84b68307421c3bc418198e6323c39e8c9082f30ec431b90fe821f07ac88741078dfe107cb12823f2022144420d8abe81fb1a5c0bc407580ea0b1a077c34d1ead039600781ef03ea0072071c2cb16a1034600791af020e1cb200ac429002a227a04bd5fb1511024ea12910f1a0901a6098915e80b72e443bd4055808233e421c827b09960fea00dc20b040e3e8a00cc375073d003e034800f0032019c02d40198de2016a00ac82d07d5003e007801900b600542538bee802b024c00a8055003223c400783dd07b21dec3bb86b3003616bc2d583130e362b0a00dc9b9125a270200cc019059a005400d809701a2060c0c388fe81a3024c00a805500321da404b801b01fa0d7a04bc0930832105c00a8019057a0174353805500b60f643598ac30dba1da41ff840b0a0e006c034884b023a02b40ad401b8126005402a80190ed20af4007873300b612b424a84a111ea23b447b88ef11d623a434184e506061af4450857f0dd50066007806907b2016c19483ff00ca006c00a800f0d3e016c1948019002a024c02a877519f6003c0c389291359006602d806907b20ffc0328329001e006400dc8f311de16ec46f4019802a01a402d83d907fe024c02a8565001e1064205801b12fe00640c0890a8037003c00a869f00b60f6403483ff00ca060400a8329001e006c19c8330803701a402d83d907fe024c00a80550aca003c20c840b0033422c3088ac8801f024c00a805507ba003c3f6859300b61a5c34c80190ef612a42254019801e0f742c9869907ae15ec049801500aa0f6432285f9064e0064435951b0199006600787ed00b601a4049801500aa0f5c1ee85930d2e0f641ff80650ac60ca43ba80d10bf219148fb841708164cec1c882e5127e0264232878c801f024c00a805500d20f6c1ec800f00b6006c04b805d072200641ff856300ca0adc3ba871f0e3a521c32740978036016c049801500aa003c034877b095232a404b81d10895025e20c840b0c1e0bda00cc05b00d20f64401805b0af60064096931907b20ca4049801500aa006c007841708164cec04b86450bf247dc0718f19019a138c78f8f992901038e49f80150126329c07185b912420de4498409780d2024c00a8055072222d200cc05b07b20ffc049801500aa003c20b840b26760064172853f14410066049801500aa003c02d801b00d20f641ff80650032151c20b840b2676) (q (ReplayFast.packedGroup 6 0xfce12180cc87d33ff474e85151e110f9ea808ed4874b107c2e88d6d064b10fc70b84a2845f175489f4209998a1334355843d08d24c141d341fd85d64b9a0f8cafd167d077e12c814717e502ce1278bf2809f09644f94015a88a0052018c6f726750056af680310166077c00a81130fd240047a14015806202cc378804f0062005405983e507fe02d453786530aca29a42a890b31cd9013e02781f10852005420f8031016607f437f856527fe1174aac41fd8e9e194c37583d314c2334465f8cd900ce129c5e885bb19b507c62bd950c809f00c400a80b30852013c43f8f431ce21544788950f1dde55dc2698cb91e96194c1e28f1f07a6298465f8067074a16ec66884a719b5077eaf680b300620054012855f099a1bc421e841f0d5646f41d3930505c211a4662403183be07c403080312bda02cc2148f411cde55f4a8041f183be0184af68015016642cc3aa41df806600c600a841f004a13f4018864702d34acca1d858b0b121be45cf40318852111441e80b309fa0054225841f03be128c25d84d1099e134c3dc950f0b9a10a4222883f054e20f441483e7108221148c58015004a13f40598ee11ad635bc3e58169290e1c9477883c5045607f401841df908a462c41f87bd107a107c27080251e1a365c25184bb09a2133c26987b9290e3bac392812f0e4e2dfc117823323a905ae2e886450c7100568598014805f1c8c43b4015816600544f18e6a802b00544f1806101663c2c44f8845110a10a40738f3d005e156c79f81051dd22b240b1827b0fde3c62017c0b308520184785889f108a22140738f3d108a462c78587651e3205c41de8243005d005600a80b32bee3ce2017c1f105490056a80883d105221148c580b309fa20fc3ee84291f6e36346c88e6b00c23c2c15381df005e00541f4859b0b3e11cc018c8470fa220fc40f855107be119c0b5402f8aa200c401795510412553a0efd61f03bd0a9e26285ce841315f42c180b31b22363442387d10aa205ae230816a83bf01847858d93004a0c9410483c30f960aa41539575047e09ec77483f30c4505ae0b581de8fbb154422480b30fba1fa608986808fbb211444280b308523edc79e80e71e151f2e10483c304551c9620f86450e491f06260886c8ee3002ca3347638baa1dc2360c5d32355013e059804f1e21187e2e5861e89fb1b0405984fd0ec642cc7304763959213f405986c10ec61f2c3e08efc8f9713f405986c113c6112c77d47c18ec613f405986c113c63bec20f84a309a6543c76f40e581ca2ee23c7c0b5144908ae11582a88ec71b0427e80b308523c042ce93df27c23984422888500c256d477947279e8a112c79f469784aa06ba340c0611ce1145e2258fa089fb4cb49dd86810a2e1a5c27e46818d2e145c3e082450d011476122851c8d2f1a5c28b87272bda1d8c20f87c1047e4ad42bd952a8ec7018474947278f82502428e46a38aca3ea234bc5171d6a3ed40a387ca8d034eec7d0458d80161e2a27ec0611d1d0e3e2e8838e86631bd43b941e5899e141a0b1c5d109f902ce19881e50842163405995ed02c642cc340826b294d058e0f283310e3a058a2c6c1e502aa058a198c1e502c636f419881e502c6055401993130d2d0cc60f281631b7a07940b181550b1a0cc40f2816302aa134c2108adb04421a8c6dd86528d470f941ff81e502c605545a78bdd0406082c0a18e888b1b4c4c019433183ca058c269842109462b6a0f2c33100c20cc40f28e49006514562118ff6866357b44f181e506621fa48598ece85df1c9c31f427f897a152428a948083cb1b044f181e500c242cc74741e582c6278c2148fa1216600cc2228e8f108a02b48c583030b19059628f80c082c757b4859816302ca0184741865702263a120b2c27f02c63d9c73b8e4904fe1f740cb816308423d3471e8ff682c742cc0b2827f0d46018444f883f21761ef430b81e50226357c6b1816283cb04bc3b1919082cb29e43514163869a09442e3812f107e20f485d8cd529d608ec0b2816303ca1fac177862e8ec7058410946858bba1a1238bc64909191a8e35180610ec61a8c38b90b30d011c5e3ee8763025e1a8c85980bb0842382c8c391911d26009c0b081950e2e03023b1c6a304d64e243ee842107ca0ffc32b8e0b015e044c51890b30d7f3a5412486168d4700cc3518e490d4609fc3ee819708420c9c7fb823f09863e9c1a693e127ba172c41f800326891a8e13f86bf0fba1a8c011827f08424c4c13690b3032e0f941ff834d0ec6089c752859d2a1a32942bd918d25e11d8e22587e52c3e3a82351c27f0d461afe8598ea28d4709fc3ee8697a1663a1ca9985851d4a55dc2258ea084ff57b4027827f0d2e1a8c5648e828d471f7421490e9015a09b498984211cf21114422951b231615ec13e87e51d091a5e13f84290f1e1a5c07f8f588d2f007c01282970fba108421480ad1fee00d48128327025a1a8c34b85470aa21afc26686dd087a17542e985f3237a44fc815469788922114423918b0fa21a5a351c0ff1e9d1a5e1de86970d451afe07f8f5684ff0f9414b87dd085209fc01990e9015a0ffc13693132a1e0a5c2108445107e546c9ff90bb0af611743f286bf198a1bac1e98653197d1afe35f87628fcb174415584a28d7f1afc271427f852e00cc14b8421085211140e3883f108a4ffc3de90bb101a) (ReplayFast.packedGroup 6 0x210444b93072aee460479c489780c23e949e0889580c257d2449cfef27823c1a447c5571c0922361fe949891174dec1fd4883a9ee4a92440c2f110ef050c591486f8ab6154482b486d8dd627e2433c8671f3a090c7d54867849209040cb486190c23bdc1278faa90c3092c60a45778c8a174459e84370fd2182437a857709be115481a485b84ae4c343d387db10cd212e925885b26d11df62c295150ef9212604c8f6e806f085c010803716b11e0e3928d6d0af608fc3c14787827a1e1a20ac5d1087610541d347218ba218f42908c010e4203d484b48098072031400e47878b0a1e0a312c6070637102c89042a58c164f2c94d4169832a0d34124878101761e1a03ec2a50cae0a9418d8297048e191c03e841f02d10c6e03e831b0ab3107c40443e58aa656aa18dc015019a0c6c7738f5304be0a94312807f0f4644bc030931b1cf90c6e00a80cd0c4a0a9432383e502ae0a3c21f80610a42425406683ff069a2cca152c015054a1564989842304da008c03e94cd05d20c6c6db883a86370a942ac82e900fa008c1368d6d07a6005437585d108460faca668849019a1ab4190830f0636196c33286a91c7205dc88c87f702ce2e145bd8365170d21261528559262601f413684231077128ca1787e48ab315642e8807d083e0faa2acc559002a01f420f883b10123b9a41dc0150ab201f47988d871e120a940b38aa1025e42943e388351019205e12181d08f77021452742a580fa107c40482a4898b107c180869b0e02143a152c559002a17442628f091f3e3d8436e8327054a20ec7fd44c5883e00542e884c507d6205c7468fc71ea61eec41dcdaf0f2920be1a68221105920660998af2902f0f9400a84c50ab2205c4178201019a09540a1822107fe206457b8085174d20be20f84a309a20d6c0668e7d069a08843ee882d87fe2f1a40cc2210fba1eda40bc0151df239a4773802d0f7649943ca44c58ab20c9c00a84c485bf0c4416f480dab963cda2f4c41f0c1217a428345598ab201f440b8819002a20b420f8077006a10fc251841909a620340668b2900f21e9c3cf87a5231642943e6882f106b107c25184d10e4a19142c4858b173d20be12c882f1f1a154c090482faaca440c43c480d8ab201f420f84a309a612ec40b80150eb23e1c122880c905b005420f84a30eb212ec2698fc7265e3d4a40cd307102f005403e85d1083e0fac7fd91830f3e42945508f611013134c25146e1a2a23aaa2acc01510124cb474e44eb8ab21b84275480980fa0054404841f0946091425d84d31cfa20366df834d0199202603b80b507ca0ffc10581031436278448e94708bdf14242f744e78a963cda1bdc7d7060702b4181407d86f60054273807d265a3b0a1bdc5dd06f501f6273801500fa01847fc42a5802a4c6c74e407d802a17741bd807d00ee0696983847080fb01f42ee837b0ba20054273824525c64b643d387a31d86462c4108021006a0f840d280cd028e0ef421f807717660a942dd827b0c7e057c5a1875716d906962bd8015087e17441f29065078a56c415281f90b7609ec053863d180207640ed8b3503491db605a8a6e89cf177496b837a8853462c3e68120834b444c66d4121878a48f2055c91d227210a203ec64500fa0f941ff85dd06f601dc14b80b50ed901f640486450bba0dec00a8817101a191403b8297002a10fc01a84a32296139c11f85fd019a0f4c375814700fa1e9c8c582a5055209ec2dd80ab0242069427b8b4522262c8a273c43f0c8a0a5c2e880150c221b7c06683d30dd609642734817a60e01dc14b8fcd1f8a4f040a48559078a1e9c3d2918b0f9a06340b089ed04f60914152480d8bfe19142ee837b00ee0a5c00a80cd07a61bac12c8147244920262bd85dd22960dea401c43f0c5a167c05347fb848a2d8a3fcc62d0a6a366a3f6c06700c62eba3f4d53d0fd11fae5b1829f19c2377c671457789be15dc22c801c8fd33c7426f86610b251d463a893e68f9711cc8d74727a05a069e20581a70e0d19f632285f92c610dee1bd872700c2005433e472786f600ca381c09d01ca18f2378c8351f3d188e2288455095d173e5fa83cd0682166e0ed8c0117d5139e6138c1b145e1c0c2fd840b2242019c0eb43f3843206ec273437b8b360fcc1bd862287d30da450b437b8846128c2e8843f002a0f9406687270fd21f2c1ff822107d21bc41bd85cf113a286c8458af7073a13741ab8bc706c20d9c5e68bf5177d0dee11084230de2173c1bd860308161c1c34494248fd3108c25185d1087e43a413680ad0c1a4fa4633858b0816119c38347278846128c00a83e50c8a1c9c3e583ff07d217f41bd87dd8b9e1bc21bdc22117c2088406683d30eda422c57b837b17991bc63788e9c8f9710fc8f09025023e05623b2c01d0193116406447278c8a43a4136907f015a0ffc3758c1a8df330cc2da8c2e87d308845d385cf07d21bc60e38e8c8c4700547978465258a20748528823219643dc2748ee71f6e3cc40a280cd176e041456b45cf8416081c7cf45cd84863fe20d8c20b0361167e21f862d01a20ecc8f643ed894614241f643f387e6166e00a80610cfa018400a865709fb375c73444c5838e3be2214c38303b90fce1f9842888e70c5c887913a87e700542b583f31ff1119e21185d126261914a2186f5284e1834a4384db02b110a600a823f07d2)))) (q (q (ReplayFast.packedGroup 6 0x136400dc56707a6081c83b86eb179d003602d84230ba200342bd81a50d22006a0d2c05b008201a404c8423262210dc2e89427004a0034110857b09b24b842b7947f286644ec31e8639092e1214068849526ba0c041a487530037183c11f81e0801b006c2e8805b205a04b4211931109b202640128069001a1bec34a856707a608841038bd117ca2f0c1b99644803710dc2e8942700b6108c98884dd01320094034801b0c1a5674348912b04424b842b7913b0c7a18e41cc80bf8ea60104a3f82912866125c242832306020d2200dc05b08464c4404c802500d2174405f801b0c06003434a82211539003621b942709ba1c1c970889d0b4615e443e863d002e0034091809d0121006e02d8423262202fc11f85d1013201a481691f300363dac57f40bf810a047c574401b89b215ec00d9481107e1f5410395090349006e00d8afe8133195c02dc099017e3be403e8fb9074a104c7a98131074a107c25184bb013201a402d807d017e3ee43ee8ef91d1a3e7c2098f53236a05846fd909a80b702fc04c807d1f720e9406f805a874b026423880bf813201a403e80bf1e4601f48508eb6871f4b8498842e3945628b41ae8a2e84af0a5c123805a847b2f9c39c8be8836314fc50240bf813201a405f8e69019a058e1248116817f01a48508099017e058c6a7805a817f026403480bf09f9058e3ee885b1d3902fe034809921421a84761409980fa095c05f80991dee15642258f5116ae3ef205fc09904ae02fc0348e61071e06c4779844b1dfa10ac222951b108a15ec8c58ef50e4a205c78140bf8132095c0348163017e3a1c11e842b08963a4211ecf6f04b23a220b1c09904ae02fc01281630c8a112c171823d074a144e215854f299d0e967d1825909c50b8e03d8f6f0f4e10ac8c58fa30036138c0e88fda82c7112cacb8437083e17440b1857b07c2209c3d4807b047e183c1d285a323d1095e034825700fa0b8c733809910c23aa42ac87871cf50b8e03482e304ae02642898e6d0826543c72f45138bba1d52275c3bf0a9e471a25fc0b507f10e3e05f809885c70264034802500b6095c209844b083e128c25d82751d423a0486f827b213605848d0425784ae01f485080990ab2112c772851b1e4d095e13a90a10132009402d844b038e3c320b1c41f071d02fe012805b886e17443239427083e01044f2828f09464ff42d1909b099e105c8f492df05c61a2c30782c50aca016a04cc06902c6026473090151d1d02660b180bf1df6292c0b180bf1df601f47dd806904ae3e84a5e827b0132437212bc0bf02c63f3c03e8fbb1df60a3cabc909b1faa05c48ee8f691ea902fe0b1901500fa3bdc05f8549097a06a4779820b00d20884289825700d21e3a0d4c4370c8e0a3c84d852102c21c3c0d440bf82c6405403e8ef7017e3bf40348ef3297a010421b8221041612041fd80b50c52289205fcefd086e35c46ba8647051e55e484d85211e0605840b885310a72155c8ee8edf1a2620fc260813510b21ef4aa7955109d64a4c2be80be865b37eca5e4163a616058a0d4c42b2292110a0b1c88f00d239ac0b1820703523c2ca5e827b013252d2181c46f0a4d095e32280b50ace287a0b1c30302c601f403490a11d71058e1818069065a058c1038221016a1eda0b1c07d1d364c343d3918b04ae080c0b195b11d810dee70c94af1f050cb6850807d11063aecabc8ec1064f28dc9e0430380fa3c940348e6703523c1c100822107fe38145ee85550c8a3cb20d4d37913c9058e98687a1107e520475d8a6502c506960d490c680d301f40308069034a108c181801f064e40947fb80ad047e033419687851f710cb69fd827b25a6058409680ad003e1e147bc832d2081069603481a50ab2112c25f837b1ea64d0c7e3437b897e4c1c25f806900c23e7c12581a50ab201a40308f6108963fec0b384bf06f6276425d9152897f06941bd80690ab23b9c2258f3102ce27640308f091b0e133c25d9597006a10fc097915b214a1f1c1fe84bf2286011420b84850eb220320d2c5bf0f0601a40d247838b7e01a40308f9f1ff21a862c292428b7f0dec0348ef91e5e16140a2924b08ca208c86592af26ee3cc21bdc06900c201f47f68f231f72095c1bd855908963de46bb904286f701a403e8fb900c23fb4791825720824f043d387db259901a60308069064e0dea034c06900fa16fc42485590896225444d8f570262281c3c187a10d42291a44dc42b0aa231b40ef8b6a912b112c2ac8edf2a1e3bf2424c0691092225244bc42b1edd2126030889726ee40547e7842b1091225eafb8efa912b01f403485bf1dee40547dd844b1f7a224e21594888b7f01847ce8ef311263d342df844b16ae3e8a2dfc0610b7d224e03085590b7f3e849e1842b26ee3e8a034c06100fa01a42118303003e0c9c81292d3015a04b40b081c700c2065c03092a5103a42943c28fef23de3d7a034c061112616fc98380688eb311ac2e88645113a15940bb875880d3161498c957700d204c42258f648eb300d403089ed18d24d749ba86b509710fe61fc80a48b7f1d649bb8759254a16fc4108841112916fe2c282030b7e16641fe8d448eb31d6498380610eb2224c03e8f5f158a281a3acc07d112e1d644478f24912f09d4793489380fa225c9bb855900c24a9441387a9038e224a44bc5590b0a4a9441388210f52) (q (ReplayFast.packedGroup 6 0x10dc147801b21361484843837701b602c41e840db861a0f2c0bb91af01b604a20f0c36b162a2d9c58341dd9a3e346c39e8cd0816f2bfc05b8b6c835f138c70c854f03e105460a681511e7d06a624085448107020c606856918f20d9464e419f96a62c2c1bc8b3a81df31f4615837f19e1036e2e88647284e09a400580170186031c0ea81dd290e0854b1c961106f9020e1da8d33181901a65228a3306fe0d94541887d14a1016e02d913302b601a400dc00d0c8e10dc1478521210e426c1d9960904d20a5c1238d9f0e4655e40b9853105aa2b1c1958f5d2b0e4a8400d80831c3101a602d800d04d2056c8998647086e0a3c290908721360ecc0208177061a03c403480db06ee02c455140db883a552430540b186ee1d4c041c36b162101a627180691e322d5c7b840698a9212f40d4405b801a191c21b828f0a42421c84d83b32c1209a42e89427052e091c0b89249042a0b541e5832b0ace4f9c02d853f02be41dc44c405b851e426c32384370a420ecc0b893e71c32006e29f815f14210036006807d00363ee40348eb7040e0334041805b0846156425186571ef20bdc417409985e2178a041c00d00fa006c820800d019a01f400d8fb9049201a475b820700b6108c25186570442020c7bc82f7027e06ba041c069001a01f400d805b0cae3fb421184a3019a3ee412481951d6e081c26c904302960ef42a680b080370034066806900b6026404187dd04421744a8b844b08464c4417b801b1f3e3d4c121834d174603bc40c401b80b6026400680cd00d2020c3ee8221003635b412486eb07a62e9200dc05b08464c442e880992a2e0bdc00680cd00d2020c3ee82210036198c3398db50b2616141a68bc880370034066814300b6026422585d12a2e03bc006806901061f74110801b01b503be0208437010a02248dc80a507f203d407b9321033d006e006806900b6026404187dd0442108c00d959700821bfcadc86a3091650ca06dc041008a51fc5e08af7033e356c044801c81070a5c12380828133003404c80db1f3e3f1406680690fba088402d8423262203bc7a9813f1ea6033417b8243035f0d3427e40ef801a036c02d842326223f14066814b09b23f1c7e2854d1565036e00680cd00d202643ee80da81630bc40818191016206ba06dc1950492071c378400d80fa03bc03480db1d16016c00686571f3a082c1108fab0846156425181e11ea1036e077805b00d201f432b822101b63a6c101806901de01f4754800d00b6108c2ac84a31cf6078617b834d105906167d1851b1e9903be0c2805b004a003404185d12a2e112c03480ef1d2239d474386ed1d1103be0c2805b08464c442e8800d2a2e0bdc03480250106088422581e1041603bc215844b0ba2545c012808308464c440f084bb088a546c41f88450af6462c39288011a2e38641e2822a81df138c0778f570486285c5d18085103107860cb8fa31e9a5404a248eaa830b01a402d800d01b6174401280832a2e112c0e38ea12a1e39da06dc00d0896081c2c293a72a3610ac12484e28107108c988843708961744323826b16de509c6b691e90b46385a006c07d001a020c7dd806900b63a2c7d584230ba2128c32b8f9d0442219c10581851f86191444e8361017f1b6c1ab4083801a016c01280bf022e108c231931100d20bdc0f083d301063a5c7478e891cea3a1c37383bf069a090c64e8c0f0bfa3262041c025017e078402d84232622118c17b8069022e0884006836701063ebc28b8f551ee60d341218ba28107003405f805b004a07842e884230a124c44231811700d2088417b8367074a10dc418862902b2036c10581450105036e0cb80db1e990d9e1e983670a4e082c7d78f55069a0ef45e24527847e0d9c10585570dd6471a1b3c3d3032e3d343758df1069a1eea05fc0bf001a01a47488069001a3edc74740bf801a016c21180690ba2195c1b380bf1f5e3e847b98fcf08561114a8d88450af6462c30682430c8a07447ea40bf86ce01a402d800d0cae088401295f10a9215542718fdb01b602fc7ab436780d2016c0068657047e1ed47d78fa11ee63f3c21584450f1a2112114cff12a1e3d7a08bc4230ba210ec1d385090c8e09aca138228801b016c21184a306ce118c17b807d001a195c4338069022e3ae47548e7b069a04fc74d8221040613f65798a17010a2e8a1b3c00d00d2045cac480fe822f003402d807d0cae219c08b400d80d20264006888f0ee9078632281e086c328945d68bcb010a2bfc1b3836106de2f0c5e894f517e1125e84394ed06ad1056020841488e31744322889d233110566a2848f07f502fe32285d1113a016c21193112b2e010421b94430c1a1bec970856f28fe50cc31c863d092a02fa11ec159012908a620a83a480931f6c3d78048835708f45e741a5abaa565c21b85a90c520a12006c437001a03569bc883081072bbc579822915d9006e1e986eb15e900360068645013201a4110801a801b01a404c805b08464c440068221004a17442388423262210dc2e887e9034a40b49e580890816020c26f866108a20c040d58207143a035450a41ab93ea28040d589f088e314240f083a5047e045a1d2c60d225656720f0c05b084610dc2e8871f02d6168c2f786fb205a1a2c6ee41a58082108c98884370ba21fa42bb8726801b01a404c800d0442191402d84232622) (ReplayFast.packedGroup 6 0x30042d781d5063a016418ac487251212ca183cb9b05f34124828952520ad00ee01d801a8537003400783ff0c8e50ec20f8567008a33b2116c567008a29a20dec0f9090d00ee8898aa90105006e06690192a4a138a007c00d037a10642e8800d086e363c00d8413037a08b420f803b06fe47a459e84d1099e521c308924700420ff489f87852286121400781b708a9003e2e8801b083e182421b81bd07fa52643148611001a19fc01d80210826428c007869c84af055cad741bd8036112c0de41d38a3244e419e90970c8506f600d8413001a08b40de8315060e0c441898c67004a091c6a78e371b6a05dc11280b50416059c50541bd8036107c0068d8f086e1744acb91e9001a006cacb8d8f045a17440de867f016a276492384d1083e182489f81d300820d9a0dec00d2b2e363c2c581bc845b095c00d41d38d6a0be434e41bda48e2762022c1bd0ab6154cb264043886e01141fa8042838321ccab98d950e8e2a520d8cb5b16da1d1c5a14181a2261ae40eb405b8302016c2aa854f048a3ce20d7c28f0c7d06965b183d1045a06043f5829f1ba21d04672418f950216d453e41818302152c2aa8ffa8303400c2a78ff881b71544b02405b848a036a021c043069e0c8a00dc00d0036108c989805b026f118c0ac405b80360034874805b026e4c4c2119311004609b46c784370ba2119c0ac8567038213742c583a50cfe0c6c349868900c606920a8c62d02a1016e006805b0b16006c21193131b1e063c17495970301063e006805b0b16006c98984231b1e10dc2e882970c8e091ca138181871e056202dc01b08464c44006826d262643a421b85d10cfe4acc30686df0816191418d912122720a6c9f7887d09fa016a061cc1b180a0d74608405b8ba21834322907f001a4acc0968159023e0f6c84d85670c52016c0d8818f035e030c0c08371199906c60d881bd0e8e1cec6148c7b06ca327a0ded07712d106c60d886eb06d506c66128c1706ba302a0d7c18f035e16d46578365190d06be65983651915030e121800680b70334aad84e3037a09fc4238ead0fa21bac552401b8036016c9af81d280b706c401d800d0042016c0d781cb2832030a063c0c705d61c6c19841af83620034010805b0b16363c21b81d30c8a17dc0e0815d035e534c85141d3886e06c401d837f001a016c2e884190b7e1144022937503a511461fe81b083a710dc01d837f004201c48a181bb01f22ff20d7c00d1b1e162c21b803b06fe17dc02e838f0bf2191489984a307da149c17b856706ee06ba0e0c43700760dfc4fb838e8363003402d858b0036363c0d8805d0bee565c1c7815d26be016c0d885f7001a162c22891190382074c186845580821d942514451a266016c0d885f50bee17e4322801b0b264c4417b8083032e38641e289f88363057c0d84369947228ac1b48a2c87d3002caec41b18b2606c2115d139067a08aa1becb1716261cec5864367886e02946be837c853745ec81a84950089016e00d805b05360d9a1bcca1507d228a21b3c3d30a7e057c436431b8bfa17ec18d81d685c70d9c171429b8c8a016c32041a7993231d41b48cdc80b7016c2c9803b00ca450c24c806302be14fc50141a580ce12e20c7cc13180e0d7460f405b8ba2016c14d85fb001a063c2c98219167a019c21b94990c8a01741bc81a5034d0de614d8437001a063c2c982190076019ca4c862906fe084402e86c68537063c2c9803b00ce450c21b9499001a08642e884190b7e507a0dec4490199067e22a84510965016e0af805a82a332ec14d8c5a801f00340de91ed01ea003a02dc05b0c8a006c1e985e3146a016c32284370b26006c0c7960100ce5264314862702a22d8c29f8657033e065c1bc8b710e7a2dd232bcb49168e1cd45a2419f85362c743a18b1e82a338640a8819e8aef15dc6558c6306de32022f1c00d0b26016c322805d003610dc1e9853f0cae178c10c8067293218a431381a523da159c1aa84f7019a38642ad964a8caf017421b803b06fe00342f1821900ce0844924902f2931178e01d800d0042030a0c7c00d0b26008401d80c280b7182c2c9803b001a00840af818f0ba2016c2dfc437051a574a0e2d08729da2f520c7c1c301870ff4038405b801a182c010803b0c12465c206843706fe363c02d83fd007635e45e08d5b0389016e2df9087092e18fc31c865d013a016c3b880c3031d16fe093812902da2ff43b84593803602d2064c5172c95003e2ff800f0192128a2bccb532c5e2cea2bbcb5316660da459244f789ee2c845978363164515a652e85b714bd14ce6208c3f0e86307a293c4370c4e223228bc8ab206e2dc227ec4370c4e14cc1fd44e794e21cd453a448b82de31a21e8cb731ba2348439c8cd286ff1ab4a1c41af835e03321bec05d086e33e48dc86292a710dae63b836519350cc619892cb0ee50d9e1b3836528e50d9e51f8371149d0d861b08c8d19690d861b0837506d2325a1b0cc6506c631c204bc09714490cae4ea8c9306ba32da18cca53149a0d8c1ba8a3e845724741158224851b0ecc1d7863e8457425c18c401b82be006a0f8c7a50f9a56b206dcf2f09ce3cc200dc1f101b6006a0f8c647086e0a343b3909a81b70034134864701b6182c2c581cb225202c206dd54922620854058c28f05a9016e9708124803714fc02d80cd052e091c00682690c8e))) (q (ReplayFast.packedGroup 6 0x3ec02c800d113a05ac0c08bfd00ce03ca0c0c0190c8a042c0b5805f001a03ec3928059006a0084134826d03021dec25481bf80d6422c29f80b6830319142e886090812509ca1684950d66129c238871b030228d43b8416b801a03ec00c810b0e4a016432285d1113a01f4007823f04da18241928409284e0084036816b036e070c5fe839b211614fc5ea84f682d70064322810b284a28d407d8035001a008400c86450ba2042c3048409284e01b4392805900fa003c11f826d064a1dc4072816b2116421c2bb418189fe496a09dc15d226613da085c00d01f6008402c80190c8a003c2e885890b1606fc302843f006a20d4251801d284e1a3c36a92e108b2137a07dc00d001e0164134826d00321914039c3ff0ed9016600c8645001e00342e88d6d0c16510ca8f8423060e509c239871b290e01640c0810900e61d5c1e6830b021501ce00680190c8a182ca2185d12a3e509c0078473060e1c6ca4381810212108c2c5959d1ada01cc02f80fb0276042e88780ee81f7042451a849507d2116a01cd42708e60424010803900d61074072943d0c7a0c8c04e847f01f504260108219037620245fe4073801a06040108059003219142e8951f284e182c0079443060e1c6ca43847308465674039803500e2095c3bd849f0926042c0844257801a521c1a384a50932042622d810905d64d740bb91ec80e7008403780730071060600c8645001e0ffc02c944308461db2077c53f02be2da202cc00d003219142e8951f284e182c0079443060e1c6c23984232b3a35b402c80b107960a3c4f28bd3221e0c740bb815f07ed0166007801b821e279200cc01b001a01641368019083e3fda02cc01b001a03bc2ac8019006a10fc02c83f901e700d40528d7d00420c3419080ed01ea06dc939405980fa003c02c80ef047e0d9c00d841f0ba2003412b86090ab2006401a83d30302200c0799645045a055c0a6851684af107c25184d10b12162c2fc8b9e81e7003c02c80ef047e006c0068019006a06042a3841f0946133c268855900421a9c889948701e61dc427f825683573fb42a78ff0830301f400783670ab2107c25182f7034a0c941df818109e213d40d588030512195c6f881471dc90a2688984ab1581060666883611006444c1e840f38042015c0db86b90fda1984346848701e619e428340ef8036107c02c800f001a01f42e886110af616242c5834e803700640068e4900b20f4c02c80ef0032011400d807d001e08fc0068367006a06942b381d1077e33440c085ff10060f420c0d11303021ff41b041d1819a3c5480a9018835733745a1836f193106967f68f072a0e45c20c0c3bf0d5e06040fc81d10fea462c42988450e961b9c22490408303444c01081db180206040d58ccf0b6e33320c0d1130956129c6bc40ef80b20f4c03e800f00b2006c00c833d008a159c00680350c1603bc316909307661cb432e8181007614ca077c33d008a159c01d8c43183e1ce4620403b81de00ea047c01d0662023c25a40d19e5a001c12283668077065c1228f148037003c00685d10b12006c30285f9087e128c4a5868e8037006c0068019004210fc01a91b9014e35f4052803b0d524dd41f9806a8077006400d800d0b16003c03e803b0ace0114542833c80770084a6991370c26042c97c401b801a162400785d1003600ec30285f9087e22a4068419f877e069a01dc01b0ffa00342c5857b00b2003c03e803b0ace011419e819f07a62e6a0cfc5f70b3d03be121824f1e0d006e00785d10512006c00c80ef00ca019c007830700b201f42518567033e0cf40d2851906290a6e7f68f07202a3fba00dc00f0ba2006c144c5f9087e1a3a00dc00d0b162aa4889807d001e15ec14483070b12174414d801a81df003c006801900fa03bc2b38045053e0cf68249051202a3cb2198c45703790c1e2e884090bee1a3a077c58b0042534c89b810b006a01c200cc059001e1744077841f07fe0cf41b2860906d60064313862b07fe034489c830680330dac03e800f01de01641ff833d083e17441b28611047e0d9c198836b00b2444c1e9800d001e0ffc00c436b81de016400783ff067a02d21b3d0491e5a225c82b433d883e003c006807d262609b41e984a3107613d435386a9067a38ca1b2c00d001e03bc02c807d0b1616242bd841f069f128c9238d8322963782077c00f07fe03ba116cf270a9e3c8a077c0ef04590c960668f15112e138a183ca6b0f6e16dc5364019834217745398a4314ea296435e8739003103be00685d101de19fc18342f99e2a065c86e8ea881df003c03e857b07fe03bc17c83250846159c1a7804509462a2c14f434f801a0c942b3842304da4fa403e800f0af60be407783ff067a1aa41ec86d50c46521a19ec273053e3744660429b89464b8414d433189ce29ca192c307001e0ffc116430780b202d214fccf319e21cd4677429b887e1ff436d87f7062e0a4c50942899c3e388ca928e268037020c00d40ef801e00341ff858b00b2444c55494d3051217e42b380450cfa2f5c0778cbb053e065a144c00f222a1744144860506490a26006858b001e15ec03e85d12a3e1a3c3fe803a80b3003c006807d0ba2191c134943b2a3e182c20f94270af6162c239868f0e5a1ff4336829b0042085c2b3804500760c1c01b80590c7900de006826905120ae401b40598b12) (q (ReplayFast.packedGroup 6 0x108c09b931280b3016c225805b0876019403e800f1606006400685d101a20164010803501f65734084813b0bf6142425184d5021630240b58bfc8217084410c8b0300ce05ac085815082d7387c7f990151b0505461428677221a46aa09dc0352b9a03ec21d85d1284e2ff460480670992451c32f866b0e0d042621d831b17d6166c600862503b10166068805b0876019403e800f1606006400685d107fe03ec3b685fd0bf61d8c1d384d500b2247489c8109021619dc05a91ab0b4a44341c193ef014d042e2fe865f228e00ec37c8c2c82130c3c18f822481f7444c89e868903ae1c1c303850881a3016c21d85d10c8e509c006826900fa003c581828f13ca02c40f58573042a0a1202dc00d00b60194211826d26261f94006806500b64c4c0968423256601f40078b03003203ec89e86df0ace034408483ff22724f9c02281b68213003402d804521d203ec033807d001e2c0c00c86df262604b42e8806501d2034421192b302d6159c136913d0386054461540d1a092415c13f905080b701f40078b03003203ec89e8065001a174402d841f256610fc2ac84a309de034427c810b0bfa06c40848b2910de0772085c07d001e2c0c00c800d083e4acc01d85d1087e13bc20f85d10c1a0034959807d001e2c0c00c8325021606ac0cd86a90c56189c8d591e882170ce40d2405b80fa003c581801901f644f409d805b047e17f41b385670215016e2b3805b01f601f40078b03003204ec0688045021201f40078b03003244f40e081c380ce06da085c0450212077202dc07d001e2c0c00c813b01a203ec89e913927ce159c1ff810b00b606da047c05700ce023a0dbccef19761cf4139413b801e03ec006821707fe0194323807d1606006489e84c9228e19c432f846d0ace498207dc00d00ca01f40078b03003203ec2fe85fb02764c4c21f87e50635066e1df8c250e7630a20b5cfed1fe209fc7f7413b801a019403e800f1606006407d85fd03ae444c31992e70bf603242e8843f1006016401084ff00760c6c1b383250ab21f9427791e906fa360c09e8db280b30ffc05a80590f6d042e1ff8c2b18661d1c60d40fb8192019403e800f1606006400685d101d210fc07d803b06ce04240f986390b5e197c33587070ab213bc0ab81dd036205041164109a7ce0ecc1d889ec81f710fc2e8800d01d201f40078b030032444c885868903ae1dc4642830d0612181c9f3840b0c721c1c0728559004212fa074c4231c410326006864704d202c2032c07d001e2c0c00c800d0ba216242c585f50c0217bc03e800f1606006430085f500c9030e01d80c3064901c6084948680cb174421f84a30f961a3a01cce1f2aee389a00dc00f0036003c03e8b03003217d430180b08033003c00685d1003210ec01c86450e3e1a3c038856308e100e601c83d300c20192038c64704d2182a032c00d00720194a1d83d280cb00e400c843b001e00342e880650072006400680710c8e17dc2ff81d70c660cd4ae683d480e3003c1ff800d0072006421d85d11a6a01c43058269079e0d04a1240718ba210ec69a9427001e0ffc211800d0b161a3c5548723290e11ec3b6843b051e2794887831d061604345e98531096d0196032864703a501962e8822b04d20acc10792ed0c1500e600c80390c8a274a01cc01901f600d4ae6844b001a01942e880390cfe003c03e833d019203a423186110a121fdc0e1807081d3191c20685ff01d21a9c354829f1bc103a61088219006a573421d8bfd050a4d64241862d0a89032603e800f01f6006400685d1007219fc032844b067a00d4ae6810b08c6142425187f70ff2056c89980e907de0324886852f1b35042e03e800f01f6006400685d1007219fc032864708960cf42ff81d72226008401a92e701ca0a6c01d81d1077e2eac077d145174903a6889807182760742032c00d0ba200e433f80fb0042006421d800f00fa509c304860b083e00d4ae68065036e2ff4604839b00ce07140b5406580fa003c00c800d0ba200e433f8609083e03ec19e840d00ca01c4698908717d618dc6cd825d0a62056c8998a1080e300d4010843b2226125425384ad0ee214f4381806a80cb006401a95cd001a174421d9427004201c49ba819b03e60a440ed801d210e0974074403981f60064007800d00fa0a2403082bf006a57342c58589004210ec2e894270d1e17bc3918605290e042417580392372581a01cc0352b9a10ec2e894270d1e1c8ca4381090b12162c2f786050216112c0328039083a114cac38d9b0c6e03ba01cc3e9069200e2175d11309420fa490b428981f60064007800d00fa018414482bf8bee17e41f68ff70d4e1aa46f08e33053f1fec6c14289803203ec01a95cd001a162c2c480210876003c2e894270d1e17bc3918605290e0424038937504af0c2c0cd92fc8217174421185ee81f7003c1ff801908960034007807d0ba203ec33f810b0c8e0cf405a8a59078a0a6a0b5c15d03a244cc5998b5306c62cea085c00d0ba203ec33f860b04d21db207dc00d0032112c007807d0af603ec2fb83ed1c3e3fcc71985552a9d03ee006858b0b1200642e885ef084618143b6800f13ca043c058405994d6075c88985bb14e10066007800d0ba20064322805904d203ec010810b0c1210240b58d35057e173a0c0c0f9096d05ae00c86450ba2042c3048409284e) (ReplayFast.packedGroup 6 0x38ba0aec73302a7159c07d415193fa0e8c3f0413b82aa050c5a1413781ca10aca808845110a04dc389861e826f540441f87a1052e0f1400a8733001a4b8c79583d314c202d41fe8cbe82171ccc07d40e58e66003428980f3083e039409b810b0e2604ea085c41f0856153c399800d032e1bac085826d0efa3e9a09dc19707a61bac66f872f257a3f9c89a884d022f0c243049381022d04de0068f110856153c00a844701a23c1a072c0f301ca153c13580af083e0254abb8a7f0af6140430541238a363dd2078c061087233e457483f9050e2a8c186822305b9039628980f3004a048c08980f1001a1c4c030842b0a9e1ccc22380d101c903c6215854f01e23c52091c42b001a368c78f95770efa2cac00a857b1e0220fc79582690f7a42fc7558c211ddd045e1e081a682233c7c0a183e4821f51645c6410b9fee3a940818143159504260aa94a681e7144c2a78733001a159c07980fb87a61bac66840f38a9e1ccc079854f01f23cf43da868081e71c4c68f80c30e5e4af43648729226a0f041dd83b319621aec5cd80f3172d03e60578a7e81e7059c0bd8353002a2b644038499094a1f3c68988911a2103c622380d188720104389842b0a9e20f40688621107209ec2cc909b0a5a0fea074c14100e9031e89a8309033e4e0430440b9852e0a0406394f319be33ac14b82810172317a072c3ff1a124af436491351775034621c80410a9e10cc3898845107a188444288390b3249641fd8405060503262cc80588127213404940499f160bc412484c70f020d3409c8b7f0f8601243df40c798be1b2462c40c5908a462c11840c39a3e1b2466840bf819a3be41788f31001a3cd43898733017e161469592ff192902fe7f38729226a2292058c6e701f5026ea998efc812f16c42644093849e3132047c37f2a8e0fea03eca2514c20a7451e4073817e0e9a038c43f05260bba036d5970d8d00be21d802e80cf159438240378cea00da032c435043d00c6268803080c7107c6dd40198626006202dc281048d016621c841480af107c355403b8b121b0201cc05d1d4d00de33381cc803709342f24019863a0e32007c24d1035003602c807d001e2c0c00c80370ea6006c322800d0ba210fc44e868f0c72300401c802116be0f3201cc00f00b201f45818019006e1d4c2e88645087e1a3c182801b01a100de02c864500b642b402b80590c8a174421f9427001a00e4108807d001e2c0c44e937517fa00d400c803701d2006c01d805b00421bec37f832500c6019c05280f302da03d407893cb2266056c0dc8b0880c701b42648c01011d016e006803900ae0844010801b00fa003c581801900b21bec37f86450ba21a9c3af874d087e227401a85210c722ff49ba80e51802031407c80f508da12c403390ae80af003c2e8801b00b21914006803701d201ca01cc0370072015c00680590c8a174403e800f1606006407486fb0dfe00d40108beb0b3630040ec82fd037d015e02c85d1001a191401b80e9003600e405a8096807300dc03e800f1606006402c8645001a17443a68039004210fc31c8c01146a076a01cc07d001e2c0c00c80590e9a1d7c2e8800d0c8a00dc074801b0dfe1b7c21f889d03e618e4290803b10fa16bc13d82f9146a075c3b8860709460ffc01c839302ba44cc5998b2506ba2cea01cc3ff04f63c7401c811f013a14fc4fd4039824604b401c8f2325ae410201cc0391d723fbc86e8f24807309fc96b8f26806f01f40078b030032016437f86450dbe00342e882b7006e4c4c096805b021e00e402b931321d219142e8843f0c7a018c04d83c680c7162432280c702b100e6007805b001a00dc989812d0ba2016432282b7003601f458180190dfe1b7c353803909c6033413f901880b700dc2e8800f00b2191403e8b030032180400681110c061bfc21f8ff70d1e0ffc1cc806480af387c713827f1c4500de2e8800f00b2191415b807d16060064301800d00361bd401b81cb087e2274a13887d00e20ffc06140398dea521c08781cb0376174432282b70222180c3af874d0c7607a48bd807107520b8c031805700ce0f1c1988453096100de2e8800f00b2191415b807d160600643008603001a162400d86f50df61bfc01b843f113a128c01a9427007621f49709487064a056c22c841d06ed00de2e8800f00b21914006807d16060064088860307fe10fc032874d0d1d006e03e800f1606006402c8645001a09a400d802327120ffc01b8065060a032201bc00d001e006c9c483ff21d201f4581801900b21bfc08b85d10c8a03a401181bb021e0ad48e682cd0c7658e41cc87510215006e006826900fa003c581801900b21bec322801b0ea60f2c01b92b70a420acca8c403780b2006c03e800f160600643a98305001a09a432285d10af6044415b805b012600e402c807d001e2c0c00c87530c8a016c006811107960f2413480370c76300497e401b801a09a403e800f1606006402c86f50dfe19142e8801b256e125ca13889d051e279405881eb042a2f4c39092490211042e2658180821307240ae837703a103ee0a9902681a30ffc068409387fe019612b809280b3003403e800f1606006402c806507a50346115942480cb10fc2e8864704d20a3c69a9427219e0b5c31f82cb27ce075c2e885890b1617d430085ee80b7043c159863a80b3003402c805b0896))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc74041bb802a3afa0dccc451cdd01ce1ab86d900e506de3d0883f290106ce215854928c906c60248e188357081c7eb41a788720104242848107f1069613584230479067e3e0834d04a2217a0cdd4a319f2367c418859121c207620c6c0bb098204d4425924b253a05f487d40a397f22c640428a3a80d700d436280a300d5060e9c587d683030054792417ba18a4294b16415d85e2053406b4153802a03fc7dd413b8caa0034329412384b2436a08bc259029a436a087c57f2a9d042e00f8e568213376c0c140fb87fe33da07cc4b9096e113c0de40f38206079a078c2f11f89028e05191fa81d318c41fd40e588ca13b4962409383661f7a024c7330092024c05f80e91ff60f1407884e307a604ec00690691f0e138c140834d01c903c6022815281d302fc04980490e6603a427183d30dd604ec2ad80f10092138c079876128f903ce07487330126156c07d86eb07a60124271800d1eca04cc1a68b43193214041d68d31094e32fa078c0930e6602fc07486eb07a60124271800d201a298409d8f9502662d0c121859681d3156c049815c81cb326493e8c58817f024c024800d017e41a47988ffb078a034e140824525ca480205fc09300921ccc2ad8015017e10b427180fb00ea3c3479382c700b2030e42285992bcd02fe02480930ab61ccc006900d1e860f1427183d3028e0964530807918da02d43d387a5084e00d42144075828e01d2049c0490126107c05f826b0186138c1e0810909c6050c9c48ec5020600348348f8701a606240b08113015e2ba482140d38f921eb44448e0b1f8d030e05f809304d6107c024800d02124e2420f873309c60f040a180c30ab6005416388470fa206440c6816102063aec0578ae8818709ac0578e0b002a1f8c82a800901e102fe049804901863cc427183c1017e034c0a380790f4a1f343d390c5001a41a471c8297048e4cb40819043031230840b094e5217e09a42e58fc724da147a069c0611d8902fe02480c31e62138c0a380790f3e42943d390c5001a41a47c380bf018f093c59840bf82c2044c05f904281870124271814300920034271855b0782030c03a82c7108e1f440c8810300c239b2061c4e31e86051c03c87a50f9a064408180611dad02fe1cf909a817301e43d08099907e4f82049c733008a159c07c80490126417c79893c10f4a432c27184650c9d024e006804901260264aed8f388133012400680e901273d0c193907480931ccc00680e50132107c0248093019a0f4c37580b909a60554989809f098a02fc38980c711023e7a05fc8811f95027e0aa84d3083e02548c2870d02de027c1ee40b98e661bac066841f0aa6003405f823f01721c4c21980c71ec21bbc099816721b21cfc43140bf883e1ccc006884d017e1c4c66f40bf8aa602e67ff84751f15024e0248099083e154c0728733001a024c38980b9019a0f4c37580bf018e030c78440c78e66031c66f40c3819a051c11f87330dd60f4c269841f001a030c069872f257a3f9c89a811681a71ccc1e98b490a0213ec6988cc9095628d40698ad48187003408540bf883e1ccc006884d19bd02e607280990092024c38985530e6600341e986eb01723b9c0b380c3021e337a05cc0e50132012404980bf16521ccc375823f08661c4c2a9800d00fe1e7c41c90d901723d8205fc0930e26107c399800d109a0f4c3758cde8127107c2a98733001a3ffc79a83c501263e2c26980bf01e608fc03d87a5019a0f4c3e681470322042c09180c78e5e4af47f380c682471ccc5338b4903c613ec6988cc9146a034e0698c7a8217335c7f391350bd103ce20f800d109a03341e98259185102fe0068fff078a154c39980bf047e01ec3d287cd019a0f4c0a395ad0a4a042c5308b431996078c2488dee817f0f1439980cd07a609646114093a206448c50340498132107c2a980e50e6600340668093271209ac02487130866044c0578e0b0fc60254004815501e215b47bc40499d9202bc70580951f960554024409381ca026406683c1083e154c00681230226024c13480bf047e01840a3807f0f4a1f34ad6819102c204dc0818eb68127026407280f309a600340668123052e091c20f80931b160e5421c83a70baa308485f9487017d03ce00680cd0246044c1e08553165203cc11f826902f6060477381f71df106060f8807e82f705840b38f79026f41f457440f396520034066812308661c4c1e0841f0aa61ccc42680f301263b9c26381670a5604dc4318aa30f7a2d2461495650a020db467240938e661c4c066841f001a024a079c00d109a03340798cd715462e640b3824f1dcd04de20f884d17022bac280860f173a46341b68b8a82470f042a98f35028e018476480790f4a1f3455240998aa61ccc2b380fb01ca033439985670aa6003409b842304d60264831871301e6382c1248fc481331ccc00680cd0782154c09186e708460f040068e0b1f96092404c413781ca03341e087330ace154c00681230aa600348318f35016312f405841238e26030a090d371269903ce4268c4281cb1ccc00680e5078a03cc38980b881e7039400a83c5026e0a5c2a780250e66003407983d314c202b4a808845108e462c3e88121203e57a409d8f80824300540b5842308720484269815518420e9c78b9304824310e4020854f0246050c12181208247048c759416bab2e) (q (ReplayFast.packedGroup 6 0x21541f09183002a21bc0068f271e563cb43898f1507821d242da94548137003443580150c96041c7938d832aee15ec7c940998366003404d80bf01321ac4a4e40998132071403a84e2813302643d08079028e386205fd597001a192c083842d085642845da8fd8813706cc00694d901361d3c22188470fa203447a18f4b017e37240b0811081a30034a6c874f0886211c3e893ff08ba10e4acb841f01a2134c61083a7260a1c0412d850f00b204b431893492135034600694d90e9e110c09780d12a1e3bc2097c00d29b21d3c22188470fa23d1477580bf025e040c729409b8366565c0068bb51f2615ecabb809b1e85041e37f81070a8e110c5bb91708367107c00684cd087a0e9c0d985050393157c02b82e1237a4c120d9c19b002a107c21e84cd074e174c0068f2b07fe16aca9993e12a1a3bdc42288410af609a43c4912f1bfe040c02981f90b6e52145ec419b801a062eacb81d0822b045400a818b0336414c5258f28833700542e093a51e4d062e08a819b0316292c7268e5121423f5c96d9183020605040018001005600a43d387a30f424c64862912f0f5e20fc2bd805320724f840fc820d05da11140eb8403047e0e5a0c5cf411b323674abb95010aa220fc4208847103e44bc3e883df0d0e040c1a8846100a600ac014857d041a16dc0d98f47051e426c0b0818b028603020d9c83d05321c54310419b848e4e9462285c12b2e3d0c08190d50ffe4fac087828f103a209c11f874f213642943ce864902c2475c9a080531dd63bf40fc816d2c1254ba0c7c86927c104560268247002a04540c78f291c56460c3d0883f27c2477482c905b051e19243ad848c831f00542e093eb04a23c5208ac04d031e0454a78855f039a120424e8fad02c205048a7807908ba1e7c3d090a5107e066ca51871f0e46055c0f7850a833752fc7cb4115831e013408181151e8e0a3c84d816102e23bb409781cd0e3e3d242ad8b6523b9045621e842d0abe0734240849d10621c3c7d681610b324f84776883f108a04bc05d87bd110a52cc08a418f809a1704622818f051e426c0b08171039a1c7c3ff90d5021e20742ad90a523ae3bc20c7c7ff21aa043c40e8547214a120424e8fad02c2475c7774165849e2fea05ec1d9225e51ba032d075001a41ca026c04d002a019405e800d295a1ed482640bd80ca013412395f7017a00540578165209a412c87495770b0a3eea0b2c0bd015e2ba40b0818f02ca4e84874812d20e60724421418fa0f241d4211826b0aa2540404a8847025a1f448544165815e33e4143827b087201046be8ae9017a563400a8ff3033605b40b2842304d6025408f83a71a7235141fd8495091e072c022818f2a3505968398fd12a02172c41f90bb02c9066e05781a520e63e3c7e881f7018102f63da80af002a02f4826904f21d254cc7dd40bd887a02bc05e802304ce066a05ec0bd1fa6040c6c09340817b02bc67c828704f610f421680bd084620c42e585991a7230e41d340bdaa663f42032c04d048e01948c481b3295a464400a904b017a171c0b78f7b2bde54020d9d191002a05d48c480bda30e00f40098009015e0a3ca5691911fe607ac13381ed2c7219240ea953505a5019605e87b500c903d60208ae9034e0fe41fd859101e90406020843915d20fe407b888b01e902f68c4804d015e040405e815b82b24e82080c01502e2584c57480271ae6413a05ec015015e1dbc17a85c527c21a647dd883f03e6010467c90bb2c2609ec11c834d1ea90196ac687fe809b091c032804d202a00342e08101017a10ac83941018b82003400a904d051e426c7f9843f02e205cc4188e410b5201e49ac87a1107e12048ee907b0c92158c94b90eb0d6e1442026c065051e003400a815b03fe081c84d855702c2043c6cc8d9d1e8210aca9294810b0615f441f883d1082207c41c912f07be06cc153845f106e213c23b802902020132103c015001a3c9c21584bd290220fc93d8f2883ff003479d93a51e71056eafb8015087e003479d8f2510621ffc86a857f0b32100c412954f0a861e242a3855b0bbe16f479f86df0d5e07fa032c207048e019480a815a842f0d34127962c82b700540ad94f1209e482c2bd85851fa6085c5259074842f09a46cf81d705da085c7c88141140e02ec3d187af2071085e0b88dc9042d056ea789078817b0724a674065840e091cafb80151b22363479e8f251e7610b421c93e12a66543441f8845107a3bec9ff857b0b0615f43d6888504d2172c3dc844d00ca3cfc0688f391b3e20c40eb859905da186c3888815017a40e4097883280cb3cf421695331df64f8441e85cb0f7212ec13488470fa22104897883f0f5a54342bd80151e4a192c78c80651a86040c1a8814302be0004588819106e2035a032c2690c96182c6cf821700ca056c8998669016d085e02081712aa636ac84d92dd0c1508462bd866f0c15083eafb8f3c840f17046d691891e7907ce1268251169507c686290a5018d06e60dc8e7083d74ebc7dd41e99efe078e44492d5034507763ed82bc80a3081c02841d3a14a435c10941d1883e10e42668763074e174c2af8481227e331439b41cd8abe52c202ad4c500a9072e325882a80a302ec09c82f100a107262a89072833f100c09a84c1033d071606882c683873c440688f0c83834ed41fd41bf9cca397c2038e6e837b) (ReplayFast.packedGroup 6 0x39e47328b5709c502ce0598e711d0a3b5c0a6817a816710b42e580b3022a397c09982f2822b154421689ea816710b47408e6d027a02ca05cd3e11db1022603a804d048e022405c95f7002a3ae4a568ed1085a005475c8d551d5a02bc21c80412c2635f4aaf8ecd038a3b4c1e581150ffe3b3a08ac26b084643a432582dd00e6522c17140bda6e249d205cc04d017a39acb0680790f46208405c800d21aa3b3a05cce6b1da2583405c40bd811201d40268115002a0a3c05e8e651d524f0402081b70ed6138a05ec28f001a00542ab812f1cce01043b58e6d085602f2097c14b0aae0a3c00693c10f4a1e84865883f025e003400a817121363af43749562822b022403a804d0272045434094d9276e39b208ac04d27821e8441f81148273005421e84d902e236ac8438545027212047334139887a05c426c85452a5212040dd41118376311475e408980ea013404495f7002a3ae473f8ead069a02bc0d28ae919f23b3c1aa825114aa0ac45164089809a044403a813901123ab473f8e6b1d9a05ee3708078811304440bd800d022202220bdc17b1cf23a0472f90d11d0905ee0bd8e651cda1a04a6c877e82f74f043cf90a502f63acc7558ed682f710b45ab81bc8273013409c800d02f639ac9298ece82f7013409c800d022205ec72f92531d0505ee2ab817b1cca06fc0cf8e6e82f701e492993c30f4e1e7c06090c5214a085a09cc43d0222005409c8ead1cfe39ac75c8ed100f201041a681ad207e1e7c002827b2b9d04e609c8e5f2a523a1209cc557027239c47598079069a093c9e187a702f61e7a09cc42d240e110a044c12f1cd639b42ab958f08560222097d25300f23b3c0db8ed4822b155ca408fe9088504462ca8ead026639fa087c10f1d0639d48ab8e84821f03a42ae9157085a1714748834d098e04e41ac40e99daa3a4c0fb8ed881af098484f40bd897a02269c78e6e80eb00cc0268075011202f473b8155013e134c2108d47048e005474d8439074e174c2ea85f3227e402a05ec04d002a3a6c019800d0112351c123950f03a23a8204cc423087a1d8c0b88a5b26d602a2044c04d2b7501d6019804d1cc6003475280751d421544216851d22e101d6006804d00ea3a7c00a8e9b1a8e03a203ac04d1cc64f043d1882100ea3a9400690d51d4501d602695291cc50136026803300ea013400680bd000e194c024407580ea013400680bd00d2026420f80150dfe4ffc22e95c30452013400680bd00d201d4222883f103e4a94044931303090226026800d017a01a404c80752a3615ec9ff845d0dfe32e420d954d0cfe0224042810080eb013405e801500ea3c1c7f89501107e1e8403c8147032d01d6026800d017a01a404c80b500ea21fc2b286ff19f2010421c841f001a096c06b4075801a01a400380751e221ac4a674075801a4f840e18075032d035e9c683f8817b026406b86dd0baa174c02684cd083e003400a8247017a37842af80ed227e4c5206bc00d002a026402680d71fea00346fb80e9848e074206bc42d009a005404c80bd1e0e14140a08c6d0ab6001a05ec099001a091c0c54099809a00cc04c804d001a1ed4803842d017a036c80184432aee20fc420857b0f5a44bc081835100a600040fc819702861f7c06b8fa105da09b40eb40bd809a1ed404c8103002a3fbc2408435001a401c02083fb0b2254cca8693e11f4215ec420802304da02f205fc43d00821204074909a8133013404c80bf1e163c340199501001a20f49b88f10817f013404c80bf1496400a05fc0bf00d24f0a04cc04d016a026478585570222043c7874111809a003400a8f07086a4ed44184099a02a026405fc00d0065026680380151fde0104b0993e11ed23d8a034c42d08564032026c247009a026421080af00d202fc006826b0fc60254004812d002a0344076886b10de110c41f8847103e1f441f0857b022255041ff945c82234d2405240ed899a1b7421e81c881a3192c37f8dff0aca183cace90090a0e15c411740bf848e013404c8069017e034400a886f01da030482d905302860f04a61950081db02bc2108e0b0d090346123804d013202fc03480af0842382c00a856501960344829950f1efd03460578684819710842698155251e163428640bf80d202bc2108e0b0dba10f42e186cd231a005405f855f0196034407680c11efe4164083c169004e461a076c0152192209441090c51082477470c890106f5034600a82f503d20302065c0151f863d449148faa817f00542668561237a02fc342871720b102fe00a868501823dfc0f18fbe80d302bc21094ad008210e467c8ae91afa1b34143806904d6025404d817701ee422495d863105560e9a034c0af19f20a1c21c86cd008235f457494ad0842382c03480cb02ee03b407b90892576034435880bf1c0a3f72068c439008235f45748177061a0bec07b8aa317aa33e402a80c105c60ac452440cb8082032a034c0af19f20a1c21c86cd008235f457494ad013605dc07680f721124aec0348e1b017f15fc08189e680d302bc2108e0b087201046be8ae90d9a026c0bb830d05f603dc8448bd519f20a1c02a80c10aca18c411183a700d20ac41568a4880d30304210809500d213e42a881ab06f1026e0578cf9050e010421080ca813301341238115001a06cc00a809910d6026c4378443107e21143d0881f110a))) (q (ReplayFast.packedGroup 6 0x13402f81251caa36f408580152a663eac7098f50824b017c216804d27c22114442817b07fa04920bdc05f002a4f84422918b04fa3c5202fc17b022e107c0268ff7047e01840cb842d0b96130c0268061022e107c812812d003e02b47fb806b047e065c6de8e55004a00346e08f4d069a49341ac8fa3097603b436e8afb0dfe17b402f417b809a018401a8117083e10b4006817b107e20f440f8839254a3bcc01080151e0e4ddc1fe84391e1a070c5e08d4529361544003846f0b32007437f85650a5218840c78ee10a4612ec12d8b8f1b12018a0bdc04d00c235ec08b841f004a51f4a80855b1e1a08240034165a54a3e9a068c41f01a104fe51a831882730774412411795920132062c42109a6031206bc87101ad0456232818c818b0554286405f80be4cea05cc46b1bd9026e101819504820202044c71f183218ec20d83f1252d0156aa68506809b013456d8054809b0034026809b037602e400a804d013601547548297018a134c044815526263a2c26282f100c63b041df83d310ed031604d8015009a39ec02a80151c263aa205cc055013600540268ea91d720034ac58114813710e4006804d0136359405c8423004a031408b809b009a0034afb8ed0818b0034026809b1d6601546b280251d0a031437681d11dad031604d800d009a3acc1a68ed1027e13042ab8dea813710e4acb80c50172108c012809b022f134c04f83a70be6174c2ea913f2b85026e216804d0136172c92680550eba462cadb409b818a565c02a8025001a0a0408b87ef0135045eacb80c5009a009400681d11d01031602681172bee3b3402a8ead077a0314a8041259a82351208bc055086a010424083fb0b3210b419940b9809a00340448eb3001a01340448e7100aa096403d87a1107e02e4006804d0112045c6b2802503a1045e006804d011239c402a8ed1278205242ab87a50f9a045c90f8eb2822f015414b80b524350226026808927c239943b08054822b1d849d840b3877e045a044ceaf00a9013609c80890166013408a8015001a407c717841f004a0494213886b099a1b743b185d30e3203b2092c243002a0034a8d84450af620fc422918b28f607e41008fc1004609b40eb94cd05da3e041a6862e822333140764089816601340448015001a3cac9f088452316044478a41158166013400a800d024a57dc8274111801a005413e8f2a81670444059800d02ca0614011826d299a05ec08a84e32a1e3dd208ac04d016604440b2818502f609b401194cd001a0ef4081811508561e5c7ca4115822a01320bdd597004a05ea0c2c111009a00340c291fd1f690616012804d0166066c088800d030a10ac7ec820104aa0bc47be94c6830b3564222417b801a07420b2d59701660224012800d02ca0744a6c4165811204440068f1f009a02cc1219597004a4ffc222845d107e20f40e88f4302ca3d2c10584ea82cb1ef465c86a30976134c09688011dde27a41198b7e8223010421c804d27c22114442883f085a4ffc22e80b3052e003408882430b9656d4400859909760fec65c84810ca606c2059c0b3009a003409c87b5048640c209cc04d024b2a649f04115888a210489792208167044402084390112013400681151e7a40c41de81252b1a120410583fb238e16642a391b71f5a02cc7e94125877a49042224115822202240268015001a04541059421085646042ab88411c0a471c89783b907860ef430c91d11c2a3ed42718563005600a423c826d090230f208ac04d23b23c7a088c04d085a4f84a8d884523162214140887b2b6902ce0ac93128113013412280b3011201ec3d0883f17f60054006950120aa14148ee905c816701340448eaf002a003480a904e81370744271408980ee013414b832c80eb05c45744055811201d4026801500aa026c21081551aae02cc7548e8b021e044475e40b38112026c03a80b300a904462c380f703f61f6c36f88252722570a087c42102aa355c269826b230a04943c593bd07560d5c039865d0cd62ec2059c0af08721b3204dc015009a026c00680b3027103de2c382bc8167026c006805500ea0134059811081d31c7c0e640b3801a0104147876b016639bc73685c704a215fc2f040b3801a051c03c87a1107e494c1f3409b802a013404d81bb1cce0594754409b809a02cc04d8e651d66138c2a8842d299d026e123804d00ea022402a80b30136107c269959708720e9c2e985d501d239c473681c50e3239ca074c14300f21e8441f81650173540476b40b380aa022403a804d048e02cc75980b9188a030205cc41f1b52174c21a81cd1842015c35484168167062c04dc1b9028e02e202ac04d00ea02240598421002a185c7058055295a461c73d8e8b004e05a202ac4211c16185c00a809b00aa39ec75f8ebb03ee3a2a02ac0af0842382c30b8439008233e457483f9050e0d5418680f705f60fec95d8115021e1afc02a80e91d0504561358dff15460b8a04dc0af0842382c30b8015013639ec75f8e8b02660d340b481a30176009c17340b380ea0134059800d002a045409cce6724a63af208ac28f001a426c0b08111022a39bc2e3812f84a2439a08ac14d00f2494c3d3879f03e23a0a088ce251cc902ce00a808900ea013412380b3087a055c08a8d4d241a044208ac1150372050405cc0790f4220fc92980b8822b565c0e880b38166) (q (ReplayFast.packedGroup 6 0x1044088427f801a2b22037c03500c20ebc04e87b100dd053e206840922c2283a09cc025078a080a095c7130866154c2b6409b813606ea08ac1b10226065a086cc45037d028e05181fb006604e4232810d015e04ac92588232196051408a93731c06066c0e1812500ea0bd40c2412b814615fc0fd410d88ca07ec104814f0565028e18381c3001a06f409c827f022e028c0cd80bb28be0332070c43105f9028e09c800d037a0c1c0e1827f08ca10f40b884d901c2004409580a3059a03f6211807281470c1c0e18171001a04e423281bd04fe03840088b4109b204ac08b814507520e84066815f04860ef414080a281c313640b88117087a1dacb0980b501c2548c1d483a30a8212249f98563010a033430c8243183903861778481001a1dac26c843d2c2602d421183a70ba634b423d8af9043e4c143b18483052a1ec4185810d01fa158c35983ff15f203845ec40fd89b210f4b0980b5001a1dac211876302e2045c09280fd0e560f14244813b198d0bbe26c8171087a00347d685450ac60eb452d812b016a004421195230ec61caa13fc43d001a0614089848100820fec962881d1046429487b90cb04fe0bbc0b884d90ed656fcaa981a91b920a2c87090ff0c150b3608b8209016a09146a587a70f3e1ea486290a527da42d41a5800514b6066c26092930b1e058416643078272003405e81bc85eb46e4147876929462ad46f3409b813607740308138813704e404d80651caa0744113c0d3077a03320f2c307074d07660a182f116460214601419d8836174c2ea85eb22fd02ae610841f05ea36a202ad13f03ca44fca438054807700ec0ce8589044e169c05581d885c30b8417a42898b3a0a22183c737060e14ea187d48b05f60cd416e430789ae1b4c1d34305a1ca15fc9ab430382064df481c42ef85de065a17ec5cb250506a621a81a885ef215c17b42f9818e033217bc4bd282102e601880b90ced0bd602b930485e7134c65c42ef83364ddc0d242eb8446044c0f742e7842e311410c42e380c207ec62281bc85af0864089817a830b01840de811303090b4e0df811303150b365748184854710f401f40818502082c15180810fe6000c8b442cb850240fa163c3d30dd628ba00dc1a300ca161c1a6801a857f15fc14942bd903e0ade86a821682a309a40a842b583920a4e2e38292856715fc6e342b1a31a0bdc1d342ab88420faa153c6e50dd2072214fc161018d094e2e38253233906d62c0826105e206d214ec4d3074d0a6e3d79324801f088c0df804d019a003c0d8429384a21b9443a424d8b0209346f142918d8604aa0e7d4630199054626d84dd290e4f2a07ac43901e904f621f81ce81fb0ae40a840c7827a031a05cc5650171039e21880e6806f19b401b401986160062070c0e101f90a262188390850b10f4142427f88ca13a201cc5fb007109d6132807e84e7108418086950d36570a12ec3ad1b55096e92c812481e30f7c87c80d8802b00540784257802a1732120c0150fb908f600a919e847300541ce4233802a2ca2117c0152c6508b600a9616845700543f34229802a21e2112c0151c7d088e00a906c843f00546a840cd802a033210cc0151e69085e00a8f32841f005471d4209802a39a2103c0151dcd080e00a8f3683ff005472241fb802a3b1a0f8c0151f9107be00a904483d7005483341e9802a41ba0efc0151ffd077600a8ff883ab00546f441d1802a3cba0e5c01520c1072600a9064838f005479841c5802a41aa0e1c0151d8906fe00a9068837b005476441bb802a418a0dcc01520e106de00a8ffa836700547c441b1802a3e2a0d6c0151ea506ae00a8db4834b00547c341a3802a3e120cfc0151f19066e00a8e7c832f00547bc418f802a3d820c6c015208d062e00a9042830b005475b4181802a3ee20bdc0151e4505ae00a904082cb00547f64153802a387a09cc0151d85049600a8eca822f005474e40ff802a3f1a06dc0151f3d030e00a8fcc80d300547464065802a3f1202fc0151df1013600a8fca804b0054784401d9b16005602f8117001a177402680c300c2005400e8025202a413c9bb889300c9009600a8117001a01348038ff527864ddc034401d80be045c00680c3009a018401a802508724ddc1fe8bc12936121406d8021003a03fc09294cb0891049608b841f001a151c35886ff048a176c80840ff822e0034525900c81b7045c00680db260e3f6421581df1f69036e08b800d1f4e09d4806402580be045c00680c3009a018400a816b1fea009443281df203d009608b841f004a003421e8057099a141435240c380be045c006804d0186036c07f8e55041d036e0e380da81ff045c00695f71fa5036e0268061022e0034788900703063edc80640c3809a00d402f8117004a003420f80c3002a05ac06d843902164ddc1fe94d91e862f046a2949b088a03fc2a8846f08fa20f47808839004214a400e8eef09a60e9c318930521361c0408d8d3e81b7045c006804d1e5639540e38fc081870134030805f022e00347888e551f4e05940cb85850271017ea7880c3009a017c21681171caa060c08580152a664f840a98f991f79030e02680db00be10b4092937707fa35746a280c30881049602f95db0301036e02f8117009a04949c48e550306036ca3e883f107a207c9528fa126e23e8a092c05f009a0184aed8f0a80bf) (ReplayFast.packedGroup 6 0x70c0b3823d170d01ae00f805b022e0ef412a805705e2050c0a5806b0336024c00683850379024e0d08221048209c45d0406b82aa134c0c6803280b7052c02b8421003e02bc02d806b0e3a1b3421c818480d702bc0cd8107047a0bc40c28439056228fa02dc421034209cc5be82fb122a066c18683092056070c0bb81f7232206f202bc01f05e2050c10f8af902960684104825f00b601ac0ab817d039e1e9c408809329be2df417d830125fe0cd418480570aca3e4c3bd864905c5015e092838b03f6003402b872f1a620b245b14093803e08240a5806b02ae05f40e787a50f9a1e9c408805b04be0bc40a1821f15f2024c07580a1024a0e2c0fd800d030a02ac84d81c302c20f92050c2f100b6052c035815702fa024c07b80a1059231d207bc14b003e08240e787a70fb6016c57c80d101ee07ea075c2b9055e300a049c14b00d6055c0be805b003e2be41e0812501260a3c15780d105c5024e0a5801f078204942b283b500d6055c0be805b0412097c1788af90126034460382e3030e05fc3248ab716f20b5407594748127052c00f83c1024a15941da806b02ae05f402d81a10592024c3bb90870655024e37f827680d7016c00f820904be0bc40a1814b034201ac58280a116460f040928565164e061c0bf81cf13ea2a6c57187a70f460b04ac183470fb61ebc5788b2d0b76024a050c1a1055a0b1467c8185001a09da035c14329be2df417d8301066a2454184865d0a16157c2b281250e5a0f0432b405b803e0bc40a1814b0342045c05a83bd02fa055c4fa869f13f1007e0d0814f00c22454564800d003e0c4418982470586016c16f83bd05e20a5462a401f82962b2400681a1029e2454235846900c202846de801f015a145403582f103160ef40ef81d5031e4c140fb86dd036d062e0568a408143050c0a58ac9029e11ac23480610316055c0be820505e20282102c00d260a07fc0ea90a7003902860a7818b0a06055c03082051592107c00681a1122a117414e80a104de18445fb857b1b8e0864140802483170684030826f00c20814125414b8146052c13f809a8297028c0c580ad02be0184102814b034209bc125c1a1029e2454a26418b8146062c0dacac90846039a0c5c0a300c208140a181a102be09bc4f9417d828605f40308ac9001a0bc40c5417d849606d4006841f02fa06120dac20904be07ec17182750f4e1f6c408828f043e2be4178838b024a393c32481b505b5092e104825f0342045c1de82f1049609e4515869f145d092e08b800d214e06f2102c24b04aa00920c6c0630dd648b20c5c1a1049209bc0c5814f08d658da0c5c209037a429c08b418380660a3c0c1417d887233e40be829c83070b8c019417d8c6235141fe8e0d041105760818ba902fa518c96d87a300021ebc0ae417d82060bc40bd821722de00343ca82190f5a1f5408987df004a0014100869682172b1403c40e78166035405f80e7271639540858061017a06dc0c5820501fd02fe96b80be81cf138407040bf81aa02fc05e81c6817f02cc06a817d087a13641d380bf103a4b1205fc171017e21440c19183004a039c0bd41838f462084962417d89c2018407040d582fa03540c6856b09c2028c56492d70432060c7db81be82fb119427080d51bfa028c085937704323ddc0df40d589c2003456480e0816702cc06a829b08ca03542708239159200343eb817d04310a6e27090290145035627081b1001a2b2405180d50ad6065a06ac00d006606cca569253040d02ce7db80b3034a035496b820681ab02cc21e84e1053601840898e0b0146065c06a81ac8537138401987d701c337f405140b389c208e481480a315921f5c14d80b3038e4ddc070817a8167185427080a3016611740be429b8a9a059c968417d898201e48d090cd0f4605f414d429186960a42159c649051e10fc9fe80a91c9e00f40b78b1a8097040c3ec87db21ee1e6c3ef80010095091621093d2844f2ae46808aba829f09fc059c0610166053c0ef82cb00c22b2415980250b9606dc0668147049e01fc3cf84330f7212ec65c82e5000d053e165806101662b2420f81d5048e10f42668cc505c20e9a09cd03f2476031a059c0cd05de089c09c824500f61e7c85287a7218a0b340dc8035029e06c43b5827b01650bbe030822715920b340dc82e582760122113c22702710b3656482cb05e62b2416586a30566055a09cc2cb0566086456481391972331426981c7040e5704066413985660b2c5648061040604e409d804902ae4d8209cc2b30432080c030813905022b24165813b00c20f4c20f804918b210f42af902b00ae05c427291f08597018416682b305960092166c2b3019a048e09182190597011c96b809a829f031c81f8eab02c209ec6cd81be8247011c04d814f0596048c219832f0242081a165c243008e026c9bb82cd059649a49b68196859b05ec1728206829f011c04d8061006a02f4091843d02e21dac26c8dab0752421c03987b1072615140a7848f02be19ec6d341238502071c0a083bd02450ace0238e5504fe2b24166804d0566026c0c180bd01fd0ace72a827f059a0134564806101b6033400f80ad251e0acc0d695c101fd0b3656480cd04fe007c0568061059a077c177928f0566063c0fb81b685df018413f82cd03be2b24023809b030602f40db42cd8c3a2b22159c035003e)))) (q (q (ReplayFast.packedGroup 6 0x23e9a59154810b05cca7e407dac720b72037c07f207e1e9c3cf827b218a429414f80a880ab13849bb80e0809f37f4010404b80f247d49104035881e00d201dc1752b3100d638f813c80631534169401f80d6044c0ff4005819a00d400f800b262604b413680230846382c00680310362063c1de8243020600ec86b90b5000600140c982310fe21fcc3d6912f060500ee3c992208063033401a90e9015a007c13684231c16002c006834d0062077c1de8243020603cc0df843d0ec60ac41138a63181d00c6066801f020603c421180351c16033401882430176007c005931302b204b4174800d08ba00ec81c837101e604440db403b806a03341a680bb262604b43d987ab2316429408c95650976012a018c5cb019a0d3400f8103006203643d990f7218a1e64855823a8063033401a84231c1609b417493130016056487480ad003e040c011800d08ba013c0f395c10dd6075437f8565006200ec02a404f819a00d400f800b262605642118e0b009e331404081b6809f00d4005931302b2108c70582e9001a03b417281c4809700d400580cd262605642118e0b05d2003422e8cb901da09f40db4035811e0334006800b009601bc1358085084602cc01a807d003e011c069814301a203b402781ad033e09241e08aba811f0334006800b009601bc1358085003e011c0698423016600d40a194bb01a203b402781ad033e092417883c11805013e006804f009a030c09580fe809f02ec00f800d11121eac852933d009e06fa042c0cd001a002c025806f003e011c0698423016600d404280d119110216066869f001a002c025806f00fa002c066808f010a06b2047c0af019a002c0068423010a0134089834d030210e415889dc810b0bc41248ab680df007c0ef80db03c6063a025c0cd00fa007c0238143052e0ef4121804b011e038c5318095010a09040374095803e011c1208a96811f012c0668243003e0ef414b807d008e050c0478085153e16841208af4811f0a5c0238abb0b4209045d2407d8206007a025c0cd003e0ef4025869f2976040c4ef404b819a002c21180b3006a0a5c1de82430096023c03e90f30dfe17cc2fe8a4f0dba0124114407d819a0ef400f800b084602cc01a808f028627e414b82430096011c0068319144e0d6c5ea83a915d219ac18b821d00fa16cc50c85f90ad1023e00f8047052e298c5a8801f052e011c12089d680970b1c51786ff0d3e44741b4400b811e002c0668423013209b400f804b01ce025204cc00b0a2a028c211800d0136023c066809901ce077412b8103077a0a042e582a10fe21fcc85d912f248a08da04cc0e70416077204ac06504020772025c0e700ca0054025408f801600340668423052e09ac70580af0fc6091c04c80950012029c21c959719f22ba400c8a2702da047c1d385d50156023c04f80a10ace011402482bb0106537c1e8409f8c9643ac1878082811f174c2ea8297048e00342f58049014243ac37d82dd211e023a005c10f019a055498984d3098a027c11f80d5018a1e2c2fe86ff0016012437583d3251e076406140c5819a055498984d3098a571406780c481ab38042698155087a05c43b58127075203f2067c49f09a6018c24d86eb07a615e46358381019e2b4a069c1ab01be2be40f182c281574f6439883b10151029e04d811301ce05aa050c0e70391026e06a81ba812701040e0405b828a564a025c04b00b501ee35b819880df2a9c0718aba8037072c153801a80d301ec0ad405b8492493a027c1e3004100d600680cd004205640d181bb2626078c0324021819a007e010804f0146007c0348035022e01ec0c181fb00de016c372812480f71084705406f8042013c0fd82530411016e0378021009e07ec01a8117003e01a410f8af900f6061432481ed00b501ee010819b026607ec01a8117014633e4057820905c6099403d80e90f3e08f40e190a52ac901be010804f03f600d408b806f19f202bc02d406f8146061438e805ba4a60822027c021014600d408b801f00d200340c28439083e382c1048041049e051c03f879f214a1e9c862813903361e943e6821f15f2013c13d909b0ed605840e183e5176a0492027c021014600d408b801f00d200340c28439083e382c1048041049e051c03f879f214a1e9c8628139033622140de85cb043e2be40558bb504b6070a01ac021052e00cc00681bd05020ef400f8069014600d4136809f0fde066a01ac297006600340de80d30411008600f8021159200d40278e5500c2016a027ce55029e1174037801d08324f1472a814f08ba01bc0068219083e013c36b81c72b82081c14e8439051205ea037c147229901aeacb815280af1d8c368404f9caa01840128147029e117402d914c806b00d403080db0486013c6de80ad084206b40a18ff7069a02ec138800d009a0a042e595c112d6361407f404f80c2036c1de805f00c2036c564800d01a60132010c01f009e015c010803500c2053c564800d0136039c20480a51afa029c3d893f900dd016e12782430049015e056806100b6015c012405b80c2016c96b81dc80b702b402b404f809e02b403080db00af2b240068122809f018406d8065028a015c0af805f009e08fc7904057836a019200fc14b0342007c02b842100b6045c1de806b04e62df417d8301066a24540cd830d0612197481587f702ee) (q (ReplayFast.packedGroup 6 0x3410c812b038d000600a800b0002080c001800d05ae0114000800b0006003416b8219019a005410183c1004205c40e385530092515c031871319ae330c254810315a9000e0058001002a080c06682bf042d00060668015000200340a380790f4a1f34001816102e2494c0f483e503d5000e0008021051e424c01392da8003008400580cd045a000c015807926324cb40ae810325b61e8c2bd8181000244bc3d78269010e40e2001c22d0042002c06680030062040c1e08dfd00f2494c02187a50f9a06240c88161093a4efa001c0150042000c0148dfd039100a600180290006025c0364003800600e4022cdc9013500e600184d30872107c1d3801f019a00540b8816f28ae01240398063007217b40419113049e2d8a001c4d30872107c1d3801f045a033400a8297048e00840dc80ab229e4c64a36810325b609a4127845d0af61e9c3d187a50006000461090bf218a1ebc3e6951d1b924f5c81c811b052100a6066800b028605c400a80450ace515c0b080ad00521c4c04c8043049e01641348c42805305c400a80450ace002c066802907820124051824f00c609a460f406d819a050c00a807d1b920124036407d802a002c05080cd00fa02c416940ad837606fc373824f28d502ae0b180c28143151c022839302e20972005c0a104ce02bc00580cd002a02b40598709015502ce0508267015a15fc00583d7015e005403086cd0e3a10e432680fa815b0284133800b019a016c01040a1815e002c00a8245015a07a40e580a12c1502b60058015015e091438480cd054e15fc05686f3056a11941288c3a815b0a9c1288c4881570a9c1eb857f1519029e62582b6814b085c9d7805e8137012404bc1371b92426c21c801509b220c403a90e10c1501ee0068077014901d621e8831035205e484d406d819a08bc03f87a70f4a150c865806d03d2072cb1581ea80db0a9c8824031802a00c40dc406385760b4467c40539736014c3a2874119b5014e66e87471a5d010e03a81ca806331140f44029821a07aa00ac0150aca00a405780ca8053005402186fd0dee00c414b82470052007417381050c92071c15b881d1052014c0bd8c210cee47fc2d1925680a70a5c1238021085e5004993846f0b3234ec59b40298062005402186df005100ae92982ea805303340a384d324a6042c98c81f10af608941078021028e01e43d287cd0f461ebc89787a71022431414b810325b6014c0018001005600a40fc820d20721004176829103ae08fc11a83872a3a5252021c0310042010c324809705ce040c0a091830f4a1f34929806305d637340c44063828200848c187a30f5e40f4897879f020600c49298225044607ac98c92db229e014c14c85830afa00ac0148461041a196440283b70199010e00a856500620a5c1238061004201ec0318041014e0b9c15b828f0916040c413909b00da010c3ce95830b5240d424a805303f2026a053c031002a134c2b2806300f601840109253020605048c1931925b6453c08587a30f4a15ec000845d03e244bc3d787cd2072142c02982ed019a07e40eb8771026e0a4408e95831599018e018802100c64cb492981ee80c700840bd8103006200848b782bd0f2900c600a84d3052e091c01080050c96107c0688cb900ce018c066823f04d211742bd85f1025a0a0c14e805f0872057200ac0310c96192400a82e7014b494c05281ca813f042c0f840978c9619240b880971b920baa018c021006205c42b1810501ba37f403e4031802a00c40e88fb7038d00c604f80310146072c35081f08147003402c93c10f3e1e8c41092a501fe4dc4026405980424284032403180d6027c00a8297048e00c40e5800d02a209a402c807c80630054052800d04d2028c1698031097a05241089318814700540528269052e091c035815100b3016484d816d02de58e416a83cb019a051c051865d29ca5462051c35703fa057c094405984d20a5c1238151001a0a2c14380590b5a43843358357014658e487582dd25ce027415240a382da571a02cc2870516010421c805907f6121405140a5884a02fa04fc0150bba109492980bf03a1025e2ee810524a60b9a03ec1bb022605aa03acc450375005600a8649015e002c066807d0396088c17580bd00ea07aa03ec07d1a3206ea03ec57f01c9016e0b181f0802b02bc0058297048e02940358015013e029c875805b015e221c13384092b4e01f202dc0610a8e158c02d806b052e091c87580ab07ae0c8c35b809700b233e49fa866b0e621dcc36f8305283a06ea04bc3ff012d005603580a50ac6151c057800b052e091c03094a323720a3c8c882b31c9e492416d8337019a0ffc1eb805b0afe31fc65e801506ea0dcc31a405b83d6072c25e805a80d701ac089868303fd02ae030828b07922fb2052c00b014a02bc14b824700c202ac04f80a7015a43ac14582db05b2099c87840a7815e46e400c84090872029a04fc0af007a05b404f93fd15d2102405340ad815e0a5c123806121d60c8c35b807b0ef21b2c05680a327fa528c14782b30012004c16d940f01f102b60848a5a81570a5c123806107fe14dc02080752946006404f8d7d0145029632d86650e164022051c32321d61adc95f40a18dce1b8c060409f807a05b4052409b95be2ac42dc8adc81331b9c21982f723f1025667c816104f60ca2037c24f00dd) (ReplayFast.packedGroup 6 0xc000800f002201049298013036600543d3879f218a429400d40138082000c0098019002e01e43d3879f218a4294001843d000216140d6801b8272033200cc00307c2209c3d4801700f1004e00180770002367c009857b04664c62009c2690c164f2c0eb913105ba0b5404e925f0ac601d2008c0090086000c0158131001e10f4008810b0099004600a87a310421e7c85287a7218a09a497a860b0dbe033400183890f2204e2007c0030022494c00740118026005c001810b0021005e21e8003000204b40a28131241a068a008c64b001210f402680551b9200440324013802e004c1f04017800601dc00088270f5208cc03c4015940e000a009c64b04d210f42bd95712226000c03b80010466033400480790f4e1e7c86290a5049e004c0cf80430782018c6cf80ee8027000c00982cf00dd00460ba841f099a13cc0e6400f8012000c00082eb0366372450381610f4e1e7c86290a505f1002621e800300020a5c0068247001200442af84cd010a46f400581b3026201e498c810b0f4e1e7c2bd81f1218a429400780cd0027000c09c806f059218ca008c07b0005003e21e82cf007658e2004c0090bb2103c007806b052e091c00680030002494c0d98131229e1174008800d003a07d2004c28f001a10f4001807724ae06bc00c8013001215ec887856f21361b3c00a853121de1094a25931880270a3c0358297048e01c400c8285087a06bc39192571832003c006800300ee005c00985751802424c24080150a621094929803703d219dc35a91b30ca20cfc0294009851e01ac14b824700e20064142800d000601dc000801b042a008c0668233045e002403f90930f4e1e7c0b090c5214a002c06381b28047000c03b800103b60cec1198157016d006e00680030002006c0d682630365006e001800d0262494c04f4019887a06bc3919257051e3064038806b052e091c030830b0b5216945e985310a72006433b801b0d1a0ffc03095830961006e0358297048e10f40d78061051e0c2c0388bd30a7214c400d9583096d006e92b80610b520ffa00cc5390a62198489b95830035003e147806b052e091c21e801900760a1417a80a92946018400780150bae009c2d782db2a0a18ec1a08ac70045009e21e8343068a451ca82863b004714e400dc3ff096d005621e83a70a6a06ba007d3fd0026002421e828f29460064006800300ee01842079257221e003c13b9530801f08545af82da8017494c001c0030016003c00a8029015e0004066801b035a050c2e381f30046013404a8dc8804700040d6834d0c92464406181610dca0f04018401b819a02bc01480010036009c67c81970226008c2bf8812804f171c13d95e121ae035a00dc029004e033401c801a804f03340148261015e00043249191230e05840048027005e00b4372857f0bce074c4384029800200840d981f1019a00d40819187004e0142008c0110395008e00081b10c92067a00ac00f0042000c052400f8006003c10b85c7025e0332008c001004240a40d9400f800201a2005c003002a02bc14b824700020044014803d08720104a568ae900320fe46be800b2a6e422401180450842033401a80af0032000469c857f074e0f8425d881d001e10cc8e54045815e00f400080110046040421c8ae90016006414b8247008235f4a9b83f9211252b469c85ad0cbe19ac78e82ff0fee0e9c046808b019a08e490a81e0804752b40578001004500f6014801100d60a5c123803d03da21ac17580432be6578a01ec029002201ac0578297048e000402282eb036607c421f9191230e46e40ca800b007a0c8cad3828d047e170c066834d29263aaa022c02900220114435804d008657cc40e90c8809b01340898180808b004403580af052e091c0008061051e464402291868053004403580af052e091c000806103d600a4169828f2322461c0f68045a372002c01e8323116e2fb2014c0af000252b40148023804603d2014ccf904f6408c07f4011819a00040348011015e000401a8029009a06b42e38251022604cc0c0809515d100a6014801b808609840108195069a006a021c001022900a613080af0002008467c827b008606c40998028808709849a84039826602bc67c827b04c20084014c9e9005100d60008021044606cc0f181f080630e1c40590a521ae500c1098195035900be096822b08420242016c0c302d2067a00dc35f04990046a56806107fe02bc0358297048e07b406682f500020084008801b047205643848e0900b50046a56806107fe01ac14b8247051e02bc21e8019005e461c00882f5232200ec60483230556175c2d7863b2a0a2b9401b91ff227e1ad425740298fa6093200ac015004205ec0168003014e008200ec55f05ea00d424640158006085c000820705ce0a3c00a9423056e208c865801d03a204d4260880f0406158c044401d80060b9c00a82170afe03a41018293019900560008207038e131c00182e7051e426c0b082b70b922072005c30d267d000e14b8005003a003412382d70872000c10180150016107c36b8057198900560668005001a08642e5801503a2071c2198001040e3aac3e2926e802b0a5c00281c70006080c0008207003a003410c8247176a03340fb805e80070014000820700061ccc006800505ae10e4240804f03a2107c266855f03c9002e02781d08007))) (q (ReplayFast.packedGroup 4 0xe0168007002a007400292d70005001e00e800500060084004801d000a000c0a08079003a001c00780130022003410d8016802710e400e8005083e1b5c00f86311061001e00e800d000a00bc21c80070036009a003c01d083e10e414e85d50ba6134c0098247184244fc05c8006805f008400e8005000600269968008805b011c0104007803a00640248006805310e40d3802880572ef437f95568003000415140298002024a013c001007d009600086ea8047000448640078002001a00fc0012979007600080328037000405a4019800204ea00bc00103bd005600081dc802700040ea4011800206da007c001031d002e00083d2801300040b24003804a00060018001002200240d8800d24a606ca004c011052e091c004800d03fe005400781be8013004c004800b03d600569a180028027000c00892530445004630a801f000601dc6228297048e0004007801303d600440d940138006185400f8297048e003c0008015002e004c0d2879f214a1e9c86280410872006a00bd1830005004e30a801f052e091c00780150f4e1e7c44280130866000c21c8297048e00042e581210f72068c25d841f074e174c2ea913f1972067c0248713033a032430d40158c2a007c0018297048e010c007801105a5004e00180118b9604c4047400f887a) (q (ReplayFast.packedGroup 3 0x27ca005c005002500260008cb90031001e01080130002003400c80072b2e10e402e841f0aca004414e8028800f003410c938302f50006000802300160084002800d000e107c2b2802b08ba11a423582df00ce4c142bd860f047e0f8c00482188003002c0038003019a0ef400280210026000400695270aca4af409f877a8017000c06683bd000a0084009800b14c10006002800d083e0004119815710ba002c4fc40078dfe000c00280cd002a00841019635029a01fc3d3918b000e009415440158042033400183bf000a00540098a60802b1bfc0054013808e006a008c40f0339003e02580028013020400140078416) (ReplayFast.packedGroup 2 0x400e80050042000c6fe81d080070084081801d000a003c29f8001803a000400185650031000e0018005000e033412c80090002006455e86a280130014aaa802100060014003800904b20332004c005000e107c004845d00164014286400b8002001400380090bfa140c066800b029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40552 : (runProg 6 (evenMask 217) (s40552,get4 s40552 0) p40552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s40552 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R Z7666 u104 104),(R u1 Z9 1)⟩,⟨Z1001,(R Z4762 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1879 37),Z5431,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2796,(R (R Z6503 u94 94) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z284,Z3821,Z7848,Z284⟩,⟨(R u21 Z1152 21),(R Z4886 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2201 108),(R Z5615 u36 36),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2951 57),Z6774,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4152 u36 36),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1358 u74 74) u94 94),Z5085,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2371,(R Z5780 u36 36),Z2371,Z2371⟩,⟨Z3201,Z6957,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z789 16),Z4548,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1519,Z5221,Z1519,Z1519⟩,⟨(R u52 Z2554 52),Z6066,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3321,Z7368,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7704 u94 94),(R u65 Z64 65)⟩,⟨(R Z1038 u116 116),(R Z4793 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1940 101),Z5459,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2831 u56 56),Z6578,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u71 Z336 71),Z3873,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R Z1222 u8 8),(R Z4911 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2263 108),(R Z5665 u36 36),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6824,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z660,Z4272,Z660,Z660⟩,⟨(R u91 Z1392 91),Z5115,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2395,Z5850,Z2395,Z2395⟩,⟨Z3246,(R Z6991 u94 94),Z3246,Z3246⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u91 Z1580 91),Z5314,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z6094,Z2606,Z2606⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,(R Z7770 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u21 Z1096 21),(R Z4827 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5492,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2857,(R Z6620 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z424 1),(R Z3996 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1239,Z4980,Z1239,Z1239⟩,⟨(R u37 Z2285 37),(R Z5714 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3116 57),Z6855,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4360,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u91 Z1427 91),Z5142,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z5974,Z2432,Z2432⟩,⟨Z3276,Z7028,Z3276,Z3276⟩⟩,⟨⟨Z918,(R Z4696 u56 56),Z918,Z918⟩,⟨(R u16 Z1622 16),Z5345,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6356,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3446,Z7537,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z183,Z3750,(R Z7805 u104 104),Z183⟩,⟨Z1113,(R (R Z4855 u8 8) u56 56),Z1113,Z1113⟩,⟨(R u34 (R u10 Z2126 10) 34),Z5587,(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u121 Z2933 121),Z6717,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4072,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,Z5750,Z2329,Z2329⟩,⟨Z3161,Z6920,Z3161,Z3161⟩⟩,⟨⟨Z724,Z4468,Z724,Z724⟩,⟨Z1503,Z5177,Z1503,Z1503⟩,⟨Z2464,Z6022,Z2464,Z2464⟩,⟨Z3303,(R Z7335 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4741 u8 8) u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z5380 u36 36),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6460,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3519,(R Z7634 u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,Z7677,(R u65 Z19 65)⟩,⟨(R u52 Z1007 52),(R Z4767 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1889 101),Z5438,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,(R Z6514 u94 94),Z2800,Z2800⟩⟩,⟨⟨Z290,Z3835,Z290,Z290⟩,⟨Z1181,(R (R Z4890 u8 8) u56 56),Z1181,Z1181⟩,⟨(R u108 Z2250 108),(R Z5634 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2973 121),(R Z6795 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4176 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),Z5091,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R (R Z5785 u36 36) u56 56),Z2377,Z2377⟩,⟨(R Z3208 u94 94),(R Z6974 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4564 u36 36),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1525,Z5251,Z1525,Z1525⟩,⟨Z2574,(R Z6071 u104 104),Z2574,Z2574⟩,⟨Z3326,(R Z7374 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R (R Z7710 u94 94) u104 104),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),(R Z4797 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1959 37),Z5463,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,Z6590,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3879,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4938,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2267 108),(R Z5669 u36 36),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6830 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4288,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5121,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2404,(R Z5857 u56 56),Z2404,Z2404⟩,⟨Z3258,Z7006,Z3258,Z3258⟩⟩,⟨⟨Z896,Z4640,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5320,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z6238,Z2639,Z2639⟩,⟨Z3380,Z7511,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z149,Z3716,(R Z7775 u104 104),Z149⟩,⟨(R u21 Z1100 21),(R (R Z4834 u8 8) u56 56),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5497,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2894,Z6654,Z2894,Z2894⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4012 u8 8) u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1243,Z4989,Z1243,Z1243⟩,⟨(R u37 Z2296 37),Z5724,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3124 57),(R Z6861 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4412,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1446,Z5147,Z1446,Z1446⟩,⟨Z2437,(R Z5986 u94 94),Z2437,Z2437⟩,⟨(R Z3289 u56 56),Z7035,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z923,(R Z4716 u56 56),Z923,Z923⟩,⟨Z1641,Z5357,Z1641,Z1641⟩,⟨(R u37 Z2714 37),(R Z6369 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3470,(R Z7543 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z187,Z3763,(R Z7810 u104 104),Z187⟩,⟨Z1134,(R (R Z4861 u8 8) u36 36),Z1134,Z1134⟩,⟨(R u108 Z2144 108),Z5596,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),(R Z6723 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4088,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R Z5760 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3178,Z6926,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z731 16),Z4488,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1507,(R Z5183 u56 56),Z1507,Z1507⟩,⟨(R u57 Z2490 57),Z6028,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3307,Z7341,Z3307,Z3307⟩⟩,⟨⟨(R u91 Z967 91),(R Z4746 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1787 u33 33) u36 36),Z5402,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2780,(R Z6464 u104 104),Z2780,Z2780⟩,⟨Z3525,(R Z7640 u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,Z7685,(R u65 Z25 65)⟩,⟨Z1018,(R Z4783 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1894 101),(R Z5444 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z6523 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1193 71),(R (R Z4898 u8 8) u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2255 108),Z5642,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z6801,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z634,Z4212,Z634,Z634⟩,⟨(R u91 Z1383 91),(R Z5098 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,(R Z5798 u56 56),Z2381,Z2381⟩,⟨Z3213,Z6980,Z3213,Z3213⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4580 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1558 27),(R Z5271 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6079,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3342,Z7386,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R Z7721 u94 94),(R u1 Z104 1)⟩,⟨(R u21 Z1053 21),(R (R Z4803 u8 8) u36 36),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1970 37),(R (R Z5469 u36 36) u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2845,Z6598,Z2845,Z2845⟩⟩,⟨⟨(R u71 Z385 71),Z3883,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1231,(R Z4948 u56 56),Z1231,Z1231⟩,⟨(R u108 Z2271 108),(R Z5689 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3075 u44 44),(R Z6836 u94 94),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z673 16),Z4308,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1403 27),Z5127,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z5870 u56 56),Z2418,Z2418⟩,⟨Z3263,(R Z7011 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z906 u2 2),Z4664,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1597 91),(R Z5330 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),Z6258,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3417,(R Z7517 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3735,Z7786,(R (R Z165 u2 2) u36 36)⟩,⟨(R u21 Z1104 21),(R Z4842 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2096 121),Z5507,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2909 u104 104),Z6679,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4028 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1247,Z5003,Z1247,Z1247⟩,⟨(R u101 Z2310 101),(R Z5734 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3138 121),Z6872,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4432 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u21 Z1467 21),(R Z5154 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u16 Z2444 16),(R Z6000 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3293,Z7311,Z3293,Z3293⟩⟩,⟨⟨Z927,Z4732,Z927,Z927⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5369 u56 56),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u101 Z2729 101),Z6378,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3475,Z7554,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z191,Z3810,(R Z7817 u104 104),Z191⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4865 u8 8) u36 36),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2181,Z5601,Z2181,Z2181⟩,⟨(R u121 Z2942 121),Z6729,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4108 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u10 Z1324 10),Z5075,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2356,(R Z5772 u36 36),Z2356,Z2356⟩,⟨Z3182,Z6931,Z3182,Z3182⟩⟩,⟨⟨(R u71 Z765 71),Z4512,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1511,Z5190,Z1511,Z1511⟩,⟨(R u121 Z2519 121),Z6045,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3311,(R Z7347 u94 94),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z979 91),(R Z4752 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,(R Z5413 u56 56),Z1799,Z1799⟩,⟨Z2786,Z6476,Z2786,Z2786⟩,⟨Z3546,Z7655,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7699 u94 94),(R u65 Z32 65)⟩,⟨Z1029,(R Z4788 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z5452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,(R Z6530 u94 94),Z2824,Z2824⟩⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,Z4906,Z1202,Z1202⟩,⟨(R u108 Z2259 108),(R Z5659 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),(R Z6818 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4244,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1388 91),Z5104,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R Z5843 u56 56),Z2389,Z2389⟩,⟨Z3234,(R Z6986 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4596,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1566 27),Z5297,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6089,Z2594,Z2594⟩,⟨Z3355,Z7396,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z7726 u94 94),(R u65 Z117 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4811 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5474,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2853,(R Z6612 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3976 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1235,Z4954,Z1235,Z1235⟩,⟨(R u108 Z2275 108),(R Z5708 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3100 u116 116),Z6850,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u10 Z677 10),Z4328,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1423 91),Z5136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z5955,Z2427,Z2427⟩,⟨Z3268,Z7022,Z3268,Z3268⟩⟩,⟨⟨Z911,(R Z4680 u56 56),Z911,Z911⟩,⟨(R u16 Z1614 16),Z5337,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2656 52),Z6282,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3430,(R Z7531 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z175,Z3743,Z7794,Z175⟩,⟨Z1109,(R (R Z4849 u8 8) u36 36),Z1109,Z1109⟩,⟨(R u121 Z2109 121),(R Z5538 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),Z6704,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4044 u8 8),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1251,(R Z5038 u56 56),Z1251,Z1251⟩,⟨(R u101 Z2317 101),(R Z5739 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3149 121),Z6881,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),Z4448,(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨(R Z1496 u94 94),Z5172,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u16 Z2451 16),Z6017,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3298,Z7317,Z3298,Z3298⟩⟩,⟨⟨Z932,(R Z4736 u8 8),Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5376 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),Z6392,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3493,Z7559,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3816,Z7840,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1147 u94 94),(R Z4882 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2195 u44 44),Z5606,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2946,(R Z6768 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z558 91),Z4124,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1348,Z5081,Z1348,Z1348⟩,⟨Z2365,(R Z5776 u36 36),Z2365,Z2365⟩,⟨Z3192,(R Z6951 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z781 16),Z4532,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1515,Z5209,Z1515,Z1515⟩,⟨Z2537,Z6054,Z2537,Z2537⟩,⟨Z3315,(R Z7362 u104 104),Z3315,Z3315⟩⟩,⟨⟨Z989,(R Z4757 u8 8),Z989,Z989⟩,⟨Z1814,Z5420,Z1814,Z1814⟩,⟨Z2792,Z6490,Z2792,Z2792⟩,⟨Z3564,(R Z7661 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3578,Z7673,(R u1 Z10 1)⟩,⟨(R u52 Z1002 52),(R Z4763 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1880 37),Z5432,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,(R (R Z6504 u94 94) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z285,Z3823,Z7852,Z285⟩,⟨(R u21 Z1163 21),(R Z4887 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z2203 108),(R Z5616 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2952 57),Z6776,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4156,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u27 Z1372 27),Z5086,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2374,(R Z5782 u36 36),Z2374,Z2374⟩,⟨Z3205,Z6958,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z790 16),Z4552,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1520,Z5235,Z1520,Z1520⟩,⟨(R u52 (R u34 Z2555 34) 52),Z6068,(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3322,Z7369,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7706 u94 94) u104 104),(R u65 Z67 65)⟩,⟨(R Z1039 u116 116),(R Z4794 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1941 101),(R Z5460 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2834,Z6580,Z2834,Z2834⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3874,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4915,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2264 108),(R Z5666 u36 36),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6826,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4276 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5116,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2398,Z5851,Z2398,Z2398⟩,⟨Z3251,(R Z7001 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z887,Z4616,Z887,Z887⟩,⟨(R u91 Z1584 91),Z5315,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z6096,Z2632,Z2632⟩,⟨Z3375,Z7507,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R Z7771 u104 104),(R u65 Z129 65)⟩,⟨(R u21 Z1097 21),(R (R Z4828 u8 8) u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5493,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2858,(R Z6622 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),(R Z4000 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1240,(R Z4981 u36 36),Z1240,Z1240⟩,⟨(R u37 Z2287 37),(R Z5716 u36 36),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3117 57),(R Z6857 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4364,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1428 91),(R Z5144 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z5975,Z2433,Z2433⟩,⟨Z3277,Z7029,Z3277,Z3277⟩⟩,⟨⟨Z920,Z4700,Z920,Z920⟩,⟨(R u16 Z1623 16),(R Z5348 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2700,(R Z6358 u94 94),Z2700,Z2700⟩,⟨Z3447,Z7538,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z184,Z3752,(R Z7806 u104 104),Z184⟩,⟨Z1114,(R Z4856 u8 8),Z1114,Z1114⟩,⟨(R u34 Z2134 34),(R Z5588 u36 36),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4076,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5060,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2336,Z5751,Z2336,Z2336⟩,⟨Z3172,(R Z6921 u94 94),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z725 16),Z4472,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1504,Z5178,Z1504,Z1504⟩,⟨(R u108 Z2467 108),Z6023,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3304,Z7337,Z3304,Z3304⟩⟩,⟨⟨(R u27 Z945 27),(R Z4742 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z5381 u36 36),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6461 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3521,(R (R Z7635 u94 94) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,Z7679,(R u65 Z21 65)⟩,⟨(R u52 Z1008 52),(R Z4768 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1890 101),Z5440,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,(R Z6516 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z291,Z3837,Z291,Z291⟩,⟨(R u71 Z1182 71),(R Z4891 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2251 108),Z5635,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2974 121),Z6797,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4180,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1380 91),(R Z5092 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,(R Z5786 u36 36),Z2378,Z2378⟩,⟨(R Z3209 u94 94),Z6976,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4568 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1526,Z5257,Z1526,Z1526⟩,⟨Z2585,(R Z6072 u104 104),Z2585,Z2585⟩,⟨Z3327,(R Z7375 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R (R Z7711 u94 94) u104 104),(R u1 Z91 1)⟩,⟨(R u21 Z1046 21),(R Z4800 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1960 37),(R Z5466 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3880,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1228,Z4939,Z1228,Z1228⟩,⟨(R u108 Z2268 108),(R Z5670 u36 36),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6831 u94 94) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4292,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),(R Z5123 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,(R Z5859 u56 56),Z2406,Z2406⟩,⟨Z3259,Z7007,Z3259,Z3259⟩⟩,⟨⟨Z898,Z4652,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5321,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),Z6246,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3412,(R Z7513 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3718,Z7782,(R (R Z162 u2 2) u8 8)⟩,⟨(R u21 Z1101 21),(R Z4835 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u57 Z2067 57),(R Z5499 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2900,Z6664,Z2900,Z2900⟩⟩,⟨⟨(R u10 Z463 10),(R Z4016 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1244,Z4991,Z1244,Z1244⟩,⟨Z2299,(R Z5728 u56 56),Z2299,Z2299⟩,⟨(R u121 Z3132 121),(R Z6862 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4416,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1447,(R Z5151 u36 36),Z1447,Z1447⟩,⟨Z2438,Z5994,Z2438,Z2438⟩,⟨(R Z3290 u56 56),Z7036,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z924,(R Z4720 u56 56),Z924,Z924⟩,⟨Z1650,(R Z5359 u56 56),Z1650,Z1650⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6370 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3471,(R Z7544 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z188,Z3773,(R Z7811 u104 104),Z188⟩,⟨Z1137,(R (R Z4862 u8 8) u36 36),Z1137,Z1137⟩,⟨(R u108 Z2155 108),(R Z5598 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),Z6725,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4092,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5072,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R Z5767 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3179,Z6927,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z734 16),Z4492,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨(R u57 Z2503 57),Z6037,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3308,Z7342,Z3308,Z3308⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4747 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5404 u56 56),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2781,Z6470,Z2781,Z2781⟩,⟨Z3539,(R Z7641 u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3604,Z7686,(R u65 Z26 65)⟩,⟨Z1021,(R Z4784 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1895 101),Z5447,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R Z6524 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1194 71),(R Z4901 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2256 108),(R Z5648 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),Z6803,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4216 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1384 91),Z5099,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R Z5819 u56 56),Z2382,Z2382⟩,⟨Z3219,Z6981,Z3219,Z3219⟩⟩,⟨⟨Z830,(R Z4584 u36 36),Z830,Z830⟩,⟨(R u27 Z1559 27),(R Z5274 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6080,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3351,Z7389,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3663,(R Z7722 u94 94),(R Z113 u7 7)⟩,⟨(R u21 Z1057 21),(R Z4806 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1972 37),(R Z5470 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,Z6600,Z2847,Z2847⟩⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨Z1232,Z4949,Z1232,Z1232⟩,⟨(R u108 Z2272 108),Z5690,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3090 108),(R Z6837 u94 94),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z674 16),Z4312,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1404 27),(R Z5128 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,(R Z5871 u56 56),Z2420,Z2420⟩,⟨Z3264,(R Z7013 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z908 u2 2),Z4668,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1598 91),Z5331,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z6260,Z2646,Z2646⟩,⟨Z3418,(R Z7519 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3737,Z7788,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1105 21),(R Z4843 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2100 121),Z5508,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6680,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4032 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1248,Z5010,Z1248,Z1248⟩,⟨(R u101 Z2311 101),Z5735,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3142 121),Z6873,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z691,Z4436,Z691,Z691⟩,⟨Z1470,(R Z5155 u36 36),Z1470,Z1470⟩,⟨(R u16 Z2445 16),Z6006,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3294,(R Z7312 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z929,(R Z4733 u8 8),Z929,Z929⟩,⟨(R (R Z1656 u80 80) u94 94),Z5370,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u101 Z2732 101),Z6380,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3488,Z7555,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z192,Z3811,Z7834,Z192⟩,⟨(R Z1144 u85 85),(R (R Z4866 u8 8) u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2188,Z5602,Z2188,Z2188⟩,⟨(R u121 Z2943 121),Z6730,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u10 Z1326 10),Z5076,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨Z2358,(R Z5773 u36 36),Z2358,Z2358⟩,⟨Z3184,Z6947,Z3184,Z3184⟩⟩,⟨⟨(R u71 Z768 71),(R Z4516 u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1512,Z5191,Z1512,Z1512⟩,⟨(R u121 Z2525 121),Z6046,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3312,(R Z7350 u94 94),Z3312,Z3312⟩⟩,⟨⟨(R u91 Z980 91),(R Z4753 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1801,Z5415,Z1801,Z1801⟩,⟨Z2788,Z6482,Z2788,Z2788⟩,⟨Z3547,Z7657,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7700 u94 94),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z4789 u8 8) u36 36),Z1032,Z1032⟩,⟨(R u101 Z1901 101),(R Z5454 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),(R Z6532 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,Z4908,Z1203,Z1203⟩,⟨(R u108 Z2260 108),Z5660,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),Z6820,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,Z4252,Z645,Z645⟩,⟨(R u91 Z1389 91),(R Z5105 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2390,(R Z5847 u56 56),Z2390,Z2390⟩,⟨Z3239,(R Z6987 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u65 Z859 65),Z4600,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),(R Z5309 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2597 52),Z6090,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3357,(R Z7501 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R Z7730 u94 94),(R u65 Z118 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4815 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z5479,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R Z6617 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z3980 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1236,Z4955,Z1236,Z1236⟩,⟨Z2276,(R Z5710 u36 36),Z2276,Z2276⟩,⟨Z3105,Z6851,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z678 10),(R Z4332 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1424 91),(R Z5138 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z5956,Z2429,Z2429⟩,⟨Z3270,Z7024,Z3270,Z3270⟩⟩,⟨⟨Z913,Z4684,Z913,Z913⟩,⟨(R u16 Z1616 16),Z5340,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2662 52),Z6286,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3441,Z7533,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z176,Z3746,Z7795,Z176⟩,⟨Z1110,(R Z4852 u8 8),Z1110,Z1110⟩,⟨Z2112,(R Z5544 u36 36),Z2112,Z2112⟩,⟨(R u121 Z2930 121),Z6705,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z4048 u8 8),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1252,(R Z5043 u56 56),Z1252,Z1252⟩,⟨(R u101 Z2320 101),(R Z5747 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),Z6882,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4456 u56 56),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5174 u56 56),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u16 Z2455 16),Z6018,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3299,Z7318,Z3299,Z3299⟩⟩,⟨⟨Z933,(R Z4738 u8 8),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2748 u85 85),(R Z6450 u94 94),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3495,Z7560,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3817,Z7841,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1148,(R Z4883 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2197 108),Z5607,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),Z6770,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,⟨(R (R Z1354 u74 74) u94 94),Z5082,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2368,(R Z5777 u36 36),Z2368,Z2368⟩,⟨Z3195,Z6953,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z783 16),Z4536,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1516,Z5211,Z1516,Z1516⟩,⟨Z2541,Z6056,Z2541,Z2541⟩,⟨Z3316,Z7364,Z3316,Z3316⟩⟩,⟨⟨(R u52 Z993 52),(R (R Z4758 u8 8) u36 36),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1817,(R Z5421 u36 36),Z1817,Z1817⟩,⟨Z2793,(R Z6498 u94 94),Z2793,Z2793⟩,⟨Z3570,(R Z7662 u104 104),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,Z7675,(R u1 Z15 1)⟩,⟨(R u52 Z1004 52),(R (R Z4764 u8 8) u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1885 37),(R Z5433 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2798,(R Z6510 u94 94),Z2798,Z2798⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R Z1173 u7 7),(R Z4888 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u108 Z2205 108),Z5632,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2953 57),Z6777,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4164,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u27 Z1377 27),Z5089,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2375,(R (R Z5783 u36 36) u56 56),Z2375,Z2375⟩,⟨(R Z3206 u94 94),(R Z6971 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4556 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1521,Z5236,Z1521,Z1521⟩,⟨(R u52 (R u34 Z2557 34) 52),(R Z6069 u104 104),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3323,(R Z7371 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3639,(R (R Z7707 u94 94) u104 104),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1040 u116 116),(R (R Z4795 u8 8) u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5461,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2836,Z6582,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3875,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4918,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2265 108),(R Z5667 u36 36),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6827,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4280,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,(R Z5117 u36 36),Z1394,Z1394⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3252,Z7003,Z3252,Z3252⟩⟩,⟨⟨Z892,Z4620,Z892,Z892⟩,⟨(R u91 Z1585 91),Z5316,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2633,Z6098,Z2633,Z2633⟩,⟨Z3376,Z7509,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R Z7773 u104 104),(R u65 Z130 65)⟩,⟨(R u21 Z1098 21),(R Z4831 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5494,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2887,(R Z6624 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z447 65),(R Z4004 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1241,Z4985,Z1241,Z1241⟩,⟨(R u37 Z2290 37),Z5718,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R Z6858 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4380,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1429 91),Z5145,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,Z5982,Z2434,Z2434⟩,⟨Z3280,Z7030,Z3280,Z3280⟩⟩,⟨⟨Z921,Z4704,Z921,Z921⟩,⟨(R u16 Z1626 16),Z5352,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u37 Z2703 37),(R Z6360 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3449,(R Z7540 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z185,Z3756,(R Z7807 u104 104),Z185⟩,⟨Z1115,(R Z4857 u8 8),Z1115,Z1115⟩,⟨(R u34 (R u10 Z2135 10) 34),Z5591,(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2935 121),(R Z6720 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4080,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5063 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2341,Z5752,Z2341,Z2341⟩,⟨Z3173,Z6923,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z727 16),(R Z4476 u36 36),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1505,(R Z5179 u56 56),Z1505,Z1505⟩,⟨(R u108 Z2473 108),Z6024,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3305,Z7338,Z3305,Z3305⟩⟩,⟨⟨(R u27 Z947 27),(R Z4744 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1765,(R Z5399 u56 56),Z1765,Z1765⟩,⟨(R Z2778 u38 38),(R Z6462 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3522,(R Z7637 u94 94),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,Z7680,(R u65 Z22 65)⟩,⟨(R u52 Z1009 52),(R Z4776 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1891 101),Z5441,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,(R Z6521 u94 94),Z2802,Z2802⟩⟩,⟨⟨Z292,Z3840,Z292,Z292⟩,⟨Z1183,(R Z4892 u8 8),Z1183,Z1183⟩,⟨(R u108 Z2252 108),Z5636,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2975 121),(R Z6798 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4188,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1381 91),Z5095,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R Z5787 u36 36),Z2379,Z2379⟩,⟨(R Z3210 u94 94),Z6977,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4572 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1553,(R Z5264 u56 56),Z1553,Z1553⟩,⟨(R (R Z2588 u98 98) u116 116),Z6077,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3339,(R Z7376 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7718 u94 94),(R u1 Z92 1)⟩,⟨(R u21 Z1047 21),(R Z4801 u8 8),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1961 37),(R Z5467 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2841,Z6594,Z2841,Z2841⟩⟩,⟨⟨(R u71 Z380 71),Z3881,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1229,Z4941,Z1229,Z1229⟩,⟨(R u108 Z2269 108),(R Z5671 u36 36),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6833 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,(R Z4300 u56 56),Z671,Z671⟩,⟨(R u27 Z1400 27),Z5124,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2407,(R Z5863 u56 56),Z2407,Z2407⟩,⟨Z3260,Z7008,Z3260,Z3260⟩⟩,⟨⟨Z901,Z4656,Z901,Z901⟩,⟨(R u91 Z1592 91),(R Z5323 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),Z6248,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3413,(R (R Z7514 u94 94) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3719,Z7784,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1102 21),(R Z4836 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u57 Z2070 57),(R Z5505 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6677,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z465 10),(R Z4020 u8 8),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1245,(R Z4998 u56 56),Z1245,Z1245⟩,⟨(R u101 Z2304 101),Z5732,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3136 121),Z6869,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4424,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u21 Z1455 21),(R Z5152 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2439 16),Z5996,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3291,Z7308,Z3291,Z3291⟩⟩,⟨⟨Z925,Z4724,Z925,Z925⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5363 u36 36),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6371 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3472,(R Z7545 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z189,Z3794,(R Z7815 u104 104),Z189⟩,⟨Z1140,(R (R Z4863 u8 8) u36 36),Z1140,Z1140⟩,⟨(R (R Z2168 u74 74) u98 98),Z5599,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2940 121),Z6726,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4096,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R Z5770 u36 36) u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3180,Z6929,Z3180,Z3180⟩⟩,⟨⟨(R u71 Z761 71),Z4504,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1509,(R Z5187 u56 56),Z1509,Z1509⟩,⟨(R Z2511 u33 33),Z6038,(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3309,(R Z7344 u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z973 91),(R Z4748 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1796,(R Z5408 u56 56),Z1796,Z1796⟩,⟨Z2783,Z6472,Z2783,Z2783⟩,⟨Z3540,(R Z7652 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7687,(R u65 Z27 65)⟩,⟨Z1026,(R Z4786 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z5449,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R Z6525 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z297 u69 69),Z3859,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1196 u85 85),(R Z4902 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2257 108),(R Z5649 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),Z6804,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4220,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1385 91),Z5100,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2387,Z5829,Z2387,Z2387⟩,⟨Z3231,(R Z6983 u94 94),Z3231,Z3231⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4588 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1560 27),(R Z5276 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u98 98),Z6082,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,(R Z7724 u94 94),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4807 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1995 101),(R Z5472 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2849,(R Z6606 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3890,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1233,Z4951,Z1233,Z1233⟩,⟨(R u108 Z2273 108),Z5691,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3094 108),(R Z6838 u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z675 16),Z4320,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1421 91),Z5129,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,Z5953,Z2424,Z2424⟩,⟨Z3265,(R Z7014 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R Z909 u2 2),Z4672,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1606,Z5334,Z1606,Z1606⟩,⟨(R u52 Z2649 52),(R Z6262 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3420,(R Z7520 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z172,Z3739,Z7789,Z172⟩,⟨Z1106,(R (R Z4845 u8 8) u56 56),Z1106,Z1106⟩,⟨(R u121 Z2102 121),Z5510,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6682,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z478 10),(R (R Z4036 u8 8) u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1249,Z5011,Z1249,Z1249⟩,⟨(R u101 Z2313 101),Z5736,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),Z6875,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5156 u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2449,Z6008,Z2449,Z2449⟩,⟨Z3295,Z7314,Z3295,Z3295⟩⟩,⟨⟨Z930,(R Z4734 u8 8),Z930,Z930⟩,⟨(R Z1657 u80 80),Z5372,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2734 101),Z6384,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3489,Z7556,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z193,Z3813,Z7835,Z193⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4867 u8 8) u36 36),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2193 u44 44),(R Z5604 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2944 121),Z6765,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4116,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u10 Z1327 10),Z5077,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2359,(R Z5774 u36 36),Z2359,Z2359⟩,⟨Z3186,(R Z6948 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u71 Z770 71),Z4520,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1513,Z5192,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z6047,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3313,(R Z7351 u94 94),Z3313,Z3313⟩⟩,⟨⟨(R u91 Z982 91),(R Z4755 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z5417,Z1812,Z1812⟩,⟨Z2790,Z6484,Z2790,Z2790⟩,⟨Z3548,Z7658,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R Z7702 u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨Z1036,(R Z4790 u8 8),Z1036,Z1036⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5455,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2829 u56 56),(R Z6570 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u71 Z334 71),Z3866,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1206,Z4909,Z1206,Z1206⟩,⟨(R u108 Z2261 108),Z5661,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2998,(R Z6821 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨(R u91 Z1390 91),Z5112,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R Z5848 u56 56),Z2392,Z2392⟩,⟨Z3240,(R Z6989 u94 94),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z866 65),Z4604,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5312,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2600 52),Z6091,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R Z7731 u94 94),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4822 u8 8) u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5481,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2855,(R Z6618 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z3984 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1237,Z4966,Z1237,Z1237⟩,⟨(R u37 Z2278 37),(R Z5711 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),Z6853,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z679,Z4348,Z679,Z679⟩,⟨(R u91 Z1425 91),Z5139,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z5966,Z2430,Z2430⟩,⟨Z3271,Z7025,Z3271,Z3271⟩⟩,⟨⟨Z914,Z4688,Z914,Z914⟩,⟨(R u16 Z1620 16),Z5341,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z6288,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3443,Z7534,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z178,Z3747,Z7796,Z178⟩,⟨Z1111,(R Z4853 u8 8),Z1111,Z1111⟩,⟨Z2117,(R Z5550 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z6707,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4052,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1253,(R Z5047 u56 56),Z1253,Z1253⟩,⟨(R u101 Z2322 101),(R Z5748 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,Z6883,Z3155,Z3155⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4460,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1501,Z5175,Z1501,Z1501⟩,⟨(R Z2456 u44 44),Z6019,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3301,(R Z7332 u94 94),Z3301,Z3301⟩⟩,⟨⟨Z934,(R Z4739 u8 8),Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5378 u36 36) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R Z6452 u94 94),Z2753,Z2753⟩,⟨Z3496,Z7564,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3818,Z7846,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1149 21),(R Z4884 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2198 108),(R Z5610 u36 36),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2949 57),(R Z6771 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,⟨(R (R Z1356 u74 74) u94 94),Z5083,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2369,(R Z5778 u36 36),Z2369,Z2369⟩,⟨Z3196,Z6954,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z784 16),(R Z4540 u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1517,Z5215,Z1517,Z1517⟩,⟨(R u52 (R u34 Z2544 34) 52),(R Z6058 u94 94),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3317,Z7365,Z3317,Z3317⟩⟩,⟨⟨(R u52 Z996 52),(R Z4759 u8 8),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u108 Z1853 108),Z5424,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2794,(R (R Z6501 u94 94) u104 104),Z2794,Z2794⟩,⟨Z3572,(R Z7664 u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3593,Z7676,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u52 Z1005 52),(R Z4765 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5436,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2799,(R Z6512 u94 94),Z2799,Z2799⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R u71 Z1180 71),(R Z4889 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2222,Z5633,Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z6794,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4168,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1378 91),Z5090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,(R (R Z5784 u36 36) u56 56),Z2376,Z2376⟩,⟨(R Z3207 u94 94),Z6973,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4560 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1524,Z5247,Z1524,Z1524⟩,⟨(R u34 Z2560 34),(R Z6070 u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3325,(R Z7372 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z7709 u94 94) u104 104),Z88⟩,⟨(R Z1041 u116 116),(R Z4796 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1958,Z5462,Z1958,Z1958⟩,⟨Z2837,Z6584,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3876,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4937,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2266 108),(R (R Z5668 u36 36) u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6828,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4284,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5120,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2403,(R Z5853 u56 56),Z2403,Z2403⟩,⟨Z3257,Z7004,Z3257,Z3257⟩⟩,⟨⟨Z894,Z4624,Z894,Z894⟩,⟨(R u91 Z1586 91),(R Z5317 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2636,Z6100,Z2636,Z2636⟩,⟨Z3378,Z7510,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R Z7774 u104 104),Z141⟩,⟨(R u21 Z1099 21),(R Z4832 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5496,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2889,(R Z6626 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,Z4988,Z1242,Z1242⟩,⟨(R u37 Z2291 37),(R Z5721 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3123 57),(R Z6860 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4384 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1430 91),Z5146,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z5984,Z2435,Z2435⟩,⟨Z3283,Z7034,Z3283,Z3283⟩⟩,⟨⟨Z922,(R Z4712 u56 56),Z922,Z922⟩,⟨Z1628,(R Z5353 u36 36),Z1628,Z1628⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6366,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3469,(R Z7541 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z186,Z3762,(R Z7809 u104 104),Z186⟩,⟨Z1133,(R Z4858 u8 8),Z1133,Z1133⟩,⟨(R u34 (R u10 Z2137 10) 34),(R Z5594 u56 56),(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2937 121),Z6722,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z534,(R Z4084 u36 36),Z534,Z534⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5065,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z5757 u36 36) u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3174,(R Z6924 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z728 16),Z4484,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1506,Z5180,Z1506,Z1506⟩,⟨(R (R Z2485 u80 80) u104 104),Z6026,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3306,Z7340,Z3306,Z3306⟩⟩,⟨⟨(R u27 Z954 27),(R Z4745 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1786 u33 33) u36 36),Z5401,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6463 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3524,(R Z7638 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,Z7681,(R u65 Z23 65)⟩,⟨Z1016,(R Z4777 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1892 101),Z5443,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,(R Z6522 u94 94),Z2803,Z2803⟩⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1184 71),(R (R Z4894 u8 8) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u108 Z2254 108),Z5640,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),Z6800,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5096,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R Z5788 u36 36),Z2380,Z2380⟩,⟨Z3211,Z6979,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4576 u36 36) u56 56),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1554 27),(R Z5270 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u116 116),Z6078,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3341,Z7385,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7720 u94 94),(R u1 Z103 1)⟩,⟨(R u21 Z1051 21),(R Z4802 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1969 37),(R Z5468 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2843,Z6596,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z382 71),Z3882,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1230,Z4947,Z1230,Z1230⟩,⟨(R u108 Z2270 108),Z5688,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3052,(R Z6834 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4304,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u27 Z1401 27),Z5125,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,(R Z5869 u56 56),Z2412,Z2412⟩,⟨Z3262,(R Z7010 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R Z904 u2 2),(R Z4660 u56 56),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1596 91),Z5327,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),(R Z6250 u94 94),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3415,(R Z7516 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3722,Z7785,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1103 21),(R Z4838 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2093 121),Z5506,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6678,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4024 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1246,Z5000,Z1246,Z1246⟩,⟨(R u101 Z2307 101),Z5733,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3137 121),Z6871,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4428,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u21 Z1461 21),(R (R Z5153 u36 36) u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2443,(R Z5998 u104 104),Z2443,Z2443⟩,⟨Z3292,(R Z7309 u94 94),Z3292,Z3292⟩⟩,⟨⟨Z926,Z4728,Z926,Z926⟩,⟨(R Z1654 u94 94),Z5366,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6372 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3473,Z7552,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z190,Z3799,(R Z7816 u104 104),Z190⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2170,Z5600,Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z6728,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4100,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u10 Z1319 10),Z5074,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2355 u38 38),(R Z5771 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3181,Z6930,Z3181,Z3181⟩⟩,⟨⟨(R u71 Z764 71),Z4508,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1510,(R Z5188 u56 56),Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z6040,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3310,(R (R Z7345 u94 94) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z977 91),(R Z4751 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1798,(R Z5412 u56 56),Z1798,Z1798⟩,⟨Z2784,Z6474,Z2784,Z2784⟩,⟨Z3545,Z7654,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R (R Z7697 u94 94) u104 104),(R u65 Z31 65)⟩,⟨Z1027,(R Z4787 u8 8),Z1027,Z1027⟩,⟨(R u101 Z1898 101),Z5451,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2817,(R Z6526 u94 94),Z2817,Z2817⟩⟩,⟨⟨(R Z298 u69 69),Z3860,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1201,Z4905,Z1201,Z1201⟩,⟨(R u108 Z2258 108),Z5656,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),Z6805,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4228,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1387 91),Z5101,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R Z5839 u56 56),Z2388,Z2388⟩,⟨Z3233,(R (R Z6984 u94 94) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4592,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1564 27),(R Z5294 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6084,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3353,Z7395,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7725 u94 94),(R u65 Z116 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4809 u8 8) u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z5473,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,(R Z6610 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z406,Z3891,Z406,Z406⟩,⟨Z1234,Z4953,Z1234,Z1234⟩,⟨(R u108 Z2274 108),(R Z5703 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3097 108),(R Z6848 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u10 Z676 10),Z4324,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1422 91),Z5131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2426,Z5954,Z2426,Z2426⟩,⟨Z3267,(R Z7015 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z910,Z4676,Z910,Z910⟩,⟨(R u16 Z1609 16),Z5335,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2651 52),(R Z6264 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3425,(R Z7521 u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z173,Z3742,Z7790,Z173⟩,⟨Z1107,(R Z4847 u8 8),Z1107,Z1107⟩,⟨(R u121 Z2106 121),Z5529,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2915 57),Z6702,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z4040 u8 8),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1250,(R Z5020 u36 36),Z1250,Z1250⟩,⟨(R u101 Z2316 101),Z5737,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),Z6876,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),Z4444,(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5158,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u16 Z2450 16),Z6010,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3297,Z7315,Z3297,Z3297⟩⟩,⟨⟨Z931,(R Z4735 u8 8),Z931,Z931⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5375 u36 36),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u101 Z2738 101),Z6390,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3491,Z7558,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z247,Z3814,Z7836,Z247⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4876 u8 8),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2194 u44 44),Z5605,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),Z6767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,(R Z5078 u36 36),Z1329,Z1329⟩,⟨Z2361,(R (R Z5775 u36 36) u56 56),Z2361,Z2361⟩,⟨Z3187,Z6950,Z3187,Z3187⟩⟩,⟨⟨(R Z773 u80 80),Z4528,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1514,(R Z5198 u36 36),Z1514,Z1514⟩,⟨(R u121 Z2532 121),Z6048,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3314,(R Z7352 u94 94),Z3314,Z3314⟩⟩,⟨⟨Z985,(R Z4756 u8 8),Z985,Z985⟩,⟨Z1813,Z5418,Z1813,Z1813⟩,⟨Z2791,Z6488,Z2791,Z2791⟩,⟨Z3550,Z7659,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7703 u94 94),(R u65 Z62 65)⟩,⟨(R Z1037 u116 116),(R Z4792 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1939 101),Z5457,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2830 u56 56),(R Z6572 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u71 Z335 71),Z3868,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1212,Z4910,Z1212,Z1212⟩,⟨(R u108 Z2262 108),Z5662,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6823,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z648,Z4264,Z648,Z648⟩,⟨(R u91 Z1391 91),Z5113,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,(R Z5849 u56 56),Z2394,Z2394⟩,⟨Z3245,(R Z6990 u94 94),Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),(R Z4608 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),Z5313,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2604 52),Z6092,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3372,(R Z7504 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R Z7732 u94 94),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R Z4826 u8 8),Z1095,Z1095⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5491,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2856,(R Z6619 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z417 1),(R Z3988 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1238,Z4979,Z1238,Z1238⟩,⟨(R u37 Z2284 37),(R (R Z5713 u36 36) u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3112 57),Z6854,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z681,Z4352,Z681,Z681⟩,⟨(R u91 Z1426 91),Z5141,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z5973,Z2431,Z2431⟩,⟨Z3274,Z7026,Z3274,Z3274⟩⟩,⟨⟨Z916,Z4692,Z916,Z916⟩,⟨Z1621,(R Z5342 u36 36),Z1621,Z1621⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6354,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3445,Z7536,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z181,Z3749,(R Z7803 u104 104),Z181⟩,⟨Z1112,(R Z4854 u8 8),Z1112,Z1112⟩,⟨(R u34 Z2122 34),(R Z5583 u56 56),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2932 121),Z6715,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5051 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2325,(R Z5749 u56 56),Z2325,Z2325⟩,⟨Z3158,Z6918,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),Z4464,(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨Z1502,Z5176,Z1502,Z1502⟩,⟨(R u108 Z2462 108),Z6021,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3302,Z7334,Z3302,Z3302⟩⟩,⟨⟨Z935,(R Z4740 u8 8),Z935,Z935⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z5379 u36 36),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6458,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3517,Z7565,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3820,Z7847,(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u21 Z1150 21),(R (R Z4885 u8 8) u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z2200 108),(R Z5611 u36 36),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2950 57),Z6773,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z4148,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R Z1357 u74 74),(R Z5084 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2370,(R (R Z5779 u36 36) u56 56),Z2370,Z2370⟩,⟨Z3198,Z6956,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z787 16),Z4544,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1518,(R Z5218 u56 56),Z1518,Z1518⟩,⟨(R u52 (R u34 Z2553 34) 52),(R Z6060 u94 94),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨(R u52 Z999 52),(R Z4761 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5427 u56 56),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2795,(R (R Z6502 u94 94) u104 104),Z2795,Z2795⟩,⟨Z3574,(R Z7665 u104 104),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40552 ok40552)
