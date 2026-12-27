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
private def s37889 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1008905282241953844) (lf 11745419399) (lf 11745419399)) (node (lf 598085) (lf 96765613596720) (lf 598085) (lf 598085)) (node (lf 9372026984762366017710) (lf 1062939679261327396) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 221203) (lf 136352529252472) (lf 221203) (lf 221203)) (node (lf 35737416622121) (lf 8264979100320919928860) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761491) (lf 639588118269378572) (lf 1761491) (lf 1761491)) (lf 2039993)) (node (node (lf 6241361947) (lf 138551552344108) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 806232303625043980) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 6493974567954688507918) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3227907)) (node (node (lf 106113677910173) (lf 1117015865977405536) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971869) (lf 806234503990509600) (lf 139100905971869) (lf 139100905971869)) (node (lf 16175112393) (lf 84667764604954) (lf 16175112393) (lf 16175112393)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 1026937272937513044) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 1071960072789655603) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 96765613735984) (lf 2007267) (lf 2007267))) (node (node (lf 5704687645) (lf 878288799225069596) (lf 5704687645) (lf 5704687645)) (node (lf 864788446912512144) (lf 9298185919634883772444) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295834777) (lf 8117288045344570212364) (lf 14295834777) (lf 14295834777)) (lf 16846119099)) (node (node (lf 103914654638235) (lf 131954483036212) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 990890333708189708) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088905760) (lf 792711605111881742) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3293453)) (node (node (lf 8265006124671624773784) (lf 1144050657881211000) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 990879885126164512) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 8117306070738196004896) (lf 7449976939) (lf 7449976939)) (lf 3195197))) (node (node (node (lf 86321394720901) (lf 3424633) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 6641530511643681980440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695887) (lf 120952453726259) (lf 1695887) (lf 1695887)) (node (lf 8389566565) (lf 103362683600956) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074917) (lf 1135039058768003112) (lf 4094074917) (lf 4094074917)) (node (lf 8255135771) (lf 8781442889593360089100) (lf 8255135771) (lf 8255135771)) (lf 139105067049149)) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 846754799298174990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 1062927584633421838) (lf 59930162520101) (lf 59930162520101)) (lf 3277083)) (node (node (lf 29140078338083) (lf 963856091828633628) (lf 29140078338083) (lf 29140078338083)) (node (lf 70922862567473) (lf 90164517298212) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930565189677) (lf 87966299488288) (lf 59930565189677) (lf 59930565189677)) (lf 3211591))) (node (node (node (lf 113811198713999) (lf 109964249595915) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524477583) (lf 1080956280014962716) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 1062970470351863900) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 130850474541124) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 7379562419573154644020) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 8707854071681992327180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114718399)) (node (node (lf 10671579287) (lf 1008922877850550356) (lf 10671579287) (lf 10671579287)) (node (lf 68723570745373) (lf 720660610760835098) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 6936714446720102334490) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 1026913085091496068) (lf 963862688898400296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 869299194036617376) (lf 135800692932644) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1957999) (lf 792723699739787300) (lf 1957999) (lf 1957999)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 103366106054716) (lf 876623) (lf 876623)) (node (lf 9372022478413690945710) (lf 8781641061171104284708) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5570256915) (lf 878294296514854936) (lf 5570256915) (lf 5570256915)) (node (lf 1369129474381430824) (lf 9298023790048298139676) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711868629) (lf 639588121490604044) (lf 16711868629) (lf 16711868629)) (lf 8389615675)) (node (node (lf 2214830093) (lf 954870335063883822) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 738667312688955404) (lf 4362543129) (lf 4362543129)) (node (lf 17114521759) (lf 8117288046444081840142) (lf 17114521759) (lf 17114521759)) (lf 3547567)) (node (node (lf 123708011454623) (lf 131956697751652) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671898730652) (lf 806241101060374560) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15369576617) (lf 84670985830426) (lf 15369576617) (lf 15369576617)) (lf 3359031))) (node (node (node (lf 17717329944) (lf 3285391) (lf 17717329944) (lf 17717329944)) (node (lf 15704899746) (lf 1117010364996714582) (lf 15704899746) (lf 15704899746)) (node (lf 15906611405) (lf 16576544836) (lf 15906611405) (lf 15906611405)) (node (lf 2056419) (lf 96765613834288) (lf 2056419) (lf 2056419))) (node (node (lf 1243039680132513810) (lf 878300893853155356) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 8855301943827497287824) (lf 9372080982320913285148) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950489) (lf 6493992581253686394892) (lf 16711950489) (lf 16711950489)) (lf 68727732019293)) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 121508719730843) (lf 121508719730843)) (node (lf 11584834534455804051482) (lf 76974404296716) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304993) (lf 846754799835119630) (lf 15101304993) (lf 15101304993)) (lf 3244303)) (node (node (lf 1335331) (lf 810731505474502680) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1062937480976498720) (lf 17114341567) (lf 17114341567)) (node (lf 8255299691) (lf 6936768493214165762080) (lf 8255299691) (lf 8255299691)) (lf 3350935))) (node (node (node (lf 112159850864772) (lf 3187075) (lf 112159850864772) (lf 112159850864772)) (node (lf 26941189316623) (lf 864774695634173976) (lf 26941189316623) (lf 26941189316623)) (node (lf 184723389923400) (lf 129749620490291) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852564533) (lf 8781713131959281877052) (lf 7852564533) (lf 7852564533))) (node (node (lf 270361) (lf 1116999920575774750) (lf 270361) (lf 270361)) (node (lf 134702859460773) (lf 1026919677798285356) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 8117414146134136815628) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 34636696870927) (lf 1135014321366990912) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026781) (lf 135799216046094) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604257418382426148) (lf 8781641049076476379150) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440927)) (node (node (lf 55528357437477) (lf 131951865495580) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 90165322604580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639370194860933164) (lf 87969520713760) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3162443))) (node (node (node (lf 927837191354318991) (lf 107213659177000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131403519221903) (lf 954848888547016732) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820755) (lf 120958292590684) (lf 6241820755) (lf 6241820755)) (node (lf 974935) (lf 1071986461069115472) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 1135014319756378152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 1080987068756918336) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 1062926486464200716) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841345)) (node (node (lf 12819095695) (lf 1117009268907638868) (lf 12819095695) (lf 12819095695)) (node (lf 95509714830349899919622172) (lf 792718204798894106) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911075) (lf 6936768489915630878746) (lf 16040911075) (lf 16040911075)) (lf 3375401)) (node (node (lf 1368103) (lf 102264245534764) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 96761587064880) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 792723702961012772) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 900825488254632000) (lf 3825541157) (lf 3825541157)) (node (lf 1486246157188972554) (lf 103366106153020) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16175177905) (lf 846773492338098224) (lf 16175177905) (lf 16175177905))) (node (node (lf 945853788618670227) (lf 900827138058944536) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030849705) (lf 9298113862040845713436) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255833) (lf 693631312992616460) (lf 15101255833) (lf 15101255833)) (lf 17114833147)) (node (node (lf 51129505521677) (lf 1135014320159031342) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 846775145632071692) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465285836958) (lf 6936714440123032567822) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3227913)) (node (node (lf 123705863938193) (lf 131956831969382) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592315) (lf 87965494042656) (lf 4362592315) (lf 4362592315)) (node (lf 16711753897) (lf 84670985928730) (lf 16711753897) (lf 16711753897)) (lf 3506487))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 33538393350181) (lf 1117015862554853472) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 129754385449028) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 103359462277180) (lf 1859763) (lf 1859763))) (node (node (lf 2080563219) (lf 963877533110681628) (lf 2080563219) (lf 2080563219)) (node (lf 483379) (lf 8412526032412612132894) (lf 483379) (lf 483379)) (node (lf 1117010369560772760) (lf 8117306059743079727116) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889361469)) (node (node (lf 121508719730829) (lf 131954483085370) (lf 121508719730829) (lf 121508719730829)) (node (lf 11585104751532957909018) (lf 693632411363393550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806307) (lf 8781496933888400261134) (lf 6778806307) (lf 6778806307)) (lf 3178773)) (node (node (lf 1351843) (lf 756690508969213980) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1071944680231256096) (lf 12819226783) (lf 12819226783)) (node (lf 1941739) (lf 8707655924293503942688) (lf 1941739) (lf 1941739)) (lf 3547567))) (node (node (node (lf 1215997190170861578) (lf 3416479) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 61026049777679) (lf 8265042148516679974936) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 130849266335795) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 129749620490308) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 878297596123529256) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296319140) (lf 1144013269854748716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569883) (lf 990868890010025996) (lf 14698569883) (lf 14698569883)) (lf 1139548160517701820)) (node (node (lf 88521357615247) (lf 1008916280780783688) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 135799216144398) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676963) (lf 6493974574551758274586) (lf 15906676963) (lf 15906676963)) (lf 3211553)) (node (node (lf 10773348927599102173218) (lf 756691608480841758) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115557171377) (lf 990882084149420068) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091627) (lf 87969520812064) (lf 139104396091627) (lf 139104396091627)) (lf 3342667))) (node (node (node (lf 97317584773263) (lf 107214867136570) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040583343) (lf 1116978477548273692) (lf 16040583343) (lf 16040583343)) (node (lf 7852433477) (lf 130853897240686) (lf 7852433477) (lf 7852433477)) (node (lf 2023639) (lf 1062970466929311836) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952621714) (lf 107214866432044) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 1117024664016584800) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 6493947546356924235790) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590881)) (node (node (lf 53328528793629) (lf 1026938375871692886) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187741) (lf 135800021352474) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711999717) (lf 8707655920994969059354) (lf 16711999717) (lf 16711999717)) (lf 3522857)) (node (node (lf 3154436131) (lf 123154966773804) (lf 3154436131) (lf 3154436131)) (node (lf 178127595274309) (lf 96762392371248) (lf 178127595274309) (lf 178127595274309)) (node (lf 132507192058031) (lf 8707709969688055742500) (lf 132507192058031) (lf 132507192058031)) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766245) (lf 1117002668415320136) (lf 11342766245) (lf 11342766245)) (node (lf 1925325) (lf 990895284127760444) (lf 1925325) (lf 1925325)) (node (lf 811091) (lf 96762392510512) (lf 811091) (lf 811091))) (node (node (lf 5704491027) (lf 131954482806808) (lf 5704491027) (lf 5704491027)) (node (lf 106114751733905) (lf 9298167905236374257692) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101239497) (lf 6493974566855176880140) (lf 15101239497) (lf 15101239497)) (lf 17114816747)) (node (node (lf 6241624093) (lf 900827139937992756) (lf 6241624093) (lf 6241624093)) (node (lf 16711622837) (lf 98415686582284) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 8707601871202370748430) (lf 70925010313297) (lf 70925010313297)) (lf 3178765)) (node (node (lf 123708011454617) (lf 136355549569144) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 87966299349024) (lf 4228341807) (lf 4228341807)) (node (lf 1117019166727536808) (lf 6493992592248802672672) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3440955))) (node (node (node (lf 147336437276682) (lf 3539315) (lf 147336437276682) (lf 147336437276682)) (node (lf 59927477755949) (lf 1117018061578109028) (lf 59927477755949) (lf 59927477755949)) (node (lf 909391) (lf 8590491699) (lf 909391) (lf 909391)) (node (lf 8389599349) (lf 103362683502652) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 1135014318951071772) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 1080966176425066536) (lf 1532083) (lf 1532083)) (node (lf 6241869907) (lf 792710504794947596) (lf 6241869907) (lf 6241869907)) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615939724) (lf 900827140743299136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16845873339) (lf 806232303759261710) (lf 16845873339) (lf 16845873339)) (node (lf 15369789603) (lf 1062927584633323534) (lf 15369789603) (lf 15369789603)) (lf 3326229)) (node (node (lf 1351717) (lf 837755302262030364) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 1112485875990003748) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925347) (lf 8117414157129253093408) (lf 1925347) (lf 1925347)) (lf 3260741))) (node (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702695) (lf 6862945485923151052828) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 8590590003) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1071977664975962180) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 900827139132686376) (lf 32437673631771) (lf 32437673631771)) (node (lf 974905) (lf 1144019866924613676) (lf 974905) (lf 974905)) (node (lf 68725987057749) (lf 990868890010124300) (lf 68725987057749) (lf 68725987057749)) (lf 70927023825007)) (node (node (lf 105014166282383) (lf 1117002671837872200) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1071934784022142990) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 8117288053041151606810) (lf 15906676901) (lf 15906676901)) (lf 3359011)) (node (node (lf 125906229469349) (lf 1116979578671136798) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 1071946878650048548) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1080994218402152652) (lf 1062937481580478496) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3293521))) (node (node (node (lf 96767761850510) (lf 123158389719136) (lf 96767761850510) (lf 96767761850510)) (node (lf 8781505959783715618958) (lf 7084360458003596869660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184283858) (lf 6051171644292049518604) (lf 134155184283858) (lf 134155184283858)) (lf 1693419988264583224)) (node (node (lf 33537319477275) (lf 123158389325868) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 135802302988339) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 8117261024846317568014) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14167680482238421467200)) (node (node (lf 10625756950164884652056) (lf 1144031966183538774) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021021) (lf 990876586591281178) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175128745) (lf 8117414153830718210074) (lf 16175128745) (lf 16175128745)) (lf 3211569)) (node (node (lf 11745435815) (lf 138548129792044) (lf 11745435815) (lf 11745435815)) (node (lf 179227241136200) (lf 990888681219186736) (lf 179227241136200) (lf 179227241136200)) (node (lf 140203773485287) (lf 1062939679261229092) (lf 140203773485287) (lf 140203773485287)) (lf 3342685))))) (node (node (node (node (node (lf 141839281831946) (lf 3514795) (lf 141839281831946) (lf 141839281831946)) (node (lf 15503581351) (lf 131953476108340) (lf 15503581351) (lf 15503581351)) (node (lf 663625) (lf 98418102894640) (lf 663625) (lf 663625)) (node (lf 8855513644349823500462) (lf 1071946878650286116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 679955) (lf 138551552508028) (lf 679955) (lf 679955)) (node (lf 35737416605737) (lf 8412553052910864777244) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761431) (lf 8117206980551277395980) (lf 1761431) (lf 1761431)) (lf 2056315)) (node (node (lf 33537051025421) (lf 139651063988268) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 1112477078286237708) (lf 3825639465) (lf 3825639465)) (node (lf 17114603735) (lf 6936696425724523053070) (lf 17114603735) (lf 17114603735)) (lf 3252619)) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 864795044787683484) (lf 738678307805233184) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16175112361) (lf 990876586591420442) (lf 16175112361) (lf 16175112361)) (lf 3473717))) (node (node (node (lf 91269532598407) (lf 3260781) (lf 91269532598407) (lf 91269532598407)) (node (lf 12416589993) (lf 1117009265485086804) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 1071960077420576828) (lf 1925315) (lf 1925315)) (node (lf 2007219) (lf 990888681219424304) (lf 2007219) (lf 2007219))) (node (node (lf 1243022086335823890) (lf 878294296783290396) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1080969475564880040) (lf 9371972895929856196636) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711852185) (lf 8707583855704349605900) (lf 16711852185) (lf 16711852185)) (lf 9372081034554964132026)) (node (node (lf 121506840682651) (lf 1116999922052169780) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 1112510063635562508) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088807456) (lf 8117360104038119899150) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3326221)) (node (node (lf 8265006124671624773776) (lf 1144052856904466556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 990890335050367008) (lf 12953575611) (lf 12953575611)) (node (lf 7315742819) (lf 8707601881097975398432) (lf 7315742819) (lf 7315742819)) (lf 3277117))) (node (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 59927477723149) (lf 7379400274593406222360) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 120958292295760) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 8707854098070271393852) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1144046258022760488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810651) (lf 792710508821479436) (lf 1810651) (lf 1810651)) (lf 139104664527069)) (node (node (lf 18144022421519) (lf 1035935129564659776) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 846775145766289422) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 1071934784022380558) (lf 64328745918533) (lf 64328745918533)) (lf 3326235)) (node (node (lf 55528357404707) (lf 1008892088102420508) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862567457) (lf 98417297096740) (lf 70922862567457) (lf 70922862567457)) (node (lf 68726792478765) (lf 990879885126303776) (lf 68726792478765) (lf 68726792478765)) (lf 3227975))) (node (node (node (lf 783713206245908614) (lf 107212585435160) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221927) (lf 9297915703657241051164) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 1112518865097424988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 1062970465587003472) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 8265006135112823734324) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1148555360443678910)) (node (node (lf 105014032031887) (lf 1026937276360065108) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 738675004706947098) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449927779) (lf 738675005847797786) (lf 7449927779) (lf 7449927779)) (lf 3227941)) (node (node (lf 8412526037914533249156) (lf 1008898685172187176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869298094524989600) (lf 846773490995847216) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030076833839) (lf 8117360116132747804708) (lf 61030076833839) (lf 61030076833839)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1026922979286351930) (lf 2751782949) (lf 2751782949)) (node (lf 647179) (lf 103362079522876) (lf 647179) (lf 647179)) (node (lf 16175194349) (lf 990882086565675044) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403111059) (lf 107212584615960) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381414440) (lf 1080973872201269276) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150809) (lf 5903651734897633214476) (lf 14430150809) (lf 14430150809)) (lf 8523833435)) (node (node (lf 4093911069) (lf 1026927929101942830) (lf 4093911069) (lf 4093911069)) (node (lf 8120705081) (lf 792710503654096908) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465285902542) (lf 8707583856803861233678) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3383707)) (node (node (lf 88521223381137) (lf 1117018065000661092) (lf 88521223381137) (lf 88521223381137)) (node (lf 1135011022429913244) (lf 846764694902824992) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16712081609) (lf 990876586591518746) (lf 16712081609) (lf 16712081609)) (lf 3408183))) (node (node (node (lf 17717329960) (lf 3309935) (lf 17717329960) (lf 17717329960)) (node (lf 15704998062) (lf 1135024763506229334) (lf 15704998062) (lf 15704998062)) (node (lf 14832738445) (lf 120952453627955) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 8707854091473201627184) (lf 2056403) (lf 2056403))) (node (node (lf 1243039680132513816) (lf 878304192388087836) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1080969475564830864) (lf 8412471989217083588638) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16711753881) (lf 6936714439023520940044) (lf 16711753881) (lf 16711753881)) (lf 70926889558125)) (node (node (lf 103914654638221) (lf 900827140340645946) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751533025091634) (lf 98415686975500) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1843361) (lf 846754800640425998) (lf 1843361) (lf 1843361)) (lf 3260687)) (node (node (lf 6644080675) (lf 837753103238774808) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 1112518861070893088) (lf 12819325103) (lf 12819325103)) (node (lf 16040960235) (lf 792721499911225376) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 112160656195725) (lf 3219847) (lf 112160656195725) (lf 112160656195725)) (node (lf 34637904994319) (lf 1026904284635430936) (lf 34637904994319) (lf 34637904994319)) (node (lf 184724396580942) (lf 129754385449040) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980582645) (lf 1062952874743267388) (lf 16980582645) (lf 16980582645))) (node (node (lf 466969) (lf 1135014319085289502) (lf 466969) (lf 466969)) (node (lf 846777897163571364) (lf 1035926877187244076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794259) (lf 8707709956493916209164) (lf 1794259) (lf 1794259)) (lf 1139548161054703836)) (node (node (lf 10551816850933027127318) (lf 1144021520621748288) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723839311931) (lf 78070694699022) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134568224772871192612) (lf 8781713106670514438158) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490079)) (node (node (lf 55528894308389) (lf 1116978479159509020) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 98417297195044) (lf 106115691421873) (lf 106115691421873)) (node (lf 1639378441399517228) (lf 990879885126402080) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195211))) (node (node (node (lf 927837191354310790) (lf 13087408172) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 1008892084880769052) (lf 11745419407) (lf 11745419407)) (node (lf 5704933445) (lf 135804451029084) (lf 5704933445) (lf 5704933445)) (node (lf 2040055) (lf 129750962896976) (lf 2040055) (lf 2040055))) (node (node (lf 981871590655615122) (lf 1144021519011135528) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564851) (lf 1117024661869101120) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 1071933685718958092) (lf 121510733455517) (lf 121510733455517)) (lf 70927023808609)) (node (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714816837451367415836) (lf 846775146571595802) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911015) (lf 792718201376342042) (lf 16040911015) (lf 16040911015)) (lf 3408169)) (node (node (lf 2751782947) (lf 105562780467244) (lf 2751782947) (lf 2751782947)) (node (lf 178126521434181) (lf 98418102403120) (lf 178126521434181) (lf 178126521434181)) (node (lf 13503584176538449985582) (lf 846766894463025188) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 131954281414720) (lf 3825606697) (lf 3825606697)) (node (lf 1695949) (lf 103362079621180) (lf 1695949) (lf 1695949)) (node (lf 132507124990128) (lf 8117414165925346115632) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1946361875) (lf 954870333587488792) (lf 1946361875) (lf 1946361875)) (node (lf 106114751783057) (lf 9150548916650155622428) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868617) (lf 693631313797922828) (lf 16711868617) (lf 16711868617)) (lf 16980599019)) (node (node (lf 51131384602653) (lf 1144021519413788718) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 98415686483980) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465017401502) (lf 738668408778031118) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3260681)) (node (node (lf 123708011454621) (lf 1117019164512288870) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 98417028661280) (lf 4362592303) (lf 4362592303)) (node (lf 1117024664420122824) (lf 8707854079378573721626) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3522871))) (node (node (node (lf 122891) (lf 3424627) (lf 122891) (lf 122891)) (node (lf 26941055082509) (lf 1135030261064368224) (lf 26941055082509) (lf 26941055082509)) (node (lf 663631) (lf 129750358917188) (lf 663631) (lf 663631)) (node (lf 1728691) (lf 990895278289092668) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 810740295393443880) (lf 417827) (lf 417827)) (node (lf 1117015867253129368) (lf 8781388846397831544844) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 68727329366109)) (node (node (lf 846764701413228684) (lf 1116999922454822970) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819341499) (lf 806229005224329230) (lf 12819341499) (lf 12819341499)) (node (lf 7181492323) (lf 846754803861651470) (lf 7181492323) (lf 7181492323)) (lf 3195157)) (node (node (lf 15235063971) (lf 85771571003420) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 87969520574496) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 792721503937757216) (lf 16040943843) (lf 16040943843)) (lf 3178821))) (node (node (node (lf 1216014782356905994) (lf 3441021) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 61027123585039) (lf 6641539521041959993372) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107603027) (lf 130853897093200) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 130849266335812) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165808427158) (lf 878300894658461736) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098981675319574692) (lf 1008911876090232876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846119067) (lf 1062926485121695756) (lf 16846119067) (lf 16846119067)) (lf 9335178535360133824700)) (node (node (lf 10805829787) (lf 1026930679290298440) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860077) (lf 990869989521514510) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789605) (lf 6936696432321592819738) (lf 15369789605) (lf 15369789605)) (lf 3244321)) (node (node (lf 10773348927599370608674) (lf 86871082631198) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115557171361) (lf 990890335318802468) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091621) (lf 8707854082677108604960) (lf 139104396091621) (lf 139104396091621)) (lf 3178833))) (node (node (node (lf 97317584773261) (lf 107215269789760) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040452239) (lf 1134992876326191132) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879364) (lf 130850474614894) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 1071977666184069212) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 107215269134380) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 1144046261780856928) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 6936669404126758780942) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590849)) (node (node (lf 35736342749209) (lf 131955758227542) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 84667764465690) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023721) (lf 792718205402873882) (lf 15504023721) (lf 15504023721)) (lf 3391789)) (node (node (lf 6912532515) (lf 125353990062124) (lf 6912532515) (lf 6912532515)) (node (lf 6912925769) (lf 98418102501424) (lf 6912925769) (lf 6912925769)) (node (lf 140203907735759) (lf 846766898489557028) (lf 140203907735759) (lf 140203907735759)) (lf 3178845)))) (node (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 1135017066924834888) (lf 11879653543) (lf 11879653543)) (node (lf 1695939) (lf 1112510066856788028) (lf 1695939) (lf 1695939)) (node (lf 111830139851395718072385586) (lf 990888681219326000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3557007385) (lf 1116999920173121560) (lf 3557007385) (lf 3557007385)) (node (lf 132504104607913) (lf 8486529180390187106332) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950549) (lf 6936696424625011425292) (lf 16711950549) (lf 16711950549)) (lf 17114816731)) (node (node (lf 51131384569869) (lf 954870335466537012) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 76973800554508) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 738668412804562958) (lf 53332555735073) (lf 53332555735073)) (lf 3195149)) (node (node (lf 123708011454609) (lf 138554572824700) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341791) (lf 98417028759584) (lf 4228341791) (lf 4228341791)) (node (lf 1117024664419893416) (lf 6936714450018637217824) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3506491))) (node (node (node (lf 147337511018506) (lf 3252619) (lf 147337511018506) (lf 147337511018506)) (node (lf 59926672416781) (lf 1135032460087623780) (lf 59926672416781) (lf 59926672416781)) (node (lf 647183) (lf 12013535300) (lf 647183) (lf 647183)) (node (lf 8121131109) (lf 990895278289190972) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 1144021518205829148) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 1080969474959999016) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 792710505600253964) (lf 8255152219) (lf 8255152219)) (lf 114852565098911132447113276)) (node (node (lf 990895282853224588) (lf 954870336271843392) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001394393243) (lf 1112477078420455438) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 1071934784022282254) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162395)) (node (node (lf 24741763391523) (lf 864776900026302492) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738356260897) (lf 846766893926080548) (lf 35738356260897) (lf 35738356260897)) (node (lf 2056427) (lf 8707709967489032486944) (lf 2056427) (lf 2056427)) (lf 3293509))) (node (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819243183) (lf 7822176177757792567324) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 12013535312) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 120954869743684) (lf 16443547829) (lf 16443547829))) (node (node (lf 85231410240267290920763402) (lf 954870334661230632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417831) (lf 1008922871206674476) (lf 417831) (lf 417831)) (node (lf 53332555767837) (lf 1062926485121794060) (lf 53332555767837) (lf 53332555767837)) (lf 115457138711704186634747966)) (node (node (lf 10805829775) (lf 1135017070347386952) (lf 10805829775) (lf 10805829775)) (node (lf 68723839311901) (lf 1112519959374577678) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 8707583863400931000346) (lf 16443547813) (lf 16443547813)) (lf 3391779)) (node (node (lf 125906229436549) (lf 1134993977180651550) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 1071955128611618852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1135039063399416012) (lf 1071944680835235872) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3342673))) (node (node (node (lf 96767761850508) (lf 125357412974692) (lf 96767761850508) (lf 96767761850508)) (node (lf 1450033) (lf 8412526031313100505116) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (lf 1693423836756623416)) (node (node (lf 51129505521691) (lf 125357412614188) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 103366106472508) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344028) (lf 8707556835206096961550) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14167680482238421270592)) (node (node (lf 10625756967207516225564) (lf 1026943873429831776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 1071941381091909658) (lf 106115557138589) (lf 106115557138589)) (node (lf 16711999689) (lf 8707709964190497603610) (lf 16711999689) (lf 16711999689)) (lf 3260721)) (node (node (lf 15503532199) (lf 810743600102408238) (lf 15503532199) (lf 15503532199)) (node (lf 179227241136206) (lf 990890336124108848) (lf 179227241136206) (lf 179227241136206)) (node (lf 140203773485231) (lf 1071946878650187812) (lf 140203773485231) (lf 140203773485231)) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1135006071808557108) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 96765614153776) (lf 5436416069) (lf 5436416069)) (node (lf 9372026984762365821102) (lf 90168544067620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 139651064135806) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879528) (lf 9150422815860589019164) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255893) (lf 8707502790911056789516) (lf 15101255893) (lf 15101255893)) (lf 8523849851)) (node (node (lf 51129237069837) (lf 878307492130979886) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639541) (lf 738667308125552652) (lf 8120639541) (lf 8120639541)) (node (lf 17114603679) (lf 720654010268516366) (lf 17114603679) (lf 17114603679)) (lf 3260675)) (node (node (lf 106113677910161) (lf 1144037463741677664) (lf 106113677910161) (lf 106113677910161)) (node (lf 1135012671898730676) (lf 1112479278651703328) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16711983305) (lf 1062934181703090202) (lf 16711983305) (lf 16711983305)) (lf 3506485))) (node (node (node (lf 4899282969) (lf 3309933) (lf 4899282969) (lf 4899282969)) (node (lf 828759099802173604) (lf 1135023663994601556) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 12013142084) (lf 1925339) (lf 1925339)) (node (lf 2056439) (lf 1062946276331094064) (lf 2056439) (lf 2056439))) (node (node (lf 1243039678521868306) (lf 85764859985931) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1080961229026295952) (lf 1135039057962696732) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711950537) (lf 8781370831999322030092) (lf 16711950537) (lf 16711950537)) (lf 2072701)) (node (node (lf 103914386186381) (lf 1135014320561684532) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 1062947927746248716) (lf 1531963) (lf 1531963)) (node (lf 12987084341976316379168) (lf 8707655914397899292686) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3162383)) (node (node (lf 8265006124671624741008) (lf 702645114417414168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 1062937480237834272) (lf 12953575599) (lf 12953575599)) (node (lf 8255283307) (lf 8781388857392947822624) (lf 8255283307) (lf 8255283307)) (lf 3309885))) (node (node (node (lf 85771571798148) (lf 3473785) (lf 85771571798148) (lf 85771571798148)) (node (lf 11068532865974057410596) (lf 7379409281792660979736) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1513262256791076936) (lf 120954265763920) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566517) (lf 8781641074365243818044) (lf 8389566517) (lf 8389566517))) (node (node (lf 204823) (lf 1008913529518686238) (lf 204823) (lf 204823)) (node (lf 103916265447589) (lf 810743593928343596) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 846753700323491852) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 34636831121423) (lf 131954483134528) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026805) (lf 1112492471583473678) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162274341) (lf 78073916162062) (lf 59930162274341) (lf 59930162274341)) (lf 3490077)) (node (node (lf 55528894275619) (lf 1026906486611935260) (lf 55528894275619) (lf 55528894275619)) (node (lf 70922862469153) (lf 90167939989540) (lf 70922862469153) (lf 70922862469153)) (node (lf 68726792429613) (lf 1062937480237973536) (lf 68726792429613) (lf 68726792429613)) (lf 3293511))) (node (node (node (lf 927828394321764486) (lf 107212853870620) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015240155279) (lf 810733698323677212) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 1071977664975962163) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 1071977664975962192) (lf 1040503) (lf 1040503))) (node (node (lf 102814874558611) (lf 131954482937896) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 8265006138411358617658) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 990868892426141708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841401)) (node (node (lf 10671579279) (lf 1035944475614822484) (lf 10671579279) (lf 10671579279)) (node (lf 95509714830349899919687724) (lf 792718200235491354) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449927719) (lf 738675006653104154) (lf 7449927719) (lf 7449927719)) (lf 3260709)) (node (node (lf 1026919682161262724) (lf 1134999474738790440) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 846775148047990832) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 8707655926492527198244) (lf 69826438291503) (lf 69826438291503)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1116994971833925690) (lf 3288670247) (lf 3288670247)) (node (lf 876635) (lf 135802303053884) (lf 876635) (lf 876635)) (node (lf 132507192107185) (lf 8781713118765142343716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 878300893584719896) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 8265096193911231774748) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255881) (lf 6051225687487578062860) (lf 15101255881) (lf 15101255881)) (lf 8523833403)) (node (node (lf 6241394717) (lf 131954482987054) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 806241099718197260) (lf 3825541145) (lf 3825541145)) (node (lf 1008926177661403294) (lf 8781370833098833657870) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3178761)) (node (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 1135012671898681500) (lf 846775146974248992) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16712081577) (lf 1062934181703188506) (lf 16712081577) (lf 16712081577)) (lf 3424567))) (node (node (node (lf 145140367032344) (lf 3482023) (lf 145140367032344) (lf 145140367032344)) (node (lf 15704998050) (lf 1026943870007279712) (lf 15704998050) (lf 15704998050)) (node (lf 15906480269) (lf 120954265763908) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 8781641067768174051376) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 878307490923020316) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 1080956280149180446) (lf 1466419) (lf 1466419)) (node (lf 1008923978503880856) (lf 738667309266403340) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889492573)) (node (node (lf 121506840682637) (lf 954870335869190202) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 76974404853772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 8117414147233648443406) (lf 15101304993) (lf 15101304993)) (lf 3293455)) (node (node (lf 10699552943005363372067) (lf 1008889889079164952) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325087) (lf 1071944679626792992) (lf 12819325087) (lf 12819325087)) (node (lf 15906726115) (lf 792721500716531744) (lf 15906726115) (lf 15906726115)) (lf 3440961))) (node (node (node (lf 112160656171140) (lf 3375485) (lf 112160656171140) (lf 112160656171140)) (node (lf 61027123601455) (lf 1134990677302935576) (lf 61027123601455) (lf 61027123601455)) (node (lf 184724396580936) (lf 129750358917200) (lf 184724396580936) (lf 184724396580936)) (node (lf 16712114405) (lf 1071960073998024764) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 1144021518340046878) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 131953475354668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056411) (lf 846753704350023692) (lf 2056411) (lf 2056411)) (lf 1139548161054703804)) (node (node (lf 10551816850933027094542) (lf 954873085252239432) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 33539064504365) (lf 98415820800014) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604253569890156580) (lf 1062927585975828494) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522847)) (node (node (lf 55528894341157) (lf 1134992877669023772) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 90167940087844) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788191944845590572) (lf 1062937480238071840) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244363))) (node (node (node (lf 88520417992845) (lf 107214061830190) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040452263) (lf 1026906483658686492) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045637) (lf 1071986465699643500) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089207) (lf 130850474541136) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952629915) (lf 107214061027372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466535) (lf 1135039060378615872) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 5903651735997144842254) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808577)) (node (node (lf 1318945) (lf 1144030866671910996) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 1112492472388780058) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1108016365720846502) (lf 792718202181648410) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424553)) (node (node (lf 3154452519) (lf 109960827043884) (lf 3154452519) (lf 3154452519)) (node (lf 178127595176005) (lf 96765009756208) (lf 178127595176005) (lf 178127595176005)) (node (lf 140203907735787) (lf 846766895268331556) (lf 140203907735787) (lf 140203907735787)) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 1008916277358231624) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 135802303152188) (lf 1679555) (lf 1679555)) (node (lf 958563) (lf 8707709976285125509168) (lf 958563) (lf 958563))) (node (node (lf 5704458259) (lf 1008913529116033048) (lf 5704458259) (lf 5704458259)) (node (lf 132504104607919) (lf 8412724189696705167388) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430052505) (lf 8117261023746805940236) (lf 14430052505) (lf 14430052505)) (lf 16980599003)) (node (node (lf 4093878285) (lf 878304193998700596) (lf 4093878285) (lf 4093878285)) (node (lf 12416622761) (lf 135799081828364) (lf 12416622761) (lf 12416622761)) (node (lf 1144034166482518174) (lf 738668409583337486) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3293449)) (node (node (lf 106113677861009) (lf 1135033563021803622) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 87968916733984) (lf 4362592287) (lf 4362592287)) (node (lf 1117024664420122792) (lf 8781641055673546145818) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359035))) (node (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 1144037460319125600) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 135805524607044) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1062952873400762428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 131954482839580) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 954855485616783400) (lf 417811) (lf 417811)) (node (lf 1117015867118911640) (lf 738667313292935180) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68726792364093)) (node (node (lf 990879889489084556) (lf 1135014320964337722) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105016045559963) (lf 1112473779885522958) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913024035) (lf 78070694838286) (lf 6913024035) (lf 6913024035)) (lf 3227925)) (node (node (lf 1368227) (lf 783712106733486108) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 792723697793630244) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 846764695439769632) (lf 16846282987) (lf 16846282987)) (lf 3195205))) (node (node (node (lf 1216014783430647818) (lf 3539325) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 11142328850567662002214) (lf 9150296715071022415900) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107619411) (lf 130849870561360) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 8590590020) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 878304193193394216) (lf 1269787) (lf 1269787)) (node (lf 466995) (lf 131954280759340) (lf 466995) (lf 466995)) (node (lf 1810525) (lf 1071933684510654476) (lf 1810525) (lf 1810525)) (lf 1139544861982818492)) (node (node (lf 88521357582479) (lf 1035937878545055816) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 1062947927880466446) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681061) (lf 720660607338283034) (lf 130307497681061) (lf 130307497681061)) (lf 3277089)) (node (node (lf 10773348927599370633253) (lf 1008893187614048286) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115557105825) (lf 1112510065246175268) (lf 106115557105825) (lf 106115557105825)) (node (lf 9298240007368016167116) (lf 8781641058972081029152) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211601))) (node (node (node (lf 87970662170764) (lf 109964250185800) (lf 87970662170764) (lf 87970662170764)) (node (lf 131403384938639) (lf 1144000075715149852) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 5682236762817187397644) (lf 14832804051) (lf 14832804051)) (lf 1693423836756623476)) (node (node (lf 2214830107) (lf 109964249595948) (lf 2214830107) (lf 2214830107)) (node (lf 2023615) (lf 1144050660901109880) (lf 2023615) (lf 2023615)) (node (lf 139103053652125) (lf 693632412504244238) (lf 139103053652125) (lf 139103053652125)) (lf 70926889394241)) (node (node (lf 53330676293657) (lf 1117010368419266646) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399665309) (lf 98416626106394) (lf 103916399665309) (lf 103916399665309)) (node (lf 16712081639) (lf 846761396904886298) (lf 16712081639) (lf 16712081639)) (lf 3440943)) (node (node (lf 6912598055) (lf 16107307052) (lf 6912598055) (lf 6912598055)) (node (lf 179226167328840) (lf 96765009854512) (lf 179226167328840) (lf 179226167328840)) (node (lf 140203907735727) (lf 90165322743844) (lf 140203907735727) (lf 140203907735727)) (lf 3195229)))) (node (node (node (node (lf 11007000709) (lf 3178861) (lf 11007000709) (lf 11007000709)) (node (lf 101716705222821) (lf 1144024266179592264) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 1062952873400696883) (lf 1794255) (lf 1794255)) (node (lf 2023669) (lf 1062946276330995760) (lf 2023669) (lf 2023669))) (node (node (lf 5704491033) (lf 1135014318682636312) (lf 5704491033) (lf 5704491033)) (node (lf 132503030800529) (lf 1080989265364287516) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101239449) (lf 720652910756888588) (lf 15101239449) (lf 15101239449)) (lf 17114816699)) (node (node (lf 85837127663781805736280076) (lf 1008913530995081268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526425) (lf 135799081926668) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 6936768483318561112078) (lf 70925010313249) (lf 70925010313249)) (lf 3244301)) (node (node (lf 7084274890716363292816) (lf 139654084452478) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341883) (lf 87968916832288) (lf 8523341883) (lf 8523341883)) (node (lf 1117024664285675688) (lf 738678304382681120) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3522875))) (node (node (node (lf 1206988891270258698) (lf 3375481) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538124849165) (lf 1135043455203901560) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 8590909508) (lf 7449731087) (lf 7449731087)) (node (lf 8121131093) (lf 1062952873400860732) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 1080987067146305576) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 8117360102938608271372) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 806234502782550030) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 78073916063758) (lf 1876069) (lf 1876069)) (lf 3195163)) (node (node (lf 29139809902627) (lf 900805697045331996) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222010417) (lf 846775147242684452) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941613) (lf 8781496943784004911136) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 96217938927759) (lf 3211649) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702671) (lf 8264898035527627112476) (lf 11879702671) (lf 11879702671)) (node (lf 14295916691) (lf 8590909520) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1071986461069115460) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 963877533915988008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 974887) (lf 1135023662652096556) (lf 974887) (lf 974887)) (node (lf 68725987057693) (lf 1071933684510752780) (lf 68725987057693) (lf 68725987057693)) (lf 14093889002893577470014)) (node (node (lf 12819112095) (lf 1144024269602144328) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810925) (lf 720660606197432346) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 8781370839695903424538) (lf 134706081079461) (lf 134706081079461)) (lf 3457315)) (node (node (lf 810740302977712260) (lf 92368640770088) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 869299194305118368) (lf 1071946879254511652) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135037413930598604) (lf 6936768495413189017636) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195219))) (node (node (node (lf 1204243) (lf 126456924602470) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 1080962877084827676) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839151127) (lf 6936615359831718608908) (lf 5839151127) (lf 5839151127)) (lf 2040053)) (node (node (lf 1946378253) (lf 16107724844) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361316282518) (lf 135804450734131) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 8781343811501069385742) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3162371)) (node (node (lf 10625756967207516209176) (lf 1035951072684589152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 84670985691162) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711999657) (lf 8781496940485470027802) (lf 16711999657) (lf 16711999657)) (lf 3309873)) (node (node (lf 11745419427) (lf 864790094165835828) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 990888683031461936) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 90168543969316) (lf 140203773452463) (lf 140203773452463)) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 864793392700719162) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 135801498239024) (lf 745551) (lf 745551)) (node (lf 9372026984762097385646) (lf 8707854084876131860516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570224147) (lf 878287699444989976) (lf 5570224147) (lf 5570224147)) (node (lf 1369129474381430828) (lf 9297996768450533867548) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150857) (lf 8781289767206029213708) (lf 14430150857) (lf 14430150857)) (lf 8389615707)) (node (node (lf 51131384569883) (lf 900827139535339566) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 806234502648332300) (lf 4362543145) (lf 4362543145)) (node (lf 17114554583) (lf 720654011073822734) (lf 17114554583) (lf 17114554583)) (lf 3326211)) (node (node (lf 123705863954577) (lf 1035953271707844708) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 792721498770374688) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16711983273) (lf 1071941381092048922) (lf 16711983273) (lf 16711983273)) (lf 3522869))) (node (node (node (lf 17717067800) (lf 3342701) (lf 17717067800) (lf 17717067800)) (node (lf 12483674274) (lf 1008923973939626070) (lf 12483674274) (lf 12483674274)) (node (lf 1053962173398220994) (lf 7986610244) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2023635) (lf 1071953475720052784) (lf 2023635) (lf 2023635))) (node (node (lf 1243039680132481042) (lf 107212853051420) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1080969475564880016) (lf 9298275991627431346204) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101141145) (lf 720652914783420428) (lf 15101141145) (lf 15101141145)) (lf 70926889607277)) (node (node (lf 121506572230797) (lf 1144021519816441908) (lf 121506572230797) (lf 121506572230797)) (node (lf 67624059232283) (lf 1071955127001006092) (lf 67624059232283) (lf 67624059232283)) (node (lf 1843421) (lf 792711608333107214) (lf 1843421) (lf 1843421)) (lf 3211535)) (node (node (lf 8265006124671490523280) (lf 83572547747864) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575583) (lf 1062947929088426016) (lf 12953575583) (lf 12953575583)) (node (lf 7449960547) (lf 738678308409212960) (lf 7449960547) (lf 7449960547)) (lf 3326269))) (node (node (node (lf 918820095555379332) (lf 3539321) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 756688303235072024) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 135804450734160) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 990895280705208380) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797335) (lf 131954482855966) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025317) (lf 864790088797028396) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846135515) (lf 846753701128798220) (lf 16846135515) (lf 16846135515)) (lf 139104664395965)) (node (node (lf 17044242358287) (lf 1116999922857476160) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026797) (lf 98415820701710) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418382426180) (lf 8707854072781503954958) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408159)) (node (node (lf 29140078370853) (lf 1035913685866692636) (lf 29140078370853) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 135800692441124) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1639378441399517284) (lf 1071944679626932256) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342663))) (node (node (node (lf 927837190414786694) (lf 107212988088350) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131404458762415) (lf 837755296490553372) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 120954869743667) (lf 51132995625029) (lf 51132995625029)) (node (lf 974951) (lf 120954869743696) (lf 974951) (lf 974951))) (node (node (lf 120409073901723) (lf 1116999921246863400) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 8412616123096857378880) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 8781713105571002810380) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841377)) (node (node (lf 10671546511) (lf 131955624009812) (lf 10671546511) (lf 10671546511)) (node (lf 95509714830349899919687708) (lf 806241100657721370) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13208400242012121219110) (lf 8117306067439661121562) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309861)) (node (node (lf 1026919682362613892) (lf 98965710602284) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1859779) (lf 846773494955343920) (lf 1859779) (lf 1859779)) (node (lf 13503584176538450182222) (lf 8781442902787499622436) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 1135009370343440442) (lf 3288670245) (lf 3288670245)) (node (lf 745483) (lf 103359462211635) (lf 745483) (lf 745483)) (node (lf 16175194289) (lf 846773491532791856) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 878307490654584856) (lf 14161240211) (lf 14161240211)) (node (lf 97318524493969) (lf 9150539909450900865052) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950551) (lf 6936669403027247153164) (lf 16711950551) (lf 16711950551)) (lf 8255135803)) (node (node (lf 33537319477261) (lf 1116999921649516590) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 792710508217499660) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465285902494) (lf 720654014295048206) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3211529)) (node (node (lf 106113677893777) (lf 1144039662764933220) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 1112492472791433248) (lf 1564735) (lf 1564735)) (node (lf 16174882985) (lf 1071941381092147226) (lf 16174882985) (lf 16174882985)) (lf 3473719))) (node (node (node (lf 145140367032344) (lf 3359091) (lf 145140367032344) (lf 145140367032344)) (node (lf 128655344124066) (lf 1035951069262037088) (lf 128655344124066) (lf 128655344124066)) (node (lf 129757137707148) (lf 129749620391987) (lf 129757137707148) (lf 129757137707148)) (node (lf 1859795) (lf 990888683635441712) (lf 1859795) (lf 1859795))) (node (node (lf 5838675991) (lf 954870333855924252) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 7084360459103108497438) (lf 434227) (lf 434227)) (node (lf 1117015867253227672) (lf 738667310071709708) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889492541)) (node (node (lf 121508719763613) (lf 1008913531397734458) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104750433446281242) (lf 135799082319884) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6913040483) (lf 8707709957593427836942) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 11208532131) (lf 711654512695427100) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1071955128343183392) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 8117360113933724549152) (lf 16846266603) (lf 16846266603)) (lf 3522881))) (node (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 1080969473886257176) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 135805524607056) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 120952453726276) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805780631) (lf 107213658357800) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675520925874) (lf 1135006070465789996) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794203) (lf 76971183210508) (lf 1794203) (lf 1794203)) (lf 1139548161054572732)) (node (node (lf 88521357615255) (lf 963880284506996808) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 78073312182286) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418382180388) (lf 6051252716781923729434) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3178785)) (node (node (lf 10773132750418941878306) (lf 1144000076923781148) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 106115691323553) (lf 135800692539428) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441399468076) (lf 1071944679627030560) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3293515))) (node (node (node (lf 97316511015053) (lf 107214464483380) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226767) (lf 131951864676380) (lf 12819226767) (lf 12819226767)) (node (lf 6241820741) (lf 129754385612908) (lf 6241820741) (lf 6241820741)) (node (lf 2023655) (lf 8781713149551467921500) (lf 2023655) (lf 2023655))) (node (node (lf 981886983818403986) (lf 107214463729708) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466519) (lf 1144046259633373248) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 6051225688587089690638) (lf 123709890928797) (lf 123709890928797)) (lf 70927023611969)) (node (node (lf 18144022470681) (lf 1008923977362178134) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187765) (lf 98416626008090) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175128805) (lf 8117360110635189665818) (lf 16175128805) (lf 16175128805)) (lf 3457321)) (node (node (lf 6912548903) (lf 116557896908844) (lf 6912548903) (lf 6912548903)) (node (lf 1459221260487163973) (lf 135801497747504) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 140203907735783) (lf 8117414159328276348964) (lf 140203907735783) (lf 140203907735783)) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 1026930675867746376) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794253) (lf 990895278289027123) (lf 1794253) (lf 1794253)) (node (lf 1007699) (lf 846773495559323696) (lf 1007699) (lf 1007699))) (node (node (lf 3557007379) (lf 1026927927625547800) (lf 3557007379) (lf 3557007379)) (node (lf 132503030849681) (lf 9150593952646429409308) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868569) (lf 6051252709085342334988) (lf 16711868569) (lf 16711868569)) (lf 16980598971)) (node (node (lf 6241361933) (lf 878307492533633076) (lf 6241361933) (lf 6241361933)) (node (lf 12416622745) (lf 76971183071244) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 8117306060842591354894) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 123705863905425) (lf 1144040762276560998) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523358271) (lf 135800424005664) (lf 8523358271) (lf 8523358271)) (node (lf 1080990369708572840) (lf 990876589007536154) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3391803))) (node (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 131956697333860) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 130849266237491) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 1071960072789721148) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 1080962877890134056) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 6936768482219049484300) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419772)) (node (node (lf 990895282853224602) (lf 1144021520219095098) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107355) (lf 720654009127665678) (lf 12685107355) (lf 12685107355)) (node (lf 15504023779) (lf 990869989521653774) (lf 15504023779) (lf 15504023779)) (lf 3277077)) (node (node (lf 1859747) (lf 810733704497758236) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 806241101328810020) (lf 1581121) (lf 1581121)) (node (lf 1958123) (lf 846764696245076000) (lf 1958123) (lf 1958123)) (lf 3227973))) (node (node (node (lf 9961593105864873598986) (lf 3359103) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11142328850567594819598) (lf 756690502258327580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078758055954) (lf 135805658841168) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980549813) (lf 1062970465587003460) (lf 16980549813) (lf 16980549813))) (node (node (lf 17044376608787) (lf 878307491728326696) (lf 17044376608787) (lf 17044376608787)) (node (lf 516153) (lf 1135012667535654956) (lf 516153) (lf 516153)) (node (lf 51133398294557) (lf 76974404435980) (lf 51133398294557) (lf 51133398294557)) (lf 2089087)) (node (node (lf 10805829783) (lf 131954818703432) (lf 10805829783) (lf 10805829783)) (node (lf 35738221977645) (lf 1112518859862933518) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443613413) (lf 720660608143589402) (lf 16443613413) (lf 16443613413)) (lf 3326241)) (node (node (lf 125906229436579) (lf 1026907586123563038) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 1062947929356861476) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399416036) (lf 8781713116566119088160) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244369))) (node (node (node (lf 96766755192972) (lf 116561319952468) (lf 96766755192972) (lf 96766755192972)) (node (lf 131404458745999) (lf 8412499009715336232988) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482325) (lf 5903597691702104670220) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259515448)) (node (node (lf 18143888236557) (lf 116561319460908) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 135800423866400) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 693632413309550606) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926620958785)) (node (node (lf 10625612834976808796184) (lf 1135024766928781398) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021045) (lf 135800021450778) (lf 139100906021045) (lf 139100906021045)) (node (lf 16175128777) (lf 846761397710192666) (lf 16175128777) (lf 16175128777)) (lf 3178801)) (node (node (lf 11342766243) (lf 136349106503724) (lf 11342766243) (lf 11342766243)) (node (lf 179227241070664) (lf 135801497845808) (lf 179227241070664) (lf 179227241070664)) (node (lf 132507191861423) (lf 990882084149559332) (lf 132507191861423) (lf 132507191861423)) (lf 3277149)))) (node (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 11879653541) (lf 1008922874427998292) (lf 11879653541) (lf 11879653541)) (node (lf 1925327) (lf 1062952874139287612) (lf 1925327) (lf 1925327)) (node (lf 2056437) (lf 1071953475719954480) (lf 2056437) (lf 2056437))) (node (node (lf 5704687641) (lf 1144021517937393688) (lf 5704687641) (lf 5704687641)) (node (lf 132504104607889) (lf 9150611967044938924060) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711852233) (lf 720652911562194956) (lf 16711852233) (lf 16711852233)) (lf 16846250171)) (node (node (lf 88521223397517) (lf 1026927929504596020) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 990868890009886732) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 792711604306575374) (lf 70925010214945) (lf 70925010214945)) (lf 3260685)) (node (node (lf 8264866511433774596240) (lf 1135043458626453624) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228243487) (lf 135800424103968) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 738678305187987488) (lf 1925227) (lf 1925227)) (lf 3178813))) (node (node (node (lf 1206988891270258698) (lf 3408249) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59927477723173) (lf 702645107706527768) (lf 59927477723173) (lf 59927477723173)) (node (lf 1958095) (lf 16576938052) (lf 1958095) (lf 1958095)) (node (lf 8121131061) (lf 1071960072789819452) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 1117024660258488360) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 8707655913298387664908) (lf 6107586587) (lf 6107586587)) (lf 139105067180221)) (node (node (lf 18144022454295) (lf 1008913531800387648) (lf 18144022454295) (lf 18144022454295)) (node (lf 16845856923) (lf 792711603165724686) (lf 16845856923) (lf 16845856923)) (node (lf 59930162520133) (lf 990869989521752078) (lf 59930162520133) (lf 59930162520133)) (lf 3244315)) (node (node (lf 55528088969251) (lf 954848892573876252) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221944865) (lf 846766897885577252) (lf 35738221944865) (lf 35738221944865)) (node (lf 68726792478821) (lf 846764699466301472) (lf 68726792478821) (lf 68726792478821)) (lf 3162439))) (node (node (node (lf 113810124972175) (lf 3309953) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040468655) (lf 8412471988117571960860) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 16576938064) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 129750962896964) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590957989897477251082) (lf 1008913530189774888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 1135030259721961516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 76974404534284) (lf 68725718556701) (lf 68725718556701)) (lf 17114816751)) (node (node (lf 87421577519247) (lf 963886881576763476) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 806232304564568090) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008066820260004) (lf 6493992588950267789338) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522851)) (node (node (lf 1026919682362613922) (lf 810740301567524904) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 869299194305052832) (lf 98417297588260) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1135039063399366860) (lf 792723698934480932) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3375445))) (node (node (node (lf 188435) (lf 16107724944) (lf 188435) (lf 188435)) (node (lf 35737416622125) (lf 7822257242551085383708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540295949585891350) (lf 639588117464072204) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16712114361)) (node (node (lf 4093878299) (lf 136352529055788) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 806222408020246540) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 6051252710184853962766) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3195139)) (node (node (lf 88521357631633) (lf 131956429316192) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472861) (lf 738678303241830432) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081637) (lf 846761400931418138) (lf 16712081637) (lf 16712081637)) (lf 3326257)) (node (node (lf 15503515811) (lf 900818891184865332) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1062947930162167856) (lf 5436416069) (lf 5436416069)) (node (lf 9372026984762366017742) (lf 990882084149657636) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p37889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac4181839901ba021412b502799be317462c8ec71b213f4e11c83bf04f610e4219843108123ed42888247204e1abc2e5881f10963f4a813c3df1cda17d456a5025881237346e88c9f04721abc2e588250ff61c8408a840b00793b1e07c83bf0816101c11b8fa50e421c6438d87fb1092212c3be873b0ea20a1c14580dd01be05dc0f68399010a0c3412bc2df1d8e095a811c2731f913f2e08583bf050e091c2188fcb06d13b5606484011da940867e787d4a03f207c42587d4a03b091c143501b8e1e1cce42587329e4f102c27e84f701e61194793803ea0331c7c3aa817ca02f02a439ac83b0e69405642087fea0271cec42487b28fd7210c3f5501187ce16e4213500f8b7640362dc86348e9f032479a81770e7621243a7500b801e089a804c2731f993d362618f4c8eaf1ea43ab45b58b6a16cc31a5007845e003c03550058832078c15f836320070c941175001801e08ba7ffc2bf03c93ff604080a29ff7130c78385109ff300542134ff7864a08b27fac4cf01d93fce0db822e9fe31b842884fef803601327f6c4271fd70f9c31a4fc59f8a172a7f4c1b1044d3f9e06480269fcb047c7f280468f43212c3d04f7388163dca7f2c41701d53f8e1db82869fc3001c0774fdf884a08ba7eec01b1fb706c40ee4fd990521e8a7ebc7a90e453cd620584071e693f5606180289f4b102c7d2475590521d527e9c779050d3f1620584071f893f462db822a9f9f212c3fa4fcd8b6e18127e5c3251f9316dc1178017084d3f1e0078fa89f8b2074424873b1e693f0e0368fc184e601a27dfc06d1f423ef600280649f7700447dcc5b7084d3ede26185109f6b01ec0344fb384e63ec62db8ed69f5f14a4215812d0986144427c84fd0dbe3eb632a86cc9f5702cc3f34fa986d20c947d3c5b7045d3e96087803c9f47133c0754fa1885601b47cfc12d008d3e762f686129f3710247bc4f998ce219b428a4f97882e104c7cac6710cda142a7c9c169076601aa7c8c12f034d3e3e0388f8d84d2019a7c5c03b0e32212439d80fd1e693e260ad8f6c8cff19fc31a4f8787ae06927c2c33701d91d0641487409f0706c47c0c2c703c53dfe7bf8d0902ca35627bfc15b02a633e2762c0df01c202c4762814c9efb06c41174f7b836207827bccf6f00753dde35a824302363dd62e58f739d1200f27b8c2bd057600627b7ce890b953db6139806a9ed71a942e54f6984e6019a7b3c7fb0ef93d960ad850c9ec71f6c3fc8447080e138a7b0c0071ebf10b40264eb588523ad27aec031021200e27adc15502b20bf27acc1ef1ce93d5e28d844c9eab00fc74485c88a271fec412450f8a26107428745f3883e109428645ed8be617b42134f53856e0c5c1674f5180523d3e39288490e193d3629484fc8fa31f442084f4b9e5e1f527a4c03b088e3d1e39187a90fb53d1601d871d00563d0e41d87109e1b119427b48579e1a215a7a0c84b103d0cb615880d906593cfe158832c9e7b0b9c171816a9e77216442b42f385e60f8279cc19307bd3cde0c783de9e6b020406e4f339e4a00ea798c7271e5f212c3da4f2d81ba3cae74687189e5300e4793c3eb1e4b1c8c3d487bc9e470bdc0b54f218f8620ec39448558cce39d23d7c7af0f6221523cac8590f293c7e17980d29e3b154431a4f1b85620e6c06c866306223c4e0568f129e3311d431a4efd8cc60c1477e4f1788ea13e2780c6531e013c5618d83a905360f6a3f3c6630c7a3a0c33c8f0d0fcd3a4e10a82df1d261da2789c14b1d8b0b7c76287488f0f046464a47098e121e1a3f0c8510fc13c460808d549e1f0adc1be83130cae0b3a3c4c2df0cf21e24786c85910791dbe416876e9083210c4204f0b86ae3bfa784c6530d9d0b4e15b82d29e0f1a443664f058ede20b44224f03856e0c4c1674f018ba61b3277fc30f0cc60abc31f81c71dfb19e41618efb8f0220fa77cc10119153bde42587509deb195c3674ef387520f82417c7ed102f20b440b470b8e1620bc30d478190a21e02778c70b0f120b7a3b6c8430ed9204642c88108fd31fa47414eef8c5a0bf2776c65b05a13bae3d583c69dd30ae4336869d0c690b3615b82cc85a30adc1684ee787323b96344832b85620caa771c1c904293b8640888590ed13b7e3b48edd90b21f9a76dc6910dc53b662d88ed7836208a276ac3eb1da71cdc0524207835e081a39bc7b90dab20a439b46d3899203aa165c2b705951b4636a861f0da10f8e32a86d287bf0f8c17183de9da310b4767c01b00913b364108ecb90761eda764c2f107b53b1e3ba8ec590861e32761c31b06420692760c23300760a1438d884b0ef13afe12f86029d7b00ec381c71d0e061edc1f64ebb86260f7275cc8290fed3ade2a283ec9d6b16c42134eb38b56109a758c1b70c693abe1f681d31d5b1eec3b3c7fb0ecd3aae23784e69d53132c31a4ea7849e3a7a752c4cf084d00ee018803a9d47083c750c40100553a7e01980549d3b09740334e9b863a0f8274cc47f0fd3186c3f48e9790a220c274ac8490f7d3a4e42c87889d231c64747c8490e493a36424873a9d171cf442587269d1320943fd87209d0f1c743b1c83b0ec5200640188009d0b0e44158834706553a0e228847e9d030ebc34e83409cff110c0354e7d8cda17f473dc2030ad939e618082af039a0d5c1614e778446086c17e4e758a5e159a33ac6630ce9) (ReplayFast.packedGroup 6 0x140068fe51f8239940838d8e877302240ad8089073201b421c8433086201a413983b8877b210c40a43b9886201b40328069048e007c0108fbf0812101c7348c5318ae399411c86b50b96207c411884b10521de43fb84e50a2e09bc17e8fe301a206921ccc08902b60e6421983b9077a045408c8cd8877b1df442e84c3077a1e8a42ec11519b50ef61de843108121abc2e58f9b104e21743bfc7a90efd2a260d1819f063a0f6a42ec0f3077a0a1c123806b001a03ac07f8c928f47045466f477d86b60f041de885c88b31abc7ba43b981120ee4544843307320ef4218840b08b2398c66d803d0e421fec3be87a5050e091c035800f1f4a3ea222cc08907722a242198399077a10c420487a30d5e1162544c43307320ef4218840b0a52130c5448cdb007a1c8439187fb0f521df43d287bd050e0a2c1238209041e01ac7008005001e3ea43528e5108020fb4793853d20092a2621983bd0862102454487a38b96207c411884b10521de43d18287048e3f1c0354a8988660ef4218840b0d4a1abc66f803d0e421c6c72a87fb109610043be87a50e1e3c9c75e802b050e3a8c29e8209048e38140358005001e40121dcc089073210cc1de83b90782116442ece6b08663e6c66f44598866116435a8e6a88b310cc73343bd84723e721dcc3b9077a0f040b6843b0866102c2038529098639ac66f8c5d18b23e6c01e86a506961c8c38c871b0f5221244258e550f7a1cec387840107d600ac232820d09f63b140918d90873310cc21c8e69047233747cd86af1cd9095e22c8634811310e421d843304ae34ac71e8e3f011208d47d98dec81130224219843b04ae34ac6db8e3d086210241cc810d1c76217435285cb103e212c3bc8a8902ca03d46bb4a898856130c6db827b1c820f7c1e285271899217607984c30856149c27e43998866095c21d8d2b073205946bb813d1b6e39041e2874e8733022421982571c7a0e6471d84331b6e1024203885d0b96208c41487f709ca1474720485d88662bb21ccc433086210ec6958db7087238fc13d84c3085639041ef83c50a4e2172044c43304ae36dc66381090866095c6638e3d047610e471f843b1a56102c203803d0e32212439d8a89027a05946bb80dd01be021404483989d8f38ec576c6ad1c810e66204823b1b6e102c01e87210ff620942e586890b92190438d884b0ea21df46078c131c820f14143828b02ee07b41cc830d05be1e2c71888510a7e1e9e418861a84af095c21c843b08663b1c7318d411cd2373408983bf1f3a1e9c09e81651b1a3f2c811840b080e2bb27e5c4331d8e095c7d28e628f4f10cc21d8d41087239a47ce8e63086210cc21d8d41087239a47e58dcd077e044c2038fd306d21e9c3d487f909ca14747354fd388663e963588e6a9d8f095c21d84330812101c11c8fa51d8e34fc35a8113200d3b1e7e9843302ca3b1c07c81131b153b1e7e98165027a0efc11c843308123b1c80585cb104620a43d1836920470c9480ec2731fa13b1e11c84390866102473286b50b962074424873b1d8d3f4e11c843b08661024203810b1fa634fc35a90078b96208c41487f709ca14746a24fd388620efc11c8439086610248038fd30866402e35786b51ccd401e21883bf0472102473286b50b96207c411884b10521de43d1828706d2091c192900b00d53f4e2e5882310521e8c7e94ffb801e07827d2c23904ae10ec21984091b96341c35a85cb103a208c42488290e761e8c7d2813d02ca355c0838f349f4b10cc21c8dcf0876341c12b8dcb086204647d28fd386d23f2e1928fc984e616dc8034fa5886631261e08dd0951309ec21882731f691d2e401874a84af149c12b45ed81f2324a12bc439087610cc13d843108120f7c62482571a8635046838d4504720efc35785cb103a208c42488290e761e8c544813d021610cc21d84c30872350c5a68b51085610c41b483251e6a17b467b4a89898610ac2888a8906d203cc27e84f90caa3fea544c42b064a16dc7e484270bea25122f6c127151222b407784f9084e023c32a85b484af312413d83df087210cc12b8e691b9a0efc2f68f9d84622b567d98e008bdb10cc21c8e69098610ac218840b080e217409e81651b1a03e42f686a515aa2bb61b480df1d1a1e7a56ac325204517b607c8433085613dc23285ed1ca121762888aed0bea17ec4a2842684af130c624827b07be102411c825710ba172c40f8823109620a43bc87a315a93b5620083ea9d8f10e42198f351b1d2b561df842b04f62b547e58612989b09ec80e8aed8a2201ac0088f9d15a9217621584330d4a1abc27e84f701e6049c2328d911caa17b60408ed484af08e4624827b07be10e42198431081237446e786af0782172c40e881f1046212442588290e761de442e87a30bda04f40b28d5708662e74145828701fe095a2f6c4c30856144436b86f90ce6130c288828b050e0824123806b0022109c2f685f915da16543298ffa989310ec2198409189232046a08d071a8a08ec3578f6f1f49312621c843b086609ec21884c3204a0efc7e98c49189a336c11b8fa50e421fec3be8287048e3ed409e81651d8e36327e9c3bf087210ec219840904723f4c09e8165204e1abc2e5881d103e208c4128849109620a43fd873b0ef21e8c3908fa505160a1c58d8c9301f2095e0f684390876102c203836906da)) (q (ReplayFast.packedGroup 6 0x40ae21d8e9e9db719b476d46e38cda1b8a231c3e508c5024615e8090859f0adc1674e7b8cde39ea2b6c66f0ad939e63248e788a770f9c29d4725888640aa391c07104ba0544034841f1dad015601880390e461c643d488490f8e1c9402a8053048e04f476b852b0be6417e23d83f520bb1004718505b88ca13e27c5c0311f153cb601880f301023cb401f50599e5e1c3a82bc6570d99415638d83eaa04f14f43dbc21f03c11c46263902684c338443888d2b1c7a3b7c66382610f6d414e209841d09f109860798c15182203f46bb852d04c11ede718840120a63b7c66387b70a8a37b48298071182a3044296826120a1413e35284fa84c301c40a886d30346003404583cf07ae018c13082fc8f6f01c482787b690571fec41550539dbe331c03881230f6e15148288dec8f6f00c41f690510f6e37b441d82410e3a00fa828c25d0362089c76b841f0b760d04034504f82a21b4c006844100c93d9622084c30a523d92826c1bd0145412e22182690c053e362218f8c8e3702740144711809e384471e871101e61c6c663904980e640fe215804a8e3738c40278e3d0e2203cc71e80331c22303c60984010f6a40ec425852d0e3540ee019870f0e4e1f04014802b00a601541fa80af073e40d60f687748f6b09042a28ebc8e3738f438d87b50f9600ec1f683eb048214f42e084651bda104410f81b1096e077c27c84fb0832195c3668d1d8d2e08b263ec0330e1e1c9c01480531517030c09e819e8e231c4468e8a8b18fa3b7e0398e93885604b40254a8b9a561efe018903a8e232a2c1fe8e931c22383c81f8cb7085604b481987d50fa61f5c425884910761ed43df871107ea11ec70783fd005214b41f580c308ca12bc27c85010cfa131c3664e9395163a4c81a83fd006611243ea87d30fae212c424883b0f6a1c943df871100aa014c1fa83f703ea14b476f504780e63e7e2158f9e9dbf04f41fe904707da0fac2a284510cd202cc014802b0196085476f847ea08f3314039812d0052030c0cf503587fa00cc81a4e939d262a2a822c5a10bd53a4e7188e93198e01cc215812d008e272400d85811bda15144e24e93981e304c1fe803300721c8c38c871b0f52212442587bd0f8e1c9438783ed07ea0fdc02a80530a8a07d41cf80b30eeb00ac014830d1d25095616f878d10861dd412a50398d4a12dc27b4be7887e130c294850c951740e47088e0f07fe40fc65b812d1516184c2f083ff17ce00cc22487d50fa61f5c425884910761ed439287bf0e220fb402a83f7005200ac2a281f51eb20c34770cee1042940fe019903ca07340fc81c504387da3b342e45039a07201cc6628cc707fe40cc3ea87d30fae212c424883b0f6a1efc38883eb07ea00a4232847b018614b42565039a072331c718812d080226f281cc52d080626f4224812d0faa1f4c3eb8cc51096212441d87b50f7e1c4481c83eaa08306c4816503f806614b481d8e31006600e438d884b0e1e1c8c3d487c708023ca481cc3f50052119481c503d87fe40d681a84488e2f1ea438b503ba06a40ca81cc47b018612b281bc1230da540d63ea8c1b007140ce2018448a063091c114502f8ca61b32816c5b704be08a274bc2df0c363a5c3c541e784420bf20efc1e70012077a7b6c6d3001a3db2815c02104ea019a814c15f05f9409e2628634a04b049c3699023800e01322f6d023021e17b2811cc9f0206355a3c9c2df0f621e4a805ca73031e2b5a39ec84b0e79401e00d81e2a00b0c6c1ec4ff38b723fca77bc2fd004209ac03547f59dee1fd229bc59d0b3614dc2b64fe38c961b327bac4cf02ca3dd27e9cfd31936323c07d8cc89fa73f4c07b81111af13f4e6dc81051aa53f2e3878c1b90961c6a60ccc1918360bf27e3c3e5084d3f1671986ad1c713ea606480289f4b08bc740c2b91d013e7649f894b0dd6251a414c40708de139c1f587f78fee20a43dc4f7581d63dce00680649e4f1ad42e54ec584de0bf21a0c2b9075a0d02476c8ed021e03e40898c949ceb0034626c2731cfd23b6476811b020e322a476cca10206356242ec8cf11e60a04476483180d220962fa8510903f1474272481585720d023bec5b704511cee3aa817687731cec05288490e610e661df8286811316ec31a403d887210ec219843101120e646958e3d1c7e056c01e83b901e610cc11d8f9b00761a9439187a90f7a1df408b8e3a8efb10cc29484c309f638c4205c4651da900f621983990862022421d8d2b02b610e471f8e3d007a0ee67e18cc6807b10cc11d8f9b1d8e1024205803d0e421fec41285c90c821c6c425870f0e461ea43e38433086210ec695815b0872303c6098529098614347208e3108f61a9c200853f1e520fe401581ef1cea204c428883108d6186a1ccc089087610cc1cc8d410772054c67b80ff086610ec0a98cf7027a08e4204877d1a7e1ad47e2477d886610ec3be815319ee04f411c8409085604b47a686a51f891df611c840919023dcc2e586af1a890ee621c843b08660e646a1808908620ee408a8c811f5e046469f43b9887610cc1cc8d41047210e46a18089086210241dc8c811f5e34fc35a85cb103e212c3bc877c8f470f041b4477d886610ec21c8d431a8a0f04143828b048e083c7d88d1488b306c411643b98472102c20484591a890e66044815b086210cc044839900da3efc21c83b900ca) (q (ReplayFast.packedGroup 6 0x15142009042810f38fc7dd8f8b1c223f241278e3d0b4205b46078c131d4e1c9c3968f411ece20ac2e585c9050e0a142f485eb0d5a1aa4359852f072e0c1c1e4820d041e1eb43d487cb0ebe153423384b9010e11f422b4fc99c7e3e2c708824f1f76013c71e85a100aa331c11a90011bda3a9c393872d0e7a20ac2f586d71fe203cc7e44ff19c2208d46f681b100362bb420c822d1dae0eac13c82e5043207840ee855b059d3f2608f81911aee41a41928459083e10942884f8b9c7a16847dd8055198e01cc80080331f923e2c40e878d096e12f47f88d769f173e2c71e4fc99c7a16847dd8055198e01cc8008033023e35dc25e878d1f91400602a8cc7210200cc800508181e6012c0228417000e03ac0808d76a00301546638e3120021ce4838804b008a105c003801b01d637b46bb846f010241f605481c10e0d41c671e8055198e047c6bb84bd08de1e343d987f320ee171427350018fa212dc25e8d77023e3fc6075800700893eee02a8cc71c7a05b471d842b025a09841278ea70e4e1cb47a08aed0b42172c2e486411fe12bb611a804d003637b2424c1b3200120ee295850c906f096c17e405580aa34ac0ad883b1c7638f47dd80551a5621247088aed106d3eee02a8d2b02b601546958e3d20e2384411d8fbb00753f2640e8f8a9f7738f441d8e3b00aa34ac8388e1104761c8438c871f0a263a5475c907d1c7e110c7c5840d0b3e09cc7e48e7f15da045c41d8e3b09ca145c41d803721023a04267842f1f754206304850f0ac241fe23d83faa0fb1c842898d2b20e2384411d85a11f1541c60389070a0f70974034507184ba4026220806880ab20ec71d8e3d00aa10f471f900920da102421e8e3f201241c2763c2471dad015671e8055201220ec71d8ec720d9216e3ce885aa01308ec8048e109d8f20ec71d81171d8d41ce2e5840d09c93b1e8398e111c7a08ec38f8eb90e42144c41d8e3b1d8e172c20684e708de38c283cc00904513b1e71e883b1d8d41de23783f0a0e7015441d8e3d1c764024838859f04be3b5c8398deca0eb145c57684e4a0e71c842898e410d5a173c2a28e30a0e31c842898f8aa0df054c6bb506d822e00fa835c4bd0f1941a625e906781020382832c5e910561f1202ace3f1c7a20ec71d805520c3045c01c40558b421c84289811700aa3e2e57685ca80ab090402a8dec9097056c695483ba0c204f4425883b080e054c7c58d76a0c320ec8308d2b20c7212401e8e10a0c310ec41d505f84d201a2819c23b0075402612090411bd940062a985690a753a0e0388269088601a241dce831a56056c41d4f75883e08a241dc52d109600ec7418d2b04c2212c41d8e3d0e323dd471f8e950886130c82f850c9eeb1c8428984d502da16842e585c90d4a19047f882471eea1b4c264800d09fa104c0354ff190563d9c14382850bd60e5c18386e90d0a0f243d786b89eeb091c26184410a223d340358e8108324002741c84b00763a0c09e87191eb33a3c0294f558e4e3cb660d803a9d0714a4261883b10960984027827b006e01dc01d81a30e323a3c741851107522a22794c1ad0f153a0e21f8e3f10b3093c8154851827a03547408529098610fc288484f8e323a3c74f483b909e384401e884f1c2238f442580f3007e1c644288d2b1d1a048c6bb808109aa303c609883b081a3ca409e8f2c907700fc3908f6700621c6404086fd10b21c7439a8f430a263f5c2e5883b0fa23a0c32085310d0e12fc75181c50f9a02a43f1c7e308e53ca620685a101c238fc78dc3251dfb110c7e44e83807e1c842898fd70062172c41d87d10c8214c434384bf10bf06b43e4485983e207ac14248519d1e048c6bb80810062014c74f8529098604f4123824f0dfa38fc0d4843f105a3e9c288869d1029213e079884b007e1c6474681231aee09ec1308f35027a212421d8d2a909310c4038806904d22122425ce3d048208ec6f68e1104c206c48168849887238fa418c4431061210e0188f288e9f03d43a7483b80623d523dfc4330f7d20e62199032906f08ec7cd483582de3c6a419c63f1df920b621f8ff0901b199c7ac45678cce159a198c2b106610ca6158832888ff19a423f480b8cd23a0a33dc6630cf519de33186768cf3198c33c46dd8cca1b7236dc6650db50cbe158832e81b700d406d40e1806a038206fc03501bd037601a80dc85870abc16140518066014202bc03300ad014e0198052807300c401c403f806200fa401c44320111ec62208f748eb71ec43ad479d8f621e723b8c7b10ee11d363d8874c8f97210c3e5475f90861d7a3d4c84310151c1e3d487068e871ea43a147398f521ce2397c7a90e5d115e42584568f23212c3c846ff90961bfa3b0c84b0ec11fbe40187ee8fc7200c3f1474590061d120d6c82d03592026416880c8f4f21443d3470590a21c123fdc851109d1f7642888088f2f21443cb477390a21dca3acc8590eb11f3e3fd885e8f4b1fec3d2470190761c023e1c83b0f851e36424878c8dfb212437e461b9072186a3e6c8370c351f2e419861a8f9320d430d44578fba115a208c7cd08211e463e584108f1f1f3c208478d8f92104216fc79105bd1e2e3c782de8ebf1e3416f475d8f160b7a0d6c75d03591d663ac81ac8eb71d7c0d647058eb606b2001c70500051bfe37f80028e0f1c1c00147018e02000a37ec6fd0005) (ReplayFast.packedGroup 6 0xc4746878d01621acc2cf825d045608a4192800f00c604f40a88d77020a037a428c3fd198e38c484b909b216a38fc42890b2a16f08cc7518fcb00752146663843b009e02c429688511c2201dc1198f2d18f9214602a85ab0876426c029813d2056091c058902d0456004c42886d31aed42d61fe88591c2214e4859ce3b2163045c2378842a1371c9c3948c1b21133cbc7a18f17a11200ea29cc0550c2214b421480b11822305481582470b6208ac11485d90bb61a5c29c85570c6a1c4478b509780aa37b481f8fc38876304e74f8fc30e4e1ca4607cf2f1e86415255ac5b10bb110c623780a4816310c402a80b1085a047c0968e3b181e01b47688ded0b620124718800908de08a4116825d04de2054708862b0c3e1a5c10784790bba176c2c18ab4981f34ac058812d1c76047c6bb805501e610ec2d88fbc8ec3197416740b1998e38c485885e100aa16c421880f3007e1c747658f430e323a54747840107da02c4695909721363842058cc0f182610ec81580530ec200ac01483f703da0e7c058830d215742ac40650b1886203cc6638e31007e1c647478e3f2162384442c8d2b213701542d8843101e600fc38e8f430e323a347518ded1db206c4137909b045942c602a85b1086203cc01f871d1d9610041f583ed0a7a18442ec842908de38ea78ec5571e3942be2a488090f9142b6209841f0bb1425e0389096a157205c3c550a980ca007c17e50a78d4a139a845c5ab0c1a1762218d08b023e35dc0408035025a38ec07984311bda38c423781c0a14b205434b90a38c22176a0e0c40121420fac0e087b90daa02a2850c4010e0e1ef41f54431a116047c6bb8081025a38ec25e80f300aa3b44036817f032234ac2d88ed908b23ebc1d588151d0210c43508510a13f16ac30585d8a13b41641f5508ba13a422c6958cc700aa37b41198e110b6209740388229001e018c0c08611054d42766638e31211634ac0798055007216c476c81b10e3209bc1168e8d2137426c71d80f300721c74765847ca1370c9407981231aee2054740808101b61a8409e85292133110428850979d0618341348181054d424e12e8ed8a117331c0798e31211601540798ded212600e284ac4bd01c1424e38c8e8f1db24246123902aa11f0fd41f5908d9d2a1eca845c0390e3a3d0c76590898802421e01581c907d9420e2ac81e0a0df1844831c5590bb140fe1238ed8a0630eac40a4fc3909e00e2758ceb104593ca639388a5983600e2425c6550d9d209674a870c8ec300c401c87191d1e1bf474f81a92061170e23783ea80ab170c695815b20c601522e1c43b00a9021e040810101b901560438055109502fe350834080ab021c09e8e3d0ec2014c3938f2f1c6201546f6854520ed015671e8087027a015466388a500a61c9c0198761104a38c43c885a11c7e167c0bf8c11182a006c7f781b108b23b5c20a83ad048e09b42e180bb85fa02ec05f8018914b021c3b0813d00aa331c4528e3d1c62012c02284190012006c1148ded048e151402b8f3120ed22960438761104a04f402a8cc7114a04f4576c7410e56014a452c0f3023e115c6bb4825897a41ba3b0c087027a01546638e3d1c7610ac0968e311fde37b42a2903f00e6014c70887270e522bb410787611e5e3d0c0ea83f1013e009a130c72700a5021e02a8cc7010e229420982611f8634aa2dfc65908f1098613085bf020235dc84588a5082e03b419e80eb0116004c0038087083238c471e8c11182a08a4123826d05fa170e74f87271e5e41dc29e85451bda08840f045bf84c238c484588a5104a38f420685c308de106420b84d51f7a29a46bb80eb01da023c19f847907c6196453985bf14d93a9e039902d00120112412c2612116229420c8417010e3a9c6bb80eb00262092552c53f1e51209620c84170826135471e8e410da21ab455282290a5620922e1c46f0b86170483ac4e70fee41da7c5d01320ed22960438055198e421c01980870b6e38c471e826100aa331c84680090016006c8418ded08de15141f887bb0f661ee43de8f670ece1e3475c8717211240b4708820f004e030c7c5823511493e2e83a84e70b863e2a844c5b72111423602a8cc72116011c0398e111fde37b47188e3d0a8a098483b87bd0e2e3a8a845c0870b6e098402a8cc7211303cc08f8fbd1aed41ae83587b2a10f34ac2218fc2a10b06a47d34ea5887e3a92841c4b7210310fc21350719d3e400e3968f6705093e2e7c581a09d4f12f401987910fa21c9c7539001848e3a7a7f8ce8b00ad3f2635685ca9f7b020425e80331f76091c74f87270e7a1bfc83481a91fed3eee114822b03520c94380873f01c13ebe22c8ed7048e0c9474f8e8b01c13e2e1db828a9d4f02043a1870720d206a48014261810e015466382611c75229604d81d48d5341641f6445781020372130c43f1f5d021e0438d2b00aa331c03682611c76420422b86a9114a38f471f85a104c238ec0438d2b00aa331c03684570d5238c4359878d103a17242a28ded0f97006c02246b3897a1ec46bb46a980aa331c71e82611c7638fc2d0811f1aee00d425e878d0f6638c423ec46f1da9115e1308e3b00aa331c0438d2b00da38f471f85a11c62115c025804508263ef222bc055198e047c6bb803520e1098602a8cc7010e34ac71e8e3f0b4210ac09682611f422bb400d8e311bda)))) (q (q (ReplayFast.packedGroup 6 0x45d63b78782a2db08548b68548a2e701c40ad81a482ab183c0aa4e3b898638ea8b8c4250bb145be09184c909f145b63ee876aa2d7109427c50558faa1f5c60d8f2f1e86415401c5169a2ce3d1c7415167822200e28b2ce3f088d458e09690f6a2c3034406782fca2bf054c0cf515d9eb21c328adc1a90dfd43062ef85d90d26430288bc44102b6019284cc72f0fb53ab67ac87d284c302041304e838a36111a71fc7170fb538f63e187d69c7711042864e319e8e00ea708c4bd0f2137b60ad8e829b6f056c84c4d2ba22e11fa3bbce8f0eed331e75683ec80ab38fc66380551b6e34ac215915a9aef16ac3024d2b9c7e03cc663804b1a5601546db8e3f01ea35dc0868e3b01e6457400386d3198e006c6f684c9001638c4037805f1c22456471e515d9c7e03cc0268cc6a26b10ec20080531e620fb2695ce3f00aa36dc0868e3b01ea35dc0648d2b1c6203cc21d840100521c347478053027a1b4c0039134a1cb16dc872515b821a38ea8acc4012291455e29e86a50bb9455634b8814a2a710b4024514d80de45328a8c2090549453e0b38064a29b097402480670832452e0078228a2933a8c2a286a8a2631334898478f8a261e3a8a3c54507e143fe21d80529d3312ec25c840107ea00a40578e98a0bb1e541954e9987d60fb41fa83f708da14bc74c4f6d860a19da71fd05d228e3db40038cc71c7610ac02a8db7019238c47d4870f0e263cbc3aa8e3f1aee049c26486d3027a05e428b91429c7f331c8a38f6d001638ec21590ff09863ee471f51479c6201548a08db6a28b1c5c014513789fa13e432a86930c693db66638e3b226e110471f9145024e05947b6514580aa36dc71884011f521c3c7978733019235dc01a80810dfe028c0d482bf07da14f40e281e51bd9450e27c913f88ca0faa71fce31080201546db8fa90e1a3a5471f843907ea11ec38787331c7644dc6638441098644fc6bb812702ca03b428a83af8d3a0ebc371513f9c76130c89b8441198e10ac02a8db70192020405284650a4e13dc286850b02d23b6a400c8010f9944de02a8db71c6244dc003913f1c7645062009138a27f34ac02a8db71c62331c21d8401225a3ea46bb870d024e44f674786d3027a014a89dc3b7055144e67d49059a0b2170a89bcd2b00aa36dc7188cc7080244b47d48d770e1e3cbc2e18e3b085644d66639133824e013282fc06f20bd44c62dd8426a25f17a4415872ca25b3ea4387870d0e7a3a3c79a512b8282014a894c06f0091098601a81410dfe098287fc0551b6e1c3c386873d1d1e3cd487f5127804e0afc10481dca24b149c27b5123885217627f6c4c30852149c27c84fd08ee11d435e90d31fd944862618eb48e731ce43fc4ec584d63b1288fc16702d20bf2452c8a50e1d447638e8038998f4174663511b83ae006287fc4411a551e763ce861aa09b413437e4cc7998e01546db810921fd43e608490f8a23311fc1fc5029803e008417e416382c640a271eceb51c793b860f78ee110192bb625e814115da0372752c5b51d49445e3c987f0a22b1d543954f3582823cd4029511381020292888c6110bb1118e2408462a21f10ec886c14101ee3ca67948052a21716842e451098b42171a883c5ab1d49441606489a48e071c0c01c510398363d72880c5b71d4943fe02a8db721f300e438e81599e863ea2058c229045a07e41d5827880ab4174058815900aa10b487c80b102b2015421690fb1bda43dc708820f00561c347478859205638fc12385ab21fb08a4004804ca1f710b47f750f99a5601b402550f7885a43d6039804aa1e73c9483b50f18daa1c7a877c7350e7d43b6119803aa1d706dc29d4f559eaa40aa874c2590451439e34b8340a1ab0e941ed4f6988863da27c7c4431f1d434e2d790c18b5a18d285ec65b05a5426e0ee81e10aba0b3a359c3f7048e15843014159998e0564359909a982b10048584c118e2218d42d784268d6701543598e110162304460a905d1c6242dc6f68559217a38fc21c90d52182108426490d2a1ab10e405880551822305420e90c18a5a430285ec4430c1616ac2ac90d48d6742f471d8c151822015430881551c7e10e471884010d654396139822ea1c714f41f64159998e056484d50e18c961b3a86fc4d3067e03ba86ec2090055426e71884011c7642c47184539802607820acccc71a56056482e85391c22426c8678deca137015481f8fc31c6114e602a90dd1bda38c484d8538a1bb18442148559043e177c2cec59d03be1b0c86dc319059d436623d83f4a1af0fdc790cf212055435642490c6a1a716c476c81b11d6a08b413784c71029434626384c91029433e119820f1e8942d62d88228a16710a42ae855521692146268863482b3331c02a8c11182a21446958e312166182c8678155216e38420aac0711d0609a4392815902aa3d6c73b83d70551433e02a8ded219b09cc76c50cb8a5e07bc2b386472193204c3ee8548a18f10a42ea90c38d863f1e35e87111f8e18d2859c3fd218642ca359c6b3218b1ecc2e150c3a17a384486190b71bd9430e60a8c1100aa02c429690b91c7e10e41fe84c3218310a427e84f90d861af4232847507d618d43d985ad03663a5485fc53b0ac20fda85ecc1518220154058852d217242ee2149096a17310a42ab8551216b1c4427e84f90d7a3c6284bc61115691ace05880710d66) (ReplayFast.packedGroup 6 0x2a2c2958ae08f5739445088dc50f5630cc0378d39086e05642244c33942239446698a8b886637149448448942b050c02947ab942237143d58e51142a147c72f4a119422334c0398a8b185f3a4c72b4ae7a2ba00a2545ce510f562844669807324de2852508c7ab1ca228445458d3915c32b840ad917308820a540344ae19ca2030c0148e3f23912a2e21b84490faa1f4c3eb8c1b1d1e3d0c21b803900a600a40798a8a9423394414f80711a7210dc22487d50fa61f5c60d8e8f1e8600e4029802901e604f406181a08f57394493f827b186630bc28b860f1cba10d422687d50fa61f5c60d8e8f1e86284469c8033186a0a5c14f8fa91b8a01cc66980391d3e48a401d927900a6094412980ad061a494481a823d1de206e40dd81c71c6a1eac1e38ae715c21bfc32d80d70abe361419b8ff2986b145c22687d71e861f4c74787d51836397421a8c351f52371261ace9f048e30cc6178c3519a600ec81a823d05420f5471a4c359cbe3a4c1508e5707aa4a3471a4a119422149c72b4a118a2e39449459291088239446e28517089a1f6c3ab87d51f9e397c6188c3520f6284409e81651b0a03ec25e817b0dd21392508c06500d2007c010829504ca0bf450886810dda286283dca1d0a0a41ea948c5171ca211343ea8c1b1eea334c947c52d20c2395a946c4d506861ac43688a1aa51701bc038844d19a63714944d1030fa93fee0028ffaa50f1cb441585eaa0cb10e41fb501b887241941fb402d805a406c0515285844e004c07752838186145c0d24a0585822812940c43724f149fe728927d841249ea93cd279089149ee201883924f338fc0155277880649d641c815982b21f5a92dc1251b0a0504040925aa4e703c40098226a4e31ac41b44f9187aa3e42937c5191cbd053e045814f01d549b618a82caa4d704ac02252698b62493a933c55d0aaa18d28b8c41722e1499621a85c31e961112931c2b107361e4a0a2c14500a5498621a844aa4a70cdc1154ff989a60cec7fc50af8876494a2d4c5a10b5242ba8a6c5ab0852420283cc559085a427a359ce8f1d2a1acc74f4f7580de097483c8049000a00247ba8066a0f30974209841920f2453292fc42d0b62012400490a5845208b412d90a4a4bb10b4025525b897a03ec06e5259821e00fa92bd01f0b91495620283eaa4a73a5474783f500a611ec8db5251a06a0724015524f83620cdc116524d885210942e884fea0b703cc82d524b852a45840d252498f76144c2e352478ab2175a922ce7705fa490e1e882a2a48302cc405523f8642034a91ec16501e148ee01c923998361f548e45237886e00a491acf43230948ce4238678a463306c3ea8838a0ab10dc82a8448a45f101402a522d88063942915c2c104622992914c43722cb45940145227880200a2912c43907e9488e10f81dea443085490fcf050cf14876149822894830b04520521b819205f290cc0070da5485e04e91e6a42b38d40858dc49d2f14bc74b5213863a0f72908c6790fba20fa907c1c903960db27fccff901dd48362028446a41710d42244f1f863a3c7c1ee52099c7a1122903c3ff089148160a080daa40710ec1fa5201886e00c481e51ff885647de29691f6a3fb10dc22351fb8986049c27c51f9898646528fbc4c309f147d608a8038a3e7045411e803e937b26f44df83e9138947c650a8a1f07d228b28f7c63d0ced47b62158131009947ae3318311015a1d7a3a0c0810e8203828f4c12f07111aa6354802881731aa48f340b5817202d400c51e7880a00a28f2c4371d3d478e21b8f519ea23a7a8f0c26d04e20bf28efcc1b23bb1f54224505d8d120e6c82e883ca3b719c433584aea3b30aec0db87108e831d0438f803ea3af19741684ddd848609046ee51d5a3aa385411e8de4a3ab08dc1198df0a3a711dc38851d19e761ff28e7c437089147367a58448a337466c2244cab847608d411c8caa9edb18fc7b651cb8f2a2132799cf3307d547262198448a38f19bc33685fea38b109420b804d001208b2796cf2d0ef1470e798902aa3830a1c3bb902aa37f3a3c81540c1800e001406051bd8e3200ea8ddc5a1086a1e328dcc23b0b9546de09e850ca36b468c1ff85018faa3cbc2e144fb89f6105c280512d81ea44b28d9c13100953dbe7b7803ea363133c0a9850ca35f41a4054835109cd46b635a84e6810f12f404351ab8b6208b28d4c7f709cd469e1f587f709c546967a3844aa06b3a7c029802b00520e7c056827d2069468e1ff8e82a09f00ec60d87d50e3a3b2c20b83eb089a11242328517209e3e6a8d0c419082e467e19b80ef233b004c116519b9e960faa8ccc1050071465e06480f5010202943988e8f1d1a3cd27b8c33701dd1a562bf81e08bbf18ec33a45d78bae10642ef41fd80323dc40fe82fc8d271a4c34a8426a32b10ac09684f8a3271a4436551918c7e19e28c7c3a3102946360c9837b07b9462e1d985f51db50f2632b8697102a0b8c1d58ed905990e5e3748397079146260718340a30f10248c2c7d70891460e21b844921323a7a8bbc5ab0bb51dce38e8c1b1d963adc8bb83ec848b085412287730ed542062619080a0a31f4c41c47238e4641428c0ce3d1071111628c8444a2ff047c8af517d8f1a20742e543bd877a1fac2b3861908fd45ee2f9850b076a1b8a8bcd15b03c145de38787c1005200ac1fb830d1dc1)) (q (ReplayFast.packedGroup 6 0xac415791210a223a0422c891505a61b0c94f531588ca0dac35284fea627048c264930188ca4c0280bc2b5055e405c01c5311878a0a1a987c3a504f14c3636492f0a61716c436485dca22314f48885309a1da08cc97ec7210ece4bf28cec337233a03a297ac033056a0acc380872910b1425611b92f49e5704148cc8f2b21294c1e12f9252a12b0ad41589094a60b0ad4159911ca6070ad415986fca60314a427c52fb856a0abc830846f25f54bfe28c844aa5fb0acc15781d2a5f7045c80bd0170e39416e1f5905b0071000e36a8002986f314461b92f9886e00cc15a82b30dfa1f4c90352f78192028a97ac2b1055e043c1df83628a03140474152f38866100c1fb512589864492978c4c9025213fa976c15325d94bbe199825b044d4bb6267812101d54bae2d892e9866608aa973c7f91fae418283fc56120fe1432792cf2520d9391e3ea91ce9c83053c17e4e398a7a422a6dfc8410f3134ce00b8228999b0ffc75b46db81d6107403240419c8233340208dbf0db634cc71c907b1c8d392e8e68eb69c7338e423780551c7249547658e4a8db738e402a84051c8233340208dbf086e1b6c0968e4725c747342e14e419c724b8c2028e40a5c74b8c72052e5873e07b40568774a5c738e4970d1c925bf1f54797925525bb306c01c87d7242f3d0c90b52db8ebe1ffc29052d981fa00e296ac5b12245010671c8055080a010487c8ccca1b7194486d4feb8b6241ba769c4271aff0f947f540419c8238e420292d51c8e10ac96c8517098601046bf812709f237ce2329255038b1ef438b8fa88083032471c808101ea01042328ed324a9010671c840525aa391c21592d901ea020401a80c90986145c27c8fa90e1a1c4c05c86fd0daa028c02081c50092006c6f952d99c7210cc90692d78fae3d0c2028fa8a5ab3d8c71c52d380de3e328a2c407088d3d8e28d840508de032408691451ec54b46064911381ea444a92bd25710714b3e93f902aa59b1acc3865151848e4542965c5b70c1e3afa964c24123f748c401d4e4d9e86392e3eb8838808314f40798041024e35fc01a80810dfa028c0d482bf038a07946f940e7885647ea05fc0e7017d1b6e02a86db1c9639346f9843708921f547978eb71c7139367f781b1083208a402a8e17848e460a36dc42d0db5216e20083f48db743ec6f98e3921ea385c107802b0e1e1c347978e8f1d6e21647258e4d0b56182c42d82330db5216e107802b0e1e3cbc75b8e4b0e1a3a3c42c8e4d0b56306c01d86db999a10b487185d88d1b060c9094607873a1a34195885b0db51806303841f0c013bee31f8efb1ed94b1e0398ed08f5f120c28643978d0a1ebc1cb46b98d121ae27e9c0fd02023382476c8ed1fa54b1632e8f52a58718ec1878676a5833b7442652bf89e20e0a95ec1ed04291ebe3d786b68c7f18fc16152bb86264ae632b82cc8dbb1a1436e47fb8ff620fa71fc43d1c7d3a1e74381d2a56f14a40d052b58d1a1b72452c8a500554ace18a865b03b20b4288ec70122394ac629e8702a5534aa406e52af874e0f72956c3190ca20b32359c43b0d654aae7ec871ea553101c02952a78cba3c0a952d01f0b954a8e878803ea5431b242ed529f8cba13da94ececb08214a6e43c80189fcb054408f8fe5008e00342098064a533080c13c52979c6a08dc669528784620e628aec1311fdd1eae3d58e1d1ca249ec201820f22ba37e469c8fb30c25457672884370f5638748ae84491bf21f4c7479286a52b13247b852938d8e18d27c2c4c902523e12948c2fd1d8a0ccc113528f841e08cc145521b8a3a0f1490d4085810a02b406e5211a422151a946c1e50b060772945c1091b894a26162822103b94a1e42c8e9f1cba49fe1238fb0a00721641279002a4f344f46fc474f81fe05041df80c90e9d16d67a686c10d8e14a426184f908ea18d42da83e721011d3e3a78177222a014a938c51b089549be1928fe8a4b7100c7d4522d8bea184a90cc3c124e140e604087330e7a1e8405280e106d2119481c5215864208927f3c20f1fcd41ee220907aa2bb1eac70e8e51227b083c93d507b82b63efa165c317059540862db86088f5748b43d54e3fa50e3a7a3d5ce51086611243d58e3e985f025437f4ae1883208b2508c32508b11eae7288a1119a61eac0968e57023e361425e8c2f1c6a2b843078e5d1cbe10d428c86b1088a3d5e81084e48f572844669807315c21eac93f8f56a04727140e489b2985f2b845088cd30f56394493f8c2f00e604ac7abc7cb136626c46fc81c90b022712617cdc5185e04c472b8f570faa1cf492d8f751a7130be6e29023000e0324617804b134a10ac72b84a70a36270a617c06f1a7210dc89681591f523614741870d227a395a570ca1119a61eac728927f01e62b8409e8c2f20f637140868e570856012c0378d39086e014c7a78fa8a0f704f403983d51d260a848e48e57048e1f4c0808e8f1b0a01440a88d38985f38d490a811900e630ba811c04500e6472471fc1591b892b860798ae11c6a485408c80ff1cae361490c904695c303cc71f8dc507aa2b8271fc0f301ea04346c28e57186b1b4c619c42b20452b86039819d094e068a508ce51142234e421b84490faa1f4c3eb8c1b1d1e3d0c7ae8dc5007203cc0298029027a030c08a8e3507aa4a3c0d04a8b88460062508ce51142201c45454a119ca2) (q (ReplayFast.packedGroup 6 0x134e2698850898f2d8c99c84c69717109427e4b63855a2d8c29e815f16e64c2498c823700761c843d28b8a970f4c241f687bd1d963f5c3eb803b241608dc6108fb317752d8e5d082ad0a7a057c5b18b7d97e24c242ac8bc896c71b24214853d02be2e1c5d98b630e3a3b2c98e4b638a7a4c2401c8b6301ee2df25b1c55916c52ece29e86c9085204a426492f109fa119428b83f11d961f5c9224b87970e2ecc6328b64976b0ffc3814bb3a5e211949984ba182be131c8d24b8ba12a2df62ac8b7e96e714f45f192fd0ab22ed2263c2ad02be131c99f853d26124bec99944c7855a14f40af9341261249a497d8bd0855b057c5b98ba108522e2c60b82ad00aa08dc01d87210f4a2ecc5be42ad82be2dcc5d08b8b182e10a415684c7046e00ec39087a516fb4cf457cc23705620abc352836b06ca040c1e08b7c898f10a457c85b10bba1b0c26386bd18ce005c2208eb4898f131c8ec8c67845a40c411442ad82be2dcc5d08b8b182e10a415882af02461324156823700761c843d28115262a405a156cba109922e2c0a8812301d6004c003814f02be2dcc60b8429055a1c74765852d09f2119492a42ad95f20ab48768bbb1db207940f083151d89305e21482b505622f8c5d98b65020600e438c8e8d01b6038409e84b708824a7a5d9c12309920454980901697172dcc0af8b8b17e201548918b989717057c60b82b1055e2e2c11b803b0e421e9484a811506c60f045d94b8b97163d7460d87d52556010260bcbe3170e043c018930497432dcc0af934125f6305c11b803b0e421e9415882af022a0d8c1e08c6696e74c2c5b94b7987d63d2c2264b7397422de46208f2b268a2dca5bcd34525f60ad4158803116f203f49955345824205448cec5b123394d0e00980e8a6834bec5fc533f96ca3cac5fc4ba197424c2e214930aa67b16c42ee5331970e42a6084901697432e84854532f882e4bae21285dc97434bec9758ba0a65700e438c8e8d01c2101c81e52eb821200e460d87d518ce4aae28f924587fe11328d2d2fb182e2fe45d09123846e4254955803aa1534bec620415f8c22057c16a8b4b05aa057c8548b41080a448c29e81150e05448e16a815f25f64b545a950a98c22057c16a85b125424caa7add1a50071331e220815b00d13146005801703b92f66220806a96f70b140ef4af78826107c2ee42cd8cb60b32401cf5b2151074623a84fe82cf0c4c957415f8b620974114800f045618440af806300ce0a9415383a70826088c99885db0d2e463c0a883dc82bf059c308909304ba16c403881d102be2f245bf8bbb080a10d408791690e062f4429e912282bf16c412e8229001e424c308807103a208ac401815f05462bdc29e92fd1716101457ec1090e052bde15785d90bae104c2148697257601ac8c48a7d15ee2e2c08d8ba095ef043c0888c1690072e645bd805482bf08240af853d1005057e0b3843504ba424c308807103a216c4114800f04560ab42ec85d7082610a434b806b075a0d040af8e7715ee2bf4202916883a316c4115925318a214f45ec82a3041207446638bc883a30acc157880303a22e645b9876701ee1c8401c4bd9855e0dcc1b8836f0bb629f42148bd8998f2dfc5b18c65880a03dc3814803880a200a628c2af0bb2175c214837706f229f45eccbd916ba3cac5d04bd9822203dc5bc480385660abc66341678c2216c412e8229001e0ad4159803102ce3e341528c510412101499241678c22424c2d8807102ce200c5ec8bad18422dee087932e90070974114800f0456200c73f81651d01059e308825d0b620ab4929816716f63cac9508c6482cf097497586110b6208a40da800f0886471c73f816724894cee2b982a2a67310a4364812f1e99331e66381d0a66f03f406d533587fe4c7e98f91c8a66715645e853318b6209742ed822b06e60a9a997c0390e421e9415882af047a4bf4996c36b0a7a1a942eb532ba5f62d4a1cbc6e9072d098621d82609e6b03d479a4aed81f62bb28d1c433234502e620280b88e8303f43a04445886a11127bbc0311eed216e21d885a9df70c1477d53298c7619e26eec23b1bb91c8e0388722a31b0c4c8c6475b85661d6a0d6c2b303591d6615987588e0b0acc3824833855e20ca346c3a70d1918fe182863e9fcb01b47f2531b80e649aa98bc43b07ed4ad61ce92b4a36710ac8d943c986ee0f228c8c3052321118e2658462a0bf110c82f5069820241a27c9c4411f254576215915ca54f0dec95352bb86fa4aea97ac5b108b143ae2dc90eaa3af0c5c8eb48498b6621225accc3716b10b6e20f85da85ab4c5c2d882d505b610a436485db0c1630dc97a92f917e10b6e98d82d5a62e16c413d861125424c5c1a185bd25f600cc16a82b505b60acc37e87190e1a1ecc01d932907da00ac12281c900564ca62028c40a63b0ffc1f6531ba5f62fe497d8033056a0acc21d86fd26361c6412390ed26394c9e98f8448a54310a495053258dfa1c3401553238bba0eac361827905ca0864990c2cf03bd4c7e7a583eca63700cc15a82b30e021ca474f52fd847a4bf401d5317a6364c5a98eced917a14c6e01982b505661bf438c91f4a62f4c5c5f192fb182e10a401982b505661bf497a8719186e43b484f93198ab22eea98bc5b125f6305c21486110bb214f401982b505661bf43d9922f07d94a7e2d885290852) (ReplayFast.packedGroup 6 0x311c6c5816506690c9e0179149064e1f3489c8dfe9d4b167c50840e1864a038271dc5a108721e32418c5a108721e423e6c1c5010203d4064801b006a0fb429e8fa90e1e1ccc37f80a303523ffa193c7c9038a03d4064852708563adc1f583ed17922f34232847108d614fc8e2803d00aa08e41df8fa90e1e1c3438990391d2a1d5419383f502ee1f343f792408f9303548c4402f9b9a00bc89c8e628ef704f478d47258b861c4639b8430805f373429380c90e4a39a49828e01041e00bc387870d0e663a543888d8d02ca38ec23d92248e231c446e647258a4e10ac6278c4b1f521c3c3998fb31c02083c3888d8d02ca049c07386d308ee11d400a8ea48e23032407a8081005a02941608465238a015222bc7550ef5103e2f48401193e07142f4840119b632ec3888cdd0b424c7464f83ed07d6150c29f85c308d633642938fa90e1a3a54387873d162e2c6c912906508f6159471d816508ae324c20784c101021f240d686fc8e2317a464f8401038a17a403d87110802336c75b8caf24ea1c3c39e83ed0a7a101c2218c2110921c9458e8b19193e170c66c84c30a4e115c7da88310a2220b473e82fd03ce1a042ca4457827a059422b8c92a4eb10042f48fa9193d1c462f48c9f080207142f4871108fa3362388c5e91976327c20080c91f521c3438985271d2a1d541fa847b1c76337c09e8165078a324c07a81768bd310042f484330e2249d498493651c963662984c71126124d949718daea6cb4b5c22453098892149c3ea8f2f261249529aec0c9017149d638892751b614d6e8758634a61311949ae50cb88661f543e987d71e5e3a547a1925507da0fdc865802a8e2349d49b2918726d21c446d0936f26b63692388d36926ca49d49b791871b4a482c3ea8f2f07da49543e98f410a7a119474a85a108562e045c2927b20ca08242b090eb2612184c2ca867d094a1c4427b84f90d4a04c42e582391b354dbe2f08839086649ec3ea87d30fae3cbc74a8f4324aa0fb49b6c3f507ee479c22880af101a20649b5c7ef08fd4da641c87d51e5e0fb429e935ea6cb49d49b2913d1b454d9e28c8dd8a6cb49d49b2920b1f66375a9b2c7d50fae4d8e7978f4307da00ac9a0c53d26814d8620c8ed6836706cc29d535fa68249ea9aec0e723114d6e2e193599d961f5c90551bb806a46ea06fc13d01bd4d5e11c86b526ab16842e553518a7a4cfa9a0c209267f006c7bd507384721ad40899072a62b212431a530588563fbc0939188a193025437e4b038a5e43242b345e9880217a493a8b028bd310049a093050bd24c52982d341080217a499f9304a69b05649054c65902e21122f4c441269a4cfc652840124161f644159341086a168403d8c65048e17a4135826f26a21584652920b0faa3cbc1f6853d24f6082434086130b294d46580935098cb482c3ea8f2f07da14f43eb8f431dae31949a9c41f00cd4d4661082fca69b01ec200827326994d3e3d3881310194d362218067000a003c41c927b0faa082479783ed269714f40f05349902220f433c42c583620b140f253479dba11fa9a0cca3267f100493a5021888619b4337827320414cce6e793311b3d46ee25e91baa663168498e532b8a8a4c0298ec545046a410a98cc4a7094213da5bcc46f16f14c566548eb726273b2c3eb82b486cb0f043578364a613184c2cb439984720e62982cc97230f3adc2a282351d96461c82153018b42410a97ec01303b94bee0b28f84886303ec064808108613c9e11c8f269ee711040b28f7301e1115e07a84568feb05f43fa84e88b9f3f6441185cea5e3149c073517d8b4245f219ac4cf024a3fd4075833501164aae0f38538a10b0c9484250fd885604c487e52a3800202a294fc42b249b049c7f740b7816e022c3695133885644ca8a7c1b1229d4626261842b0a4e110400d81b122ba3fbc02491891c7614443d784811d02024422c8423044e016400c51898362017476b82270b7646228e9d1bb0fa54716293842b098604c427c41e78432079a8d2c127099213fa8a7c337044d081e2b58206a24711bc271511ba2360a2a7f0c337024a46848e28fe10099446e7a08778a1bb1e5c3ae50a9899203b284ac545046a1722818d01709f21b1c388501789fa474c27d417b8a3a0f0c0bd501384ca01a41d382a69e5703f408481171ab13c960ed911a9e1b077c78782aa8a73001c29c4e31856e0aec0f24c65a1ba3fea610c01f229d305e25e810509c930461ea838c97c710a42eb924d0bb92f4608b81151b712ece2e19013010d2e861ea804097170f5c11182aa970f1b242eb4b7d9e4a170a5b9ce3108912d8e21486c917164a825a9c42918210b6e20982da969718449234b418b6209741154b3f8b6209749294b31857a0ae40774af99b4204146a744c78076306c16ac7d5056b0ffc8e442ad8a3e01020afc15f05aa0ab459f8b31168208dc15a8b4b0b6200ec39087a525f62d4c21484c715f2177459bc53d2669131e97d8b53167e08dc2634b31855a0b5415a92fb26722d4a15ac15f05aa0ab459f8b3722462d0497d8b53169610a416a82ad056a0ac43648b63166203dc01c87190e3a306c7468ecb0faa130c07084070b62177429e844b07e2145c7864b63a5e2119485444c7856a0abc9898115254602a2156c15f055a14f45be84c7055a14f40af8b7307fe2e1a428c65b1ea5))))) (q (q (q (ReplayFast.packedGroup 6 0x388a877ce9517e22fd42d08439244a38c423d8f651c4513967e0868721b2139471350d99f821a1c6d6802f21973d7438e8f43219310047d450a98a8a1722846c12321512b560d8812f0452106427e468795aa00bc11d84011d7a14fc2a190330e3a3d0c750820d1e66456438c908d20661c747a187191d2a1c8428980310b4238ec8dc906508a61a1c3338ffd10bf0acc42f508d805e100479980291d2a00c47fe846b018a06b438287ed1026159c88c508983e606b281ec1170d5a3dba812c47b095d3ff6864802895ab3f040178401216e380456a8e691ffa409411b80551d4a363481cc03101fa020438180391086191c38c8e950dfa41940f985310eb31d644038548a04b00ec38c8b7d1d2a398c912847b1ec93ff687c8dcc95ab42dc56a417d878a05f2060c48301813f061ff8fc09fcb194c2af4fc1a5c200ba770c7bf266a472477087d7242e0faa770c7b30f7a3a5438b92f30056479c18681c91dc13e863ea87d72112432a7c4c10920793e0621987729e3704bc27d4eab8faa3cbc96e83ea9d4b05445ec4e7586260bf2522d23920651b6e9a59334889b147c226438fa47200ea083c01b24d5021687780a8805f1004017405b8db63f9201ec1511cea12ea017c38f005e016c0368ea51e3600f4042800500361b6c0328d651ada110c75b8545046a363c3dd85132215021601e8ea5005e016c036838f1fca3e846b68d8b1f123e0201ec02f00b601b45228035005e016c0368ea5071e3e847c480851f8212f47fe926b00aa00f408386b5047245f47018eb70f723ae47554ffd9bc2389c75b8e3b0f653f066ff8e652662388a042cf89005e016c78d8ea5071e05b4027808500da49ac02a8fa11cca388c6238c430b4208e40248413208601a4032853d04de007c0f3933e9f1300bc02d806d1e36110c7e04f819b1e49ac7c04f838f6644fa78dc15b005d3a96017805b1d4a01b45224ea5871e00bc02d806d1fca3e846c68e6309d239a421c80810202170c2378ea50f72380436a80a9058249ac02a4ea5897a00d42e187b31d1a1e34126cea520d1016e017838f19b632ec02d815b1e36091c003816d009e11042958f83049a33727c1c02f00b609cc78dc0050f8b11040ad806a80b70e3c65d8cdb005e3c6c66e805b02da013c220815b0a56445c663800d048e09361268cd91f060214649405b80b6091c02e80610f892f6692783370242109407647c5871e336c78d8cdd005e14ac1268cd90f8a324c267850d08f6170c84692248f8b0e3c0178cdb02da013c042424d88723d94261847b0a22489436b87c51056411202dc38f19b632ec0178f1b19ba168498e8caf02b62f64006805b049a324c81b8cd9229e3e027c1d2ed1f033c9c02a424d8872168458b8b1b009e00d42958f8119b23d94261847b0a22489436b87c10f8a1f1c797883110561c5c1f684c1097e179c822802b0052150c29f861b0aca093410980c50f253e060b680849e4f16842e18ecd1e4d3c6e1c7802f19b632ec8a48caf19b62c7458c816d009e056c1398e7f0022007c0108b1f085e33640428c931092110c77e8fb9067e0cf4268863505fa079c2ad8f82963f008400f800f0a56056c42484431eca130c2408511105a1b7c17e81e70c6a156c7c04a438bea17f42ca477b810e1dec834438f805e290c1c74a5194a2170a521c06d148a290a36dc005000e01b40a8811f0db529463dc8eb909c712f4237810109c529160029116948701b4024841324d63f940ad852b222e003c024841708321444116869d18cd2016338866d0a1d13a60368273198d0e3e202838f005e13a43f8ccbd0f9310cc971474d8a32113233fc2fd03ce19fc2ca438f886600bc3e4842f100a004422487d71e86479c0158213041a11243ea8f2f07da49543eb8f430fa63a541fa874d0bd211ec33480af0fe217842e18b1f0882056c295850f0f2644c41c786e2900b10cc01784e508921f4c74a83f508f611040ad852b0a1e14347c988018d361b8a3e6c51919d11f26274802e8e9b0fd48f380af101517a69b6927a8b5343647b245a78b4e16a2274cf6508f610cc90483f489cb11047c444bb82a240da243c65b059d103e96282cf0cae13ea017c4010bd2103c0178e251b5a121c6f08eb70a8a1eec3dc85131d7212ec71184e9047e044c35a85cd081a139428e8e2889d301543928fe11ad905c611f80c90582042c0b88eae897710ac25d8d6d02ca409225dce251bc23adc3dc86d5097603e607c80c905823ff225dceb70f721b5402a80c901ea020405284652389121e0178dad260a44e47114335a6820fb20eacecd0b9905c600080a2805f05c40178b9d1732013c0ea8dcb0b8611bc3dd87b90a263ae40428d571fc2015411c86b50232139c274840d097612e47e485cd0a46150c29f8800810b170c3dc8eb90daa1ecc746846f0202020425e8bb320d2029427184e7010a0e6c356814d0a461d3440241d583aa4a7c3e48d5683ab4ccc6cf8eb70a8a08d410787bb0ece075416085b704e643f402a4327a5f601520b8c02f2292110419383351aca059426780c9227237fc293812701ce1434243848b148a29440b88a42866b0c9c0e2930507da14f419a8055077e00f489c87cc9c633a5474c878c8f9b11046c580c9021605942678fa90e1a1c4c74a875507ea05f423d85170a190cd689c801b1c62) (ReplayFast.packedGroup 6 0x4dde36484290bb94dd601591511d3d4dce9058d48a6e318449b7c5b125414db69058d4aa6a738040e488a4a663184485652e19a96350468c92cb039215840158433104a0fda94ac611170d49ae98b920321fe40ac0fa8855105e4902154c2fd04ce0aa41d4860484cf098c13352218cde19ac2cd4ffb856e0aec0ee4fcd888205940324fc3827a43fa75fc5b71d7d3e0676587d7239d099e13382fc9e8f00e4770cc1b1c8d3aee307825f054939fe7a391669ceb04a494a4cc786de0f725e4ce7705492e0e15b8e7496ff097c7d34b1f84be3f3257ed02d001e39fa50eced71ff6107c0354a19825214e436949ff821200fa1e5d0f907951dce74a8718879727fc82089ff03720f2c77084d70ee6373c26b8b9d173209ec0188ebd1e6600ec2a1853f0e421c6438e85131d2a38ec7a1906508a600ac0148565061a08546e8876926aa1a9c38549ff9dc2135c3da8d9e8ee7135c5ce82410486367c02a904104ba453c6e78b1f1aad081e12e8ed71ff64d4a010c021040d170607e8d4e879717047e1803709ae01d497083cb21f200ec3da84d704f62e645ce926b0ee50f2e3da824300aa331c10f82a50542183c1e58ed7036216ec11386e306de0dcc0ef85810afe286c50e89ff14321b9477d45c195fa485c57e84370f6a3f0c01b84d700ea2dfc10f82a50c1e473c97c87d50fb21f4c3eb8b831e5e20ac7478f4307da40d42e085e717612dfe3da84d721f22dfa5c1c4370faa1f4c3eb8c1b1d1e3d0c01c805302de00a25bfc43716fe2e0c5e44afd9f8600dc26b807504f63e0426b82432442087c15093310362089c1d18afd0a7a3aec0ef53319a06453c3df80fd19d93aee1b78eba9f873b847e192e189ae43e468352d98d5e0f0c1b64ee184f63b847c0c6871f013b8613d90571dc148863da84d721f233fa663c7b509ae43e46cf480190021432401c6af26a909960388cc704ca14ac0ad8805222e00842208802a2e70c3c9104803a2c2200c1eb9172a4eb1f6490544d7a232135a928c53d23a70fb489fcecd22114466038825d198d43ce038872307aa0974150506da1e641b281ec5a1207943f63569354a0d7097c151505587aa04bc1c34d318f721b540554c73a2c2069a26bc40109ad2f761bb822c979b41ac2e140e1810203825dfc51914a12eee10b825905412d6e08a805496b319b43004ad581fa33da26bc7b518e6090c56a8b591a2a34445dd920b16b61f5425b8c1b1e5e00e41f5846509ae03cc68b852d01fa13e48d08cee977709ec7704b5b8062474c9054b59977610cc5dd91cd1776415c10f83ed0a7a077c15b90b115aa2efc8208b5b16b235225dfcbbb043e2b546398243008241046984bbb843e2b546398243169a2d4487e805516b21ef47eb803901fa446467b4b598a5a04bc0d883ed07d614f423281df25ca0ddc11684190b7240c256acc730f6a2b545ac843717ba10dc1218bbf17762f268e787d30fae3a3c7a1903496b310ec12180550f6a2f345e480311ed6306c797803907da0fac07985c108ca1e4425b84d71bfe14b407e84f92342359256ad055043e31cc121827b00aa0f547e182a30c1e10ec12180550f6a42c40d88ed7229e089c20c84250b7216ec15c8b59227e14b40978ad509f21b1c2328475108618d407e8b76a27f31146208d8b0eea4b625accc55266a2d647b5852d1e31436642f86fe9f87091c7e14bdd87aa43bc30791cf25f21f543ec87d30fae3cbc4158e8f1e860fb481a85c10bce2f72848cf2f0fa61f5c1f68e8f1e8649427b5c70f0e4e40d2639c7b518e63dac1c78d149ed70e3c639803b0e42144c799846525c2424402a8b7d1ed634fa848cc7325c23dbc6a24c7380761ed413d8c73242e2f245e687750ee531ce10f8c7321b2485c3da827b24ea183c84850d9843e3ccc232803b0f6a09ec90b90910c1e436435286ad25ca44fc6228c410ee94b962968f1aa1230f5401d87191d1e42441514f6b8a5a3dac78d4c738f6a00ec38e8f430e323a3c13d92dd00564cc48209275086e1a1c74f805316b231cc9725365a16237fa9a5d0b11ccd4cd68588e64a6670adc15c8382a663485c02a86af21b1437e2d08f6ea0af3aac9054d318b7a34c490592650faa34b460d8f2f0a5a00e41f683eb01e603f429e846519e614e40ef84fb21be415a98ec0551edf04543578f6e9f033e0401d53098a7a3dea97dc115007d1dce21d8772a5c316848208d42a5bb00ec7e58028a1b300ec7cd87210e32144c74790d90b9549d662c8c5d1cda49ae3ba803aa4730f541555217886e2dca904c15302420cdc7fa4775887a1c6438e8e8f1e86014c74f8775005145261238ad4a27f2df473244d389a603c288cc15317b143f68588d3ea1df460c12382a304124a027acc13d1eb143662cf8ec71d3d416e09e824700a13fce09e81a08eeb02b41cf82510ee93f062a285cc9e33306c797905a97ef11dc78c481f8d5a207a2f3c6650cce179a5f9c4c9025213f2044c22f1fe60222343c43516e513962948fb6805f43647e0868717ea389401784e50482090c6f080551f663a947138d6d08022c7e018808101fa00e438188430e32150c29f846b1d2a38ec37e9065098207cc42f44e59f821a1c712802f09ca378420087b489cb00bc01d871d1d963d0c7e086871c4a1c6486c8bf717e600c420090ef1c4e13940028b1f16fa)) (q (ReplayFast.packedGroup 6 0xd8e220912083a7074c6fa8d9d14ca32b20e9c36300fe100c0e98c9d019200a47a187d7089a335a0e9ca6503a6370c5bec1170f7d074e308842903a62d6e9b78db486c70d8c6e08c9d259237121b1c3631ca2334c532c40321f10d8e1b189ffa1f24d346674363880627fa03fcf7500fd070601a80c90582020401681bf000501fe03f905306c6100416e8a6516b6327c6e5803108de045c5be81c1167e02046ab4b5b8802432c89c8cd894cb100402a8a65193e372c11e8b7c94cb015420090cb19b2032408582c108de34c42e14367899e0594075436380fe414c20082dd26e210a402a836303a6327a001c00321210d8e02a842908020d8c08582c1168216c419286110bb61a947d48cdf0e1e0f0c3d0836686c710045ad93850e050b766e690f919b5074e308823d1e1a2ad40d4853d1d0d01fe7ba90531ca2370466780310192042403f8e4f22ce1c6438e8f430e6a009c82680811b022cfc6678dc10212015409d823d0582299203fc61105ba135408480c9184e08f492c82c10e421c7438f87670f4a3d0c39a8755004e4244055820b04220004041807f03a6191c72a847307861f940bb926306c5207e25e80fb103d0da63578368a0a7414c970840107964a12999c6ad22114b86970840107963dd465752e18802071475b5053a0a637022e7c5cf25b1299651f82cb14c94b7619b813aa0a73dd44ffc0c91bea333c0188241021227fc38c871d1c763d0c39a84b7004e413403e80811b02414c958c3372479414e1209052a5270c3c10a52859eea327a0b8ceb70f721b542a281709ea313240948f50a507195c16951e3a1a64dda8d1c51f0895467647781cb11f5424608582c10145414e02a90df1ca93fce12182411bd53dfe16081d29d0f04541608e87007d30862208c209ed74d6475b4f0d84ba42d23b2c6d50ec935e607e8d7895f3044457c4eef815e1f9a755c135136539fe73f91a29c8b020499b4bf38d922fca696c00103a52f8e3609292970f072c4194b638c4a3bba1b4c3c306d12d0e26780ee843b096c10bc21d042e0bf257dc5c30f723ae436a846f17660204271813d250602923acc1a90df919861f683eb0a7a11945f142dda6de0152122c08f01dd07f60fe820105f9026675583cb04f602649a980990eb22d0c9b88611216209ec1e5933301fa362c0798c4502be16c48d093070bb24cd429e843d1ed60fb204cc75916860f2c13d8099048a0b7499990f917a109163ac866102be0f2c13d9333086e42c41e5827b01e603f408a8d79048a482c722902d099e054c00980ea8cc31d6416ec429086e18440af83cb04f63d1c55a80f3022a14f412283ed23fa3dac28b866115f642e204cc759168600dc04c8075013218445b18437079609ec9ba83ed07d614f48298ab501e64684795409987aa184401882dd01e63fcc1f5809d013200a48f1870f048e1bfc0d490b4968b184410f85591e1a2d2a5a1c61121622d0c69f842926e22d1402a4b43a16218445c38b431efe34b49c187029a5b042408a8d0296872e1c8588b431a5a08f48fa8d17183641043ea9372968b04549bc4b43885218449bc80fd022a33cc5a28b43085218442d88ab50bb615442ab86bd0c6a023c7d0c153206d2e1e8588b8726e23dfe87c8d08970f42c49b88b870072210c38187190e3a306c74a8f430faa10cc90585e8970f03cc07e8cf902da3dfc8ce4b63970e4ac45b148a588c618d216ec437114a00e4104871905460b667479000848b1f543eb8fa11e5e3d0c16c82dd07da00ac0e482449f4342443ea4e318866483421980310faa1f4c3eb8c1b1e5e3d0c78b8fa107da0fac718900d8c8e119c2d34f51866e4a123acc75925ba0f2c13d8f51079609ec87c8dcd266610dc87c90b11ba62ea45d28f6b01fa04541f58d5b1b7602748068ae6a5bb0f2c87c8d0a8eb31d64755c3cb006209ec01d8f330e321c747a18ecb07da191c7554f5180763ccc38e8ecb07da191c7a1871900623aae96e802b061a3ff45abc1bf27011d665ab83cb1d561d648588e628eb30f2c13d933307961d641ea90b1022a390a3acc0f3086e00c47f983ed07d6191c04e809900523d4438786ff0a62070c0f887589d570f2c13d8eab25c24d4e02a811526654b861e5827b25c24cce381884320a700e438e8f430e32191c01888a500523ff40e49052a5c310dc1e580fd022a35ec60e8c1f099214b47b592e107d53dae01887bd1e5e1c5c7b58029005606ec0498706a5c303cc0188465013a026427c80291ea2106438782470dfe47a60d482289d570f2c018827b1d561c0c42180390c8e1c6438e8f431e8e4d4c45280291ffa06e4829c0cb2701403609e8f849fe71ecc3de8ecb1d1e1c5c3eb8ff29d5704bc1ea93330796303c62780fd1a963632607d1cf0faa303c3eb4b57879635047558b571a5e08f468c904126d9352e264812f20192d5e1e58d412162351c0978eab0a5a2d5c67d80fd0e06210c23290532416352c82092e096af04bc1ea8b5716aa1324806c33723d203bc36086c70026023c806822ca70f3474633520f8d620f0c90753858c224dea9c1c53d25a94e060f5853122d94dfe10f8f7a8553471c15452b181e64ac29bec3ed26f714f455a5379a5622ad25b1c611252a2d8c29e851707da3d2c8fe53758f661ef4747871726e93fce014843723fa014c06185171fe5) (q (ReplayFast.packedGroup 6 0x41a2872c1251fdd4306056926324654246333852f269d415e82b8237046637aa82bce0f047a377a803c2db0c09323e6648101191d3ed60818237007d05f628e817c88bf01cc8d940bd88be02f40484f73824e412278bc17518493a0e8c092f298db0ea41d186a2968f05d459284d7168e31b43938c1b007600e412180f3070630225a3c175164a135c5a34c6d886e40046364c6f9d06460a636c2bb0572089a630cb250b7a05d4618c62d0c460ae415b83d5070604bc365838497ff133c15c82bd18d92f9610f855903bd2f5e82c8ea2964b2c345924b5582564972569c12315a52c966188ba318622d545928405148e02625aacbd717fe2f947ba8b5487070ae415b838297cb05d45eb8bff00e630c421b8be50f661ef47658e8f0e2e1f5c02991e7241a04f40618517033e04b46374be582ea30c4202925508ca2f9409685c318c12f962e191ff18c12f5e618840505760adc13d802f16aa10dc5f28e9f0e4e1ca47978f4307da00ac29e8209041e401c5eb4be5848e093c5f24c6f98de1464630438387aa0e0a741c2bb05722d9a636c15301e1291e15d82b904ba089a0bacb0d02ea2e9c5328a4682eb05d45238b01847647ea523ca4724ee2c025fdc2bb057243925f2c2bb05723e9c6364bb788863ed2280ce7d0b35101e28d850108de101c8d34a4782ea09ec5238b80975f10148c34a47961a291a5bfc3bf11e5291e17082ed02ea09ec5bf822505de00bc5c98c31178608d410780d30192291a5d1c02f17012dfe00d82bb056e0af40f281dd0b0616245bf80190806255a5bfc01b05722dfc5c6c0491713106422c4b7f82ea09ec15d82b916fd2e0617682eb05760ae4113822d0b6e09e25bfc22700b201e23bbc777073105d693b817483a7006c0e94b67848e089a598c4370282014c74787d324e12b8e15d82b916fd2806747912a82eb2b8c0ba8a0116622ce421b8b93080a2e045b392e317452e065c984050576006c5c08f6b205a2eba5b3cb9316be04c45c68ac903a62e02564c5bd0c62188c15b81b9058208fc2a2855f15912d7e215804c96632e9c586c2bb057246aa571c17514022e4c5808a9587fe0262500c17524ee2802503cc1b1e5e1c5c78b4a019eea2c043df80f3022e03f45d18ad316bd27f613484430b56183430149ad824e2b4a0bacb8902ea2cc24d5c40302b23a0a4d4c4cf1ee505d6293817485af0b5c1954175971205d45868ae322061f54219844a82eb2a5417582e1135a0f645c482ef057226a45048a0702ea034c4d549a9952a0bac17089ad07b22f945c482ef056e2d9c50089fd02ea034c4d44b67869a0d144f549ad952a2e2417082ef135a04c45698b6701a603d488249ad97122fec28d8a9517120b8417780d3019226b254acb89152a2cc65fd8f6317d52bb60408aec95cb133c0928b3095a713245984a9595a62e2403d84c30c62188c098915d085613f45988bb70d922d9c5f58c0317fe157c07a851f0a8a2a52569cb8915a62b8e28f8c0295a72f9417582e107b22e2415c82b718060f0c5718ae5069a2b4a7fdc42921821b0c2eb4b538aae2d4a7c4c24310050ee61dc8086943b043466842c7858e156c0ef4a19a6aa144c3ec883893ff46ec3e946a987fe0f2a2cec5a124ad103e1208686864f107427f41d3843e3fea0bcc66707ed01fe7ba89ff03a6327c0648ccf080201fc29e86a880ff27fc0e9807f064e087c64f8179021603d402a8c9302ca28620bcc07f03a627fc667840102f2327a103c317081d05e610f80c90bc209740d88227040e3b5c50e869f00be109409e8fa90e1a1c4c74a8755244a05e423d851722f50c9e4ff81d3193e33648a08cce85bb107c293848122f5074e0e9807f13fe10041e5909305b9074e03f89ff20ae074c2ce8e511f123d743908513064e14f42a9855b184a30a488486a504ba3b5c20c85bb0c6a11d489243279eba032410f8e550e3e1d5438c8e8d021209740d88a1d044e04f419281771c8a0f0c1938d808b3b0ff410f85590c222d2c94a859c83a73e244ff807f1eba1c8438c851303a6424488e853d1c9e4ccc72a511d806238ec10f8e4f097a36040b2825d143942464ff8e50a0af43e47c4cdc113ff27fc03f81b904f60ffc905927b0faa1f4c3eb8f2f1d2a3d0c92a92f3244a479c23585650196031410a93470ed1309e1ff9056967f023c23149ff967e100c4ff4b3f993a299403f81d30806371434382430f7e36d407e825d229e35520e9d09300ff074c03f8b3f1b3e432c6574b3f88720ffc59f8c971f523d0c3eb91a319692cfe7c483ff0796368c30887bf022a2cfa03fc07f2122309c0e9911d07fe3dac1ff84391f523d0c3eb91a319d149661ff87d50fa61f5c7978e951e860fb4979802b0a7a15841048594a23b18441ff8439019214047d480b91e8614f43eb91a325aa3392848cc2703a60ffc8488f6b1945424630883ff212210a455a853d26b20fb2848c3ff194249946534c2783a6309c7c4c03108723e22613cc2703a52fce2148bf2984f0ffc1e58031212208f46138dbb04ba42c46e98f511ab603f404080390e061c640e186fc984f184459fc3ff21622cfc59b92d4967f00c46dc8f0d167e06a46ac8f2b184d424601883ff1e6600ec7a287190e3a3d0c765905387da34c60df8ffc984f020488e45cf888a407c87e444d82160b0411f86af0b9d) (ReplayFast.packedGroup 6 0x46547e28c1ca32b1ac43578e56a31f19b41d48b82a2ff0e94337820317052d0e5a1816aa2d706340694787822a03fc3c3516595422a0c1a98a6ca26f137c26e89609f473e8c1654a1f89be137450f4f05a52618e478286749f470e8c7d19212a1af1a5c8c75089a0ce270c26c89bea0cf273451284db1465406618787e69f470e8c18b82cf0c3a196c15b92ab1f453ffe94b8239047633127d1c183031a0c5c167861f1f46463a709ca6b14e613645344da9a15e1c322fdc4250a2a17ec8ea42ad855a383a65bc0331d1e1e3402984b7236d0ab665b938d055932de02a8e13269a2de62008b78855b32dc02a840126260fac2328e151b52032415691649fdb10048e6455d8b624bd40d885d90bb615742aa93870d2e35fc31a84d1084d17fe21d85fe9f7b459c08890189e8f002481647598eb208ba769c25f1fa13ace34b83c90d9934b669680a89c5307e413c4e218cba07926f4c4431d652bee0808afa9bbb10648b54db389e20dfc3684d738b6208aa693c6a118cd330e30f86290abd301617882e30449174635e85d10d863b4a601c3770bb907060e08e209803045c7a340bf80da2d5405f4bb3a15e1d7621286b2838338a46ee8cc30eba38bc2028c011ae62ecc6ee8cc30eba38bc6008d73024e13240e08d27080a10dc21587b30f7a3b2c74787170fae014c7d491e723fa04f46d980c30a2e423481b81a1232a13f434b8373000e11dc7af86cc980307046938405086e00cc3ae8c05180202048968de924aa300c3d98ecb018a032c74786fd0fae014c8f291fd029207c496d4de9880a0704693912d1b663774661875d1c5e119470a4ddd8382349c6ee8d7301fa48047144ddd806e42240e08d270eba38bc0918ddd08ca14b48b78429235638a4202843718fa306c8fa91a1008137763ae8e2f006e422409181c11a4e14b47148077080a0fac21b8f2f18f9301e0148f190e1d300e202938e83831d7471781c11b6600bc2148e29080a14b42618f6520f611ec6618f1908661f041fa41c18eba38bc6018c0702da03248448e29005e10147de8d73006a03d40408ddd026201048f380b90e1e14f40e087330dfe37a497b81a900363ffa7decc03180e049c6eec4411fd92ece1f5846525e11d767de8e2907fe1d7408081191ae63f84020475d8eba3d8c6d985c30f7a1c5c01480c30a562ecc8bf8d729767170c3dc8eb90daa1ecc746846f097a02045d9906709ce02a409e8351033e04ac020475d9ec636cc2e187bd0e2e1ee475c86d50f663a34747846f180a30040368d27005600a421b91e500a60314186839f03da1d743af87970e92052c25e81010102419c27380a906a237727deccc31f7a42c2844ccc31b6604247de923b1c5140ee23b91249f7b0ffc714445b88ba116c0774ee58a1a143c26692e08d6f1a2435b91cb1e7d3b8e0f6827d1dc537761cd8ee481130cfc0444cab983a32ac6ee8cb69f77100c9924e499da243ec09680789c6b05b403f40218432008257ec27315f9385629491f8870704ac1c142c784420b1a6f9c535211137c62db9306973705d45cd4c4b964a312a6ddc1011f7935ee21d903a9a5f00d47dd4ccb884a44da60ecc1d00a911b62368b02983b307471a4c1f8922145260ecc1d1996307c8658dba983f38542028c1d1996446404c4c1d9be235ec01a8405183e30746f992450faa1f4c3eb8f2f1d1e435c7a183ed1a5e00a40158ead23ca0c340f68149028e02043ae86ff0a6206fc3824df39be636ec86b8d2f1c92145c202925508ca47e490650d79eea3852724c4370a2e38546f98dbb00e610147978c7d025a3922721ce8f1d2a49aa6f9cdf11af6435c70a4df1880a37c46dd92d70a2e146c7218df301cd4e3e1f587bd0e2e479a96bd3911be236ec70a8405271e01bc69792d723f94e466f88dbb080a03cc09384071c854e3e202938f23fa1ec4697538f9be24b5c6dd4df19c2a1014039805b023e34bc3e58033086e37c49c78517088e1f543e987d71e5e3d0c92a83ed1a6334c4015538f80b634bc21b811f1c2a01cc2028c7d1e5e495423280e708de390a906c5c31c853ab621b8ead2419435e1ff912d1eea34ba724d34d1c8517fe30285ff048e158486b4e159c2a01540178d2f086e101422487d30fae3a3c7a191e510b200ac1238e49041e16dc76b8df0a71b01549c5d2df10714e2620b850ca42f0ffc90b4a0194021f4a5a9c55116a53c4e1cf830d03da3c4a9c1c74902954e062159379825a3fba809c06f005d3e36107802a979308ec90b401f9f1a007c134860f20262f229bac6a9005d421e7a18ecb210d48a628d9228817f110c05f5373a70e17728b2c4330806459274cc2c70c69169e20092cc88cf10041f583ed1d463a64233846d0b4e1f429b6c3c5008146e62d091b8a6b3100435953538e5a40aa9a7d0f71f4f047c92f4f69848240f205fcf690b6e09cc0078011084e01a405f8fa68e7706c49c3472b8e761caa84ec40101924274014534d8a3201029a3c6b500814cde1f489eea66b0dc411652e18bea47561d986e29bbb37748ea4e07846608ec7035233a4661eaa942c3ab0459495e146831b21a948ce120823b1bbd47fe3d58cb9046a32b28d5c02f00ed468e2b090eaa303133c0a9811f1ec203aa8bdc031097a1e3438c91988eeb1c6474788590ee9447609287b0a20b05942885103864a)))) (q (q (ReplayFast.packedGroup 6 0x27e4074836f068612742ef49d38de227c24dec10d1e21214e21b840515cd18666708cd10a8a32c2074c31701d2034a10bc10d1df103a68fc80ed06f60df40cc8a1f01da0f340c183d5033247e40748a35003a0dec1b78317056e085c30c8cbd164629cc7f4845923c2107c21285bb0dc6144210bc0ed030647e40748217146a0dec1b7885319a227b499b89f290a701140258007082e03bc4e94619808a1864025484d822e04246e140e9a3f20c5c074819901a50b3620083ca81d303a4076837b06de0df41a182cd14da27dc4f989f90bbf27c437885df14d10b36076837b06fa287c16645df8ff6177a3f0ca731bc50b3651a801d059a29c44f4461980122b8216bc845107e20243f0854d0c3211ca166c0e9042e28d400e80ed06f60dbc1be834323e226f450d8a17030629dc2e28a391442282c37886390d120b34429884d10821e5416b91ee94ef28d400e81091ba5285e1bd836f0686285c2e28ff5006e27ba50bca391416275c37886390d120cb48e582cc81d300dc10b8a35003a03b41bd836f06fa0c5c3358651095247e450f80d305a20f540c183cd1706086429c80e913a627a44de8a1b13de17142008a1693df3f4c6c949e99cae08ec70d49d393da27cc4f489b313de274c1f480d91b05085e255821714e303b41ea923a842f0c5c8ea8495094e085c8c7923b0306143a10bc31705e20f8418b80ed06f6007451a84a7092a29c41be8a1f030629dc0b6821701da0dbc541841f08b12a0e18b80ed06f6007451a84a7092a29c41be8a1f05e2060c53b816d05f2143c286869b09961b8c15b821705924c5210bc2d114e618dc4fc89f713e21bc410b4a778096104c9c44a7194e248ea53ac5451c4929c625383fd146a0074076837b06fa030c0ca8a1f1c46386c01792371a45080653881b50402089a536ce1314ea29b456f4a7589be137456d4a739c0e338411a8cb094e306d4545822c94db136c56e4a6993f227a44fb86390d7128ee21080189437289451d83e9143528d651a8a67833248ea51ac0ed06f60df427d91d706f60df41b78a35171213f251ac42508b119de1d283e0803b03b41be801d231e29a453386768d6f1adc4ea839b141119de2eb83170c220f841d386768d6f27545198a31141228d406c86390dca1ada533c0ed06fa00748c7932f15ee299c1d38c1e94d306640c186768dbb296c36e4a67862e03b41be85d70c22148200ec0ed06fa00742eb836f052a35ca00ec2f1062e00740ca83e0943f287c8444a5f820203f46724a5b90ae295406c8a5993861bc44e64a55941e1bc4504485793aa1bc44ed46dd9396283406c89d883ef270c37889ca835f105421185dc803b03b41be85d705e207dc00e81af0c1603b418b83e103060df429082d10c3e1b8c33bcaf714ba4bac288401d81da0dbc97a801c8c0f045c83090f101550076076837b24ba00720fbc0ed03f207dc1b782268a4306641f0432d87360cb226cc853108219da1d0c3a10db90b361aa86b8842f19d480a852081db085c07683171d9103b678780ec840f26fc31e89ca81db03b452c8a91040e296c8c782171f460b345398a5f14fe4b14534864709f6295453684d914ee29d453388570c0e29c253bc5c51ae638aa536ca871552215c3038aa694bf3e8c52d820701da29645488217231e29cc9628a6914da08e411b8a7f09f6295453b84d914be273242bc6eb10ad29de6b98ce094db081c0768a591522085c5364a738c0e29dc5398a7514e21b940204a779ae63fa46554a6d9366297e0ca83de859b03b452c8a91040e296c8c782171f462a5c16686079fd24ab2166c2ad062e0b345418a7715462a845368a9f04fa1b943038a9d14be17942bc8a9a952f03b452c8a91040e296c7d18317059a4592549cf3b25692a460c68132951f0c3c7714a8d84fa484a542c30f23dd296652c83a7231e085c1ef818d032a0664165801b14ba011a540c40300a929565408a55153103b652c83a7042e3e8c542842501da06341ef48578cea215c95a4a8594b63e8c7be82ca840f081c10b8a7f83320f7a193c413064d29ae8098078840f085c1ef80f314b20e9c52d8fa3032a081c07480ed00263f7a103c0f3040e0b2c3c3801b1719287e0798a1f20cd298e08a82ac94bb104c20b851094b30c5c52c4a5b862e0e9452cd297170529561a98a6a8d1b09640da8a8b045d187669e80991911085e647868d14fe09ec7d192c5062e0adc16582cf1e1e06e430e86370ca2196c25380d3079e060c24a9161042e07a452d8a59154e29545498a71153e2a5c54285c50d1249041a984d925821aea52cd17314b2298c52b8a5d06a61bc40204a5b951a2a3c52d8a910de23c12647c31722d50b367f482cc8d1b03cc647829f24d63e8c6bc8a7f0b021a3496b92ab052a4b1490f8ddd04554b5e074853905954aae18b8fa3191e4a5c14a88ed079e2e0c0da8226835f06bc0f052978c3a0b3a647cd79062e121c6474d79843e0b2a647ca7f191e12ac2ca4c8f862e45fc8ea82a48f0f1e1c64781171af1323e3c38c8ea4d71f2c165523b862e034a90fc4a714fd484e0f69172a41b07b4949830f0c7a487a900c07f194929fe53f82951f463fa416551b79c66045c6624a7fa36e0b2a534ca6914fe0d4c54845ed8bda01528dbcf530ca246dc8fcc31723ab065406951b7843e166c8bf82a4a32b) (ReplayFast.packedGroup 6 0x2c4c24581d300e61f441608bc290af0aec42b8c25168e173a42bca470b9d1f4619782b7140518c61bf86ce8c47100404c42bb857626ba1c1c40107ed0ca62d0843d0fa10bbe10b89c885770ca442b8329137e01541c18b9b0b7a173c318862305d60aec17782b9056e074c2af8bcb0a8a2b945ba89b91eea089c5a6816b0282275c558828f038e2aaa4dccb9b05c20bbc06980c914950e0e2e78383137126fe19489bf03a62b245e541d383a6173a4dfc32910af173c1668b188653173c0ba84d70652215c0ba85cf03a60e0c5718bdb1592308a194c5cf148e173c0ba84d706522bfc2028c6e8653173c15d82b903a6089c1238405065210147b549b98b9e309426b8b18935f2c3462542bd85720af4267923c90af2b8c59345cf961a173a34dc1cb159901960c480648b9f2e8c5f5432f8d362c3462585cf065e215c4d78c3102ea2f2c1208b1890af183c62585cf065e00dc4dc8175186201cc7498857080a26fc11f8bdb17be49945e949bf85da0bac17082ef184601049328c189373312c2e7832f0c5a188c15d82b9056e2f2c11f8055044e0a5414b838523661b2a4d7c9af0482090c5de49af960e08fc588485797862c4c11f848a8b9f0adc307861103a6087c62581df0a7a173c6308857164e2c4c5958b11080a0fb4357913e90af05d43918b468b9f2c641668c24865f1a6c19789af05763c34625432f865e100c34d89af10ae01fc34d89af18b6215c2de85cf186201522e7c5a11eea3dbc58c432f8d36215c4d782eb0c5a0cbc37185cf13723dd458c49b98d3626bc42b82eb0c5a0cbc37185cf18b6168498e869b135e215c03f85bd18611a1e3768efa8b9f173c3438f751655173e2e789b90d0e3dd459049b982ea26d6220852902b63eda4d7c9af10ae26d45a68b19087a0aec15c8227048e213e427803a936b26bc42b869b05760ae430881d3169a30946258bcb087a16842a285c9103a3a3c8008226935f215c34d89af02ea01cc0e98383164a16f43168623056e1b344da848b18762f0c3578a04936b2c942d089b50a8a2ef45ef8803080a144c93a49b5964a101482149af964a215c34d89b50a7a26bc2029300936b2c9442b89b52216209c2898fd70fb200ec9058405162526d642b8b250b4205d434d832f0c5a0bac15c82b70dc626e42a28b1318763de44da86a50d5e415460449b9964a05d415b89af09ae488c58349b5964a00ec60d87d524c21c8428985a11ef21a940ba82ed05d60b8417789b518d21abc37a86e718320f5456c49b5964a16840ba82b9056e43f47bb804117420e124d7cb471625215e1978c5310ae47ec5934857865e1a6c629817500e60e0c6118b250b7a18b43118c710d9a1abc4fc47fb8dca252a36ec03b1f963a8235dd2f5005d1ae61e082868d370cbc58686128bbf221426cc6ed1101122e78b838318110cbe3078bfb17010ca68c18b3c840f101421b8449230648dc94087d303da0c347478ee300a61da40fdc39f015a3bc20fbc405246d03b628c851d1b81007618b91d5062e034c00e80ed062e07dc0838eec83ef03b40c18a3514ce07ec00e83171dda136424592b306f60dbc1be834303ee081c36e837d06de0dec1ea92b3068607dc10385df143e0ca45ec8c948653287c1a1832917b235ba194c23b065e28f450789e5144a276c1cd8329061e18f46df8678865f1ae452a86f10c721a24197869b13c51ae65068a230d120cbc32191cb0d75177e4fc89d313ed081e50f8a5f17b2365a0fbc20703ee273226cc01d062e3bb40dc92b301da060c0b68a3514ce07ec1bd836f06fa0d0c26c89cd139626e44d889c1135e26cc31c8663061e0ac4059839b0cf22a3441e89b51de245fc0f789c689b313645048a0d141e295426e8a5f1fea365a26cc5df13aa27444ec89db10ae0c3c26e84d88bbf03641cd85df14561a2406c832d0f32210435c8a311466278c18786390cf11ae61cd85df13c228a4515830f0de219ea103ca1f137e26c44e68207139626e435c87fb150927ce9458cd293e30dbc22c49ed8e6e0fc20edc3e5082a13f423c41d783b6075c32d82b71e4a2a2c51d89e98d4635fa4e1c6110abd1ea62ac86128e8f0e9414983e08d6f0e9414a83e08d371e644208675861e19e226cc63909b21ae230bc63d0ce907ee18b81fb01a5181e2d5900688b7213450e8c9c842f3cac10b8c9501ea32820fdc4970952007418b8eed01da0dbc0c185f308b103a634d8ea8814f32440808cd0803b03a425180ed062e00741ea80d2803b03a48eb81b908ca0074076837b06de0df41a18317018647e43e580a701a61274245816d03060afc22d81fb141e276c51580d90736177e059814b0e921d1c3f5879708fe185c19641fb89ba28b44ea89f1144e2824518863b0b8a03641cd866901660ac434486b71e7e463c3cc81e90f521d7c2a4830f0a5e278c0fd8a2e88b727144d989cd1396270c2e286f10c0e33a2053c5df014e03b41bd80e923ae47e43e5865d146a00741b7837d062e034c23c849d0306116c4f689e9047638bc52d8d6e93db0dec1be89cb147a285c51849e993de296473845dfa3f2177a053c0ed06f603a48eb91f90f9628d465e8a35164603a432e91d708ca03b41bd836f062e030c15f82b71fd2116476291e10b7216ec6418ce30c6a116c64a8081014e216474787308bbf03b44fb89f306fa)) (q (ReplayFast.packedGroup 6 0x90c11f8c7719fe012476b82971335288621184152145287e6878d031a020f7c1e089488d7f1afc3628d7e943b341421180171fee0b1250dc7b91d721eec28981190d6a139c20685c684d706d413590b4941f301480249e5885a16c42ee801b21f64bd40d8933f06f227924ecc20f13ed273e0368b54939b020425e846f0b861ecc3dc8e8d0daa3ae48d749c5886649c2452c6931f59214e0fa85e510a91d861cd8f3f02961d2e3a5879a89c31ee47658eb90fae4514270475d886e31f2343cdeb00aa100c219868725c637ba343c6871dbe366a343cf751a2237ac06486871ac2049c899800700aa1b4c09e88528d0f48bc8964677887e1ecc3ae82188bf708d415645f7846a083c80145c1a6ea3072271c4371fd90e5e9c385da817716c42168426811b37140b18ca3011a30741188da304f600bc05d801b072e170c6e9842b09a301e402443979b9a09ec6e2802f1a1610dc05d91cc85ef07941108760817737141ff8dcc811b023405d422781021bfa10cc3ff0f663b2c85787d70a2e491205dcda3041e49ec6e6408d82c6328c0d8801b01764a2404640bb941206c400d8fe105ee0bc405d822d044e080420f826b02d602f42fd40bba2ba374c0d8801b1fc21f441cb821903c9023604680bb072f0c9429e915d1ba63f843e88dc5058b3e2c83440bba2ba374c0d8801b1fc21f445d38bab04f608b4113841f084610942db80bb1bae0b1468582790766144428b88590e4e3f3c2718dc4858b006c5c690131b8902368ae8dd3141206c400d8fe10fa22e9c5d5827b03ca0b246bf8219045a2e342dc8635044e01e49488059011908660808081057e0c94834873f1b8a1cd423780a882c70e5c11d8237183a08cc6d183c91b8a10040b18247229e3b5c3e885b72072375a0b1cda3080242c46e98163000e39d43e880fd207200e46eb87191f663a3c8158d0a82c710048588dd3174e2eac1628f7b04120864750870f0e1a306c7478039205603f468587d102c63e121e4c23b072e371411d8397166e37321cbc23704660e5c13d83c90ab2366c6cf84d10b8203cc5c28b0d0b62155c2a8863506721afc115838b07120c4c33b45c18a7a2ed2268c53d0b820cdc268808f01de03cc5da45c18a7a17045da43c98ab23672046c08d00310e5e11982370bee16c44ec83971b420f242ee8d9f1b3a1a1c3ea8c1b007203cc8d08af88d0f369c28c9244879308cc11b85f7072e36844ec8b0d0b621a9435f86c50d0e494c1e487d08d0f0e5c11982370bee27646d08b0d0d7e2e1436286a50b62045c1e487d1066e08b400981b709a604f412380390e323a3c0b28cff00ae10dc6cf43c9822e2e1425e91990e321c7c7468eb920d2139c1928465045a004c0db88a4872f08cc11b85f713b216c401b827b1dae4bd49348f2b026a0e5c0ef83c906e61a1c01b827b00f62722343c0372316163403d89b7139e26ec34389ca8793175c1c6831b0d6d0e5e01b8233046e08ec2fb89d924d204d497a83390b623b5c1d58f2b04f60f241b785d700f627144e689bb0c820a0c4d8860b0b1a1b8c4e589cf06160e5a4f2c1e5062a276e32b82ce93b336d46dc922f216117de2fb85b126ee36d22fbc4290b622c342ee93770bb21af43618d9b171e35fc76b81b1270e132475a85f71b7a309c02a47d193ca27643e88d51141e353c11a89db1ab5285e20290870e524792507c9e50fa2282c50784191dae355c6aa8247080a00bc8c18cec941f27943e88a0b1d9e3554506c02f00f1282e2d892f51db210b487d8559075626bc2ee49e593b21f446a88c8b046608ec11b8d4f1ab6354c2d885591aaa4ddc6ac89e5216128262dd833908b127664ec8d549407482c58192f293b3280c3e889d919da00bc4edc9db1a9e15649af8d5693b3276c6a78a091d1e1f4c4ec4a098fa235448158859048e3ec46ae4a058d6646f22d3c5a70055280e6ab84c7191527de0158f4f10b127962028d5693b71f446a8820f24f6355a3e8c7d11aa9275e9409183089248dc10582110fa63a3c029839f015a09523e8c9d719161f447ba8cec803f110c00f47d19aae10148c18d570fa2356c4eb8c8b04f62d745b089db0a7a15146a7821f267d276e21b840507da02e43d987bd1d963a3c38b87d700a600ac905839f015a07b418682548fa3275c64587d113b6353a4f0c43f0d651f464eb8c8b1aae3dd467689e123ca091c85a87d113c700247af49e19aae275c645842d080a1c9c797938507d91f462d889e113ae322c2168d57216a35cc0d48611156a176c29e83790fa20b046a949e193ae322c6ab84051eea33b421b89db1a9e421c8c249db8b6210b47688fef25ea3b6412d8297135e176a4ebc9e11ab618444eb8f2f13ca276c214937d1aa9276e4eb8c1b13b5275e3ea89e3007600e44f28f2b1aae275c9058d5c93cb355c2028d5493c71c3c6aa8d57080a026438e8ecb07da49543e0843300fe17a24f0cd570d5235524edc037042e00e24ecc8391aad275e4eb90411a9d275e120823d1ab6354c2d5860d25412756966802a93a712f48d349d1a082375a4e3c01b008d1e9e31e84510f4d02ee1d880ba86b319141ac82c286330c64328932125592706266850a937f0e0477a416786f6059a4dcc65106320b424d7c37922a910d621a92fe90af01bc76747d1880a3aba245c13124b9074e15d85cf10ae) (q (ReplayFast.packedGroup 6 0x216a54cc041046e07020f8c1f10e012a5e79e92ae9527374408f8cde95231a447f1484b89e6212a545c31b05363bca1bec37d06260a5486a4a8783a60aec5c94a8597a229dc08c8ca095072444379890e94ef29dc084810d199129de5e88c9a94470f94456894924ce288a539c4cf08824412538c3a7074a01a2536c0ad072a3bc2534c30d26510a361d2828d07c1299e32281c7058645d453343e386f63c0a1d6c4f307c5038e07183ad135d299e13e92bc94bf130c27e4a5b8b82325208ec5c102391d8606c876094b340a4035461581b2185252ac09f115d292e050809d111928f62e08a3d1939291e44d8a45813622da51ec0f5192128060ca8e9a8c2b02b43b0444b886e2804225454f90b2093c21e912e8a97152c30a854e8ffb2a4c3fe4a3b87b237a251cc15b034128a65049266943b182c8bb45c194521704202810901fa1f4408a80f315aa01542968a3b0d923c6c2328d81147235b42008a1d1e6528e629686c91e3601c451c8c1123ae3e4251dcd8d147600bc6c04a298b82101408480fd0fa2045401b80f3009e01542968a3d1ada01dc5228d8d206608ec38c8e8f10b2363c51492e50d4a3e6c0298e9f027a091c0d183731fa128a681987191d1e21646c7871d1d962ddc5ba846508ee11d46c091471aca21245144a458a5a2ddc5ba8429083b1b2451a84fd07ce10745194a3d94764ce46c64a398a5a2ddc5ba8a391b1a28ee26b8d80947310a436490b3265e13f251ad017206211d45f14a338b623ad41ec9376943b09ec50e8a318ab24c2a513d0330ebb3a4442c45c1822e101407e8d8a880b101407e81172716360a202c0fd022a1d745138c1d1aea10142e086a919e62f246b44a27822a03f43ae8d7501e6045407e81090fa21d742618405085214b45b58b6d1e3213f43ea86bd0d86482c6bf914d1af91d76201810901fa1f4499c810901fa1f442968a27006e03f408487d1146201dc079875d14662da45b28d6b19e210dc63e82079e5e081c1f64a3381fa08ec6c28c0f19f51d7601b8a3100ee00ec60d87d50eba2ccc6788cf5166a33ec9058f33175e33f4232904f19de21248184a31805e35ac5228d84944f042407e87d101e6100c1ea852d144e026467a8437246e473c06187d31eb20682513c3d500e2289612e927d0541287e3069176943b35b41198d6487b3131420e8b5283d7341451383d90a7a287c68081eb18ee058c75e41eb943a07ac2118415002e002c510d3350099287e50e8a271a0a10540058a2118ee343c02691ed024a34246838bbf0fa128760f58423082a005c0058a1d144231dc90e8048943b0f7c0f543d9943a342c1ec8a1f19fe2894681823f11f528960f58423082a005c0058a251a02288463b8049009a0a4c1b8822e944b28746858a1f19fe0f6411a88fa93e3108c00b8a2487b328746858d05002e002c2a28cff03c2341450e8d0b0a8a33fc0f58423002e0c6c10f89f107b228961d183a5045d27c650e8d0b1a0a151467f81eb0846005c00589f103c928766828a25146214f450e81ae946334141f68ecb0fae47246834a1d9a0a287463b81eb16762ce435f809907bd28766828a25001610540268b3b167228c48f68a2b024a342429e8a1d0fa128c60058415009207ac682842307be0a7c68385d9086628b629e932683d707ac68342c98846105435f85da83d707ac513931f1a0907ae68281eb19fe0b2459d8b390a7a15146858a2d0c22343c68083c11456340a516c1eb19fe34142a28d0b0a7a218621184150bb107ae50f853d1a0a07ac63b8a2707da1ef47eb8a2d02c600ea0f5cd05144a0f9400584150ab2156c6828d0b009a03cc29e81b9002e0fb43dc87bd0daa1c5c015820903ba0afc0f5846508f202a489980810fa107ae682853d07da1ef438b802901863b2c3eb87b31d2a07ac2c28d07086649141fa8517204907ae682800b082a00ac02688f510c225345188ffd08e211bc0f58d0922e647b486d8958943f287c63b8a33082a002c2684a33802e002c3db4a318846005c11c8d03145f0dd41164a1f943e058c516ca211a0128ae35f81ae944334145138098943f341400b800b079328b40f042c987ce0f9459d8b39143e0f245108a2f059228a2510ca2b0793288463b83c91a163414210841507ce33fc2a28241128241b42af8d090cb2196c329893b122e027c44793191a0e0ffc49c4a2f802e002c0f24a2d84121b72515ca1f07ce0f9459d8b390ab628a6504863494430f246858d05144233fc2a2894107ce157c32d89170cb224ec50f80a108de22b40988d089443287c682801700160f948ae8d0908de24ec23c855b1c41287e68183c91a16108c20a800b11e608e4121823f1a0231dc67f80491dae0a5c4a243c98846108420a80170016106c59d8b3911e6287c680816318ee3d7c5108d03079208c467f855d045a174c2e88697144726fc0f24a2191e6287c680816318ee341400583e516762ce435f91ed035e342423785bf1275287e211841516762ce450f86bf2145287e1e48423082a0f9c00b83e516762ce430885d90aae347431a43c99a06343c5108d0107820f7c50f86b11a121abc68581af11e60f241b0835d06a631dc45689171252049c86d8e810ff6251a510cd0f1a06287c3578a211a15287e6818a23143d289e6828a2587fe341a511c423082a002c4808a211a16) (ReplayFast.packedGroup 6 0x288c479834d122d288e1a3834511dd1e9e2118aaa86bb1e9c478835d12691e9e1a683511201185e20a800b2251169e22581c1079200442d38d0f25a601fc6ed45a78c2e108c00b851b9c2e08a2225c3c904f6169c2258dc90c2e146c309802f1bb207ac8c3918324fe369a28dc3c9089610cc6e492070fae3d0c30b8ea30056369c10488968897169c13d83c90f4e112c28d804107be0efc51184031271288e47982311bfa26ae2c089e48a3710cc00591ed1356396a225c7a70866169c13d80110c26288c20184490faa1cf45018131024a396c6c4851b0896021c69e813d1899288e13d87a71cbe0f24506c04107be0efc11c88f28f4f105400580490f4e09ec01783c900f11e9e0058f5f141a169c1e4827b0f4e0f7c02083bf11e608c454986a501e610cc1e481750846005c0058137145a08b419f8a23236a382a506c5a7079209ec3d383df00820efc2118017141a049c9c38a9387fe24e421184150b021772506c00b1ebd1e9e1e48175001647b45168b371455169e1e48175001628342d387a723da0b2461f8a2d9ec631aa2d3c3c91b9210cc50692070fae3d0c75185a71b4d283613d83c90846100c5068dc91bb200bc0f5918723063b1c6d34a0d84f60f2443f8a0d0f4e100c72f843308921f5439e8a03084604c409288fd1cb6362411a9069142237f2501c415001601323d3c27b079201041ef83bf1289185e1e483ff1b91169e211841520c514962ec85db1a3a3c72233cf1d0d7a176a1e4c525079201b430b840108ce1e9c0e08d45086649ec9938209041e14f499f8d1a8793185c1e4840108ce1e9c00b800b191200bc2d38559140608240f04a03879249ec66f45a787921e9c66f81c1227a32d2233c6170b4e119c2f4c4e307d60fb421b88390fa61f5c74a8f430bd1169e23387a70382185c211841b1cda280c7029159041e39ac30585a69407185c2118a2d0e4e1ca47978f4307da00ac29e8209140528b6763902a94070f2499f8cde88cf00cc02787a70382185c2928415087a276442c80770e4e1ca4747872f1e5e3d0c3e187d32416317462c8e0508ce4de47334897802e002c84147a78792185c2928415001601cc0388cdf0802322410c83ed0a7a1e9c84b8ce88f4f3adc9bf8cb48c3b07ec3b482148793185c1e4804f0c460f24027803700ee1492000c001039d131e04f8896879318740e083c90c2e1e9c01784010b7a280c7028be117be10cc2638a990d7e28b40d74a038c2e187485b81c08f4f18740e083c90c2e351468d843307fe08cc5b9461d806e185c30e8524898f00ec75e8f330dba1c6460d8647041a3a543ea8a028793185c01b8525002e002c2638c5b1a8a01c48d581c1145215641e444c78c2e00dc29284c70c3b01c4200861c898f185c26381c10c2e08ec3d3802f1a991e9e54c8423002e08b42ac8423082a005c0058c0303c9185e00b800b1caa10cc30b81c10f4e2a4c66b840316e649ec11d820903c2156472f4a938a4a01b469e87a71caa10cc21184151fde047c0968d891b76396a3d3cdfd0c2e070489e8e548c2f39542928423083601cc0388cd71a7a100c30b8dfd0f4e397c20782410076398438c860f0d651e9e61f8c3b0c220b240208ee123e5185e21184150c2e41bc72f461783723954292840300e6335c0388d3d04f630f461c84231af6306c01d82431dae2e8414b90ee8a4b004420d85250382185c3d38e9d1a791e9e30b84231caa100c33d8cd7082a14940e087a71bfa41bc72f821f10ea30f461c800b1af6306c01d82431ef601042c092388f4f185c33d8cd7187e14940e981c10f4e397c30882c9008208f443547a78c2e3954201867b19ae14940e084230022106c20782410076398438c860f1f1e1acc69e46179526100c29281c100162b6404c861722a632243d3821907d51e9e29281c103a6185c3088a9308062b6404c800b22a611942378ce5165e108c210841507ce106c86385571f8e2a8a30bc4150016012429281c11526100c56c809903a633a40e0809919122cbc00b800b10ea08641f58ccd07da185c65a853d0d06087c0f18d7f15ba21a210cc4210836086230bc1c10a8a32d410f88690a7e185c440858b10fd185e5948b2d0c2e483441f87a715352b7632e865110ee2204906918295b314940e0801108363a72549c5250382004420d867b19be100474e80988a4b05b420a800b0a4a2b6466f8e551f3e011c7338a93025636440208adb8802273256ccad9080621d4219887f107249ec8cd858b0fa61f5c10988811d2a3d0c1fa8eef23cd2b66292867b19ad2b361078fba8cf7105400580488a4b1494201852510ea19ec43d887f0b1615dc2c7888110fa21a4961863b0a5e083c42288092716153233dc8750b0221fa292ce55080242dc7028875159a218c72a816d0842105400b800b0022005406590b11cce14b478c929b0e1e149475087ff0412210433d88810b0a0782566ce550842105406184a7180e4d2a514cc5f04f60f9454c8a291455273607f89cc959322b449483551291095620085c30f661ef47478e950e2e40ac87f9317005600a41cf80ad03de032c12a42f385ce0bca558cc9302023362555c01704592aa60908aa782a63fd2551c52d09ed2a1642c9099241529de542810b14ed2a861f68f311d3d2a7e97384e6953b1334933446397ee118a54dcc891e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c590804107ce1b6c430918b1cfa164c4cc830b0dee25fc2828503118e25cc05987e7132712644b348618db60d445838b210b7a0104210841507ce106c430832f0c1639ec5b588e711fe264c4d0858f0dde25644c08b6d0ba21afc1f989750922121444d8969013e248c77a869713e224ca5b6c67107e625d25b5c30b0dda263c4cb863b0a5e484236dc351160e01042e986db1667155c21183e7002e0f942a3cee904590d465838b2106a20104211841507ca235c45185470cda462c34885d9161a3c722a3c9470b7a252c4a286eb0ba6163c2bc893f128224e44a1863b0a5e151c3ee883f0c7619e4188888f07e6124449e4b0796662c1a5b0c50316bb0fcc49e4b4793421ba44cf4b0796420d4402083e711ae23a45708b070dea39f447288df11c6162c46c850307e6237259ec66b084610541f3841b0d2e430c8704b3b8582377a1dac3b51db52ce60208b2b0de61ba428289a0966f01044a489470dca1bc44a58505127d2cd65408e0f078a36d2540c3c1078636aa4f8c34715010d461a889f11667108c20a85db0b0606ba4f8c35106361494211801713e20f6c598c3730459228e21184150b1a161c2ec43518a4a005c00583511146239419785d3119e23840f092bb11a607345e386bf165123565928c2491470d44292804105d20b84171831f06261afc47383df11ca1054005860b1db6233c62888eb15ee1bac024819b11bd0d46292804111d223943058b3111ce1b9437888eb11be0ea437185050d061a7428188bd11aa237405988a30626234c1a8905d2321228e1d48ef307b605b40c983430ec2228a598c8e5165f108c20a857f0bb92cb6472831b12892cae37986f513012ca621180171627435458983da9647004420d8067030a01aa590c4231a652c4e1d1822e96230b947644b0791d21ba44754aff833621fa57cc66d0d2235fa1acc30106b11826211841b15160c6c35b860887173c54545818f07152bde82b8cc5197208c46564ae592b2256c372895c95c72a0c4824ae195b223a256fc29721692b762c381dc95572aac4ca4ad991ae1bcc4734aab93261bcc4a14aa392722564379895a8a4b0104308852515462c341644aa3884610542ed866b0cda2a6454dc99d13321bb44a24a9986e61e9a292c6110082108420d852505d20bd4335866d133a266437586ed12fe25147cc818907b92a4e201803b0a3f306c6bd40ed81da393c28f8dc2945b108420a84a3095213da514c42308420c7c63683dc9447266c4cc86f31289285e03a887e938b27144bf45258c22108c20a85250bb528362018e4e938b266c37889988a4b09ec2ae85248db7267437689988c2f247437789268abb074c78b45258f4e184420a83e50d2e3c7455a43c9933a1ba44cd41c5804a22620acc025113901060ac804119ae15743df8e54808307141e485250082432c6ec40418a4a05641e48423002e002c30b86110382100403d804110d621d40b18233141a163c2c08e7f0db64ddc7054617884610542ec853d0c2e1c7476587b788020fb230bc5250c2e070421184150bb215642ed90ed00762f7c5f086bf1531185e292801708023c3404c4525838a05642118415002e0f945958b2f19d214940ac8401038a33a41e48017001618443058ceb00f6337c21c886b10ea4c9c2c7858124f607240f08cb480830f2454c8041071e37420e2c7b7079207146e490f90c2e07163db82cd03891ede0e28159002e002c66b89c50a7a15143db8cb4938b056466b8401038a005c1f6902d1d961f5c0ac8cd7080233ac9058cde838b05641e489c519ae329c2008a170a7a07141f64a1782b227140e08cd722b232d4200801700160784104802b1e861f5c41c8cde938b07040ac83c9047601ec4354041953207041e489c50081283662d8233047638145148e6a938b0f7c5bf49ab86360a32388c0170016004400a929a8c2f100c72a455d82b2335c1e481091b9107ae32b81e282b305640f5855d0cf6404c6a2843b0792374420a800b009a185c8f681251cce2bb46c846178c2e07040ac855d1cd60f245068dd08c2f05640f5855d0cf6404c6a28e6b0846005c00584010452091c147902b0e4e3cbc75b83ed261238122aec55d0c22056430b8c5b18be108c20a83e7002e106c2ec85db0ca63f1c68e86ce8abb056462f841b082a185c02081c1079237441df83df11e608c47028c5b0aba07ac20089ab1271185e20a800b009a056462d8c5f079237440f591ed024a28ac7338d910a7a169e388907688970de41164407945e077210cc0a1127507ae72a81598792002c22581c102b2454c03781eb1b9234f4201912d0192362489992291cb507ae22581c1001605648a9806f080207ac0e2844b038205642008423082a101a0f5c4010792108c20a81eb0432101e88883ec82b3112c0e084150b4e185c2038fef142e34f42018159024e44b46c441598806396c0ac89c4942f112c0e084070b4e005c005902726b9101e22581c10c2e169c20a80170016285c8f6804d01e604945118401205a101c7388e0b1ed639ca511cd3d1cb62cc46c44a178896070430b8423002e285c69e84030a35285e511844b038219ec20080410c2e108c00b8229048e0a5c1498a1721de346a50bc23f142e3532511c44b038219ec211801704520a5c47e435386a60d1c1a5890086a723cc1a98948869b) (ReplayFast.packedGroup 6 0x248449888c711320d3c30a4405802a10841af88a7030e105436884f90caa1b3434b80ef00ca3c3c1a8800b1f3e22d44908931069e01542028cc486bf229c03280410842105400589c509fa436c5108047116a266c490835f236d28860208065138a229c86d8351032a2db20edc4210c9e076a453c35100ca229c0c7887e914f108c00b8b31118a108400a88a701d6061443f48a7916a108420a80a715fe13f21a8c423002e08a40328351052621fa0f5c0170016194c0f546fb802e40b222dc899013624821a8c3df0016005c0328423082a28842118017045a0dc419b8b6a80cb108c20a8017001601941a8867b053e28841ef435180ca2c8435b82e9030e0d442e883df065e010437d88ff08b62404372922d1205116e1f383e506fe2f8c22d88a686a301942118017063e1adc11440658846005c292818700ca162c2c68351002e0c7c2118b1286a323141ea86fb119e23d44358195004a222a032c187065e2314032835107aa1bec51e819b10d51bee211801700161bec22c836f251928f6462804107ce0f9400a88ff11f2229c37586f1120624043368be325da029a032c8c5030e010451e8b2300ca0a541d2925721aa0c4c62886fb11fe23e43758b110bea240a51ec423002e149451e4b118dd61bc44818edb120128f646281870082002c5888b2124ae435498783130bea3f6c37d886b11fe240c0cd86eb11f1231620a800b16752186053852d14791bee91991fe8ba3108c00b8525852a08a2234c0410846005c114822d0e8e17d41b9831f0b25029e2e080a686a3108c00b9334830f11a429283e516720cbc305818706a21bec59083a504f21e9c17c85d1035d1bee1a88187165e2ce419784690a4a01041f383e50f4e0e8c0d785571dd2164c03283e105d2174619c8f1c8b27164c2e889850dca260a2e8c6eb0de2268a2c9c99f13421b9c4c040658022106c0cd80648a970dbc1164445918a22cc497861511290d4623485250846005c1a8831316250d462228557167216041a882090afa14940c38b2f10c2010421183e7002e0f941168ee90b262b942a58231120223fc3728902888b06bc0c3cb2f1672182c1978469030e0d4410485250082108c210841507ce005c008841b0d4a174c44b92bb13e22f1c6fa8dfb0d7e17441ef8b111bee15b428c859907fa11143ec87cf0df61b5c1149387074a09e4539819b1f992cbe59c832f0846005c3358b2f0d7e2cf41164b2f965e2ce25bfc86f10c6026c4324b398846105459c85da96db248444c809b11692dae51e88b4967311a41a882090a4a1054005889716720ba417086bf11fa0f7c57b8b3b809a063c0244b3988d24aec43083510a4a23f4490827d038e24345e18bc70d7e4352515c65508f1212e49087fb9132027c4b3454b880637d2234c469030e0d4402088f3128a0cbc1048423002e225c11687fb128228ac0e48bc688d310540058525030e23cc1a88209112e2bdc0268861128a182c13e89050be2250c333832f0b7a01042118017045a1fec4a085dd039214bc2a5918b270e1a5c59e8bc11bf6201c4a591331096251c36c8df7127618ec234870a8ff70f9c1f2857f0ba6155c4a389491dd21fea2f8c3e70be239ea595c0d91ae9218643081af10c214940c383511656250410480170016078447981c91bbd2cae43083510412149400b800b03c2377c95d89f1a33a071c0e4891e90c314945f78beb0846005c1f28f1d1a3a21842928b2a90c3155c020842307ce005c1f2886113e215fc2a38ae493e3255c430c423082a16042ed4835927227c42c28a22830f149402083b710c2061c41a8b071657100c70c4b0793e2288c2c2895693e316042bf8aa2906b21840d7418786a2149402083c1078a061c6da89f1106a15641078d9c906b2e4c515418786a20a0c4308041030e0f245838b470b1620d4540c97513461bbc4c149758dea1ba44c24835906a220c4ad819702b120d6374888512ba065c2eac025113d061e1a88861076e01042118415030e1754511899b10fe161437a895712fe065c0e2418786a221845978041078a0f0414083b707ce2b8c73e92e115561a0c34e81ef11aa061c59586f31672140c4408933119225d40c880b30ec222da0c3c99f110624d44c18191030e065c45c88cb106a227246ac6f50dee267a451cb2b133e1bdc4c1486186a21494020886111460adc32b88d5150235fc348869716760a0c707834712661bb449b4b3b91fe2c1e376890295032fbc1e08c0c91ab108c00b8bdc91470d4410485250afa235445149f197de0f145cb48d593e21afc5f7820f178d228e1a882090afa14942c98351041215f4430852500822a041e08ddf0582248c37b852b1239218633588610c9619ac1a882090a4a16f4020857d1146129446a86bf1afe164c34883c11676185a451c351041215f402085250cd6228c2c986bf13e32fac1078bc291470f0470c8ddf08060b0448c45939c1e083c6f5457d802e002c2ac81e286a314942de804108362c8458383510b2619ac325857d0936122446a8d7f0d2227022bec8a30afa236c2c68966914719ac430c2b70d7e4ab42ac88a3063115f6335864b10c216342c8857d13e22dac6bf8691133a255c4c886ef07e625fc247897296d72fac1e08c0893e32c3435f486191a61b6c46f84a9013e222236dc6ef11ca462c475459386a2)) (q (ReplayFast.packedGroup 6 0x10437a835309aa0d3c0c387ab0d4e163446988df055e13bc24788db11ba19a422884730fbe1f9438587090a820d62203c3c706a60d3c032818700821eb420388351442263448f86f512f613bc25484c7898e258a41aca2315c2160c4c686f313151eb61f384f10c2a3f9431fc97b0dee262a30ac3e707ca19ac510897b0dde262430a898e880f0f1c1a984d5069e0104203898d123e1bcc37a8645131625ec277848f12c625c422884730fca27c43848358880f0f1c1838065030e01046618a2114461eac203899f168e248c35792e11506299c47f440780820f1c37989251e1624021e3c35300ca061c0208421082a0f9c1e384070abe28843298659106a251c4a48a2309ee1b942b788d51295101e1e3835309aa0d3c032804107ce0f944a08407065e18fc4a484f109e624fc49d86471142235c2c689470dd6252c3368be30f5a245c8c882d7039a23ca450c065128218fc4a48187080e1eac19783c706a60d3c1f383e511422b645f189f1178d2286032834f06a618fc4a484f31276191c278893f078e13543d6891703962284504894691430f1c032863f12920d3c1a984f1127e1eb448b81cb1bd6061c32586cd0d2e0d3449447ad80ca061c0208657255a1b344a386910dd6252a31fc187080e1eac0328a0c878f101c1a783c70f5a0d0c0328941030e1eac56c89170c9218fc450894695b30e0450689488f5b01941e38941030e1eb44a48407141a1eaa31fc9410372005c005891703c618fc2bc87831286202445547ad878e0d4c26a834f00ca13c4279893f12761eb44a24a0985ae46423d6c0651282191c0dc818700821eb44a386eb12960b5c34891910d9a195c48b47ad802e002c2c686aba1b6078a1e3c353069e01940c38041078e1aac27886530d9a24fc348894b0dd625142bf89468d5701944a280651292061c02083e707ca1eac35786ab1816156c41a85830afe15bc46b894712861b94378830f03de0fcc4a5893f127a3ba42848491141224a21e3c34f00ca108c1e387ad114f0dd422c47ad929201042118017001607742c3894714461b944a58b111dad0f1e211837908b10d4e1a78353084601943d683c712911eb60208187114e1eb40328ad91442250459888d7039223ca598c58d12892b660328041128e1bc449f86e51296061c3528a230f5628344a088350ade235646a8942941b171447948d580ca2d82453c041030e1a9403283e7002e002c1f288a7128e288c33186e50c721bc43d5894b127e1ab446a81e115b220d42ad856f061e3ba44a1892903de0fcc49e85090922282646090c1111d23562c78a0d1271229e20388a1802e002c2bf858d03c1101e032894486a70d3c20383528f5b37e43568df68edb261c4a983f3091e25c2203c187080e1db43d6858d144223f44c48a090b8a228449047ad830e28843d688e511fa26242e281c91bf11eb60c38a2100821eac3568df70f5a28242e289f111c11eb66fb81871442233c4dc89f0880f01040c391950846005c00584070082061c8ca8423002e002c3b68587145e07923b6c0410de61a94032844b8846005c5118b13168d0d4e2118353069e0f1e0c386d1002e112a1a9c8a7165d04fe48081b90082267c37689a30cda0c2c331806514460cbc46a898307ce005c00583e511d207840ee82830cb635fc774856f0d0624d455582b107220d4c0f782150ed21db43ca8ef10f5a3cfc1e3813f0a0a232a597c041133e1bb44d1806514462c8e211801716272c4411441c787ce071c0e48925131a196c2af4b118846005c970869d04592bfe327847894430f9c51048b1813e2272453c8a7002e002c4588a3d03c229562c6899a947b15fc4cd48b1869e061c1f38a0911622886326855e9413108c00b8a2f255922c6453898d1202108c00b89250c9239e40e687831012266c11485f1132a22ae297854c914f061c21180170c96347436548a18f5637e40e688fc86a30f9c2af858718a10d3e0328187008222b41a78351116e228437a86ef117222ec3259192914322844548351116e436c33582b70ca235fc50489b8914322cc1a888b7069e0f944508887114e22e4325847914a9229e15f8351116e0d3c03288ad030e01041f383e50d4a1ba48ca88bb070e3ba43278a5491430d4425488b686a30d3c03288ad030e010418586f30dee1bb445c88b31176464c2828655114222bc2818fab11610d3e03288ad008210841f383e50022106c00a834f06a222dc37b86ed116622ec45a84ed0cda462c2828691065e22bc03580eb11422f8c6bf8e810cae22ac45483451aea34a404f8141110e21940cb8db486a30194456834f030e01041f383e50cd60d4445986ef116a22ec30ac32f17c62a421a8c065115a0d3c33583e707ca13b425488af110e14b478b8be321b6027c454434f8082108420a84fd117213fc379849b116d0196032835115fe0d3a202c999133a1b944cd434f80ca01041a78615080a229c510897f133a13cc373899a914f229c032818700821b448ca899a94430d441a78615031a229c03290db109518560328351069e063445381870082271436884f31e1e212a202c351114e061c5488415069e063c0c080410842101424484f7232a220a202c421083614321afc6eb13310d3e453835102da01940c38421082a0d7c3688f0f09f2195436686830d2e10140c28195116a) (q (ReplayFast.packedGroup 6 0x541c682d7129208643288ee901de24a42a6893f09fa13746c1894501b2162c2ba88c11272250c2848b5c843301941c682d7122e25240ec813f01e6061c02083e707ca1a9c8ca83871dd2193c10c438d83b204fc079818708421054325869115f21b2c15b832f0a4e13e4251845a85af076409f80f3030e108420a8649094613fc16b838d0f56395c26f896685af04fc16b81d90c92128c49280a112d51926324813f01e6076416b86a7030e0e343d5845a8d4f108420a84fd0cbf126c27f438d827e0d6c16b80f300ca0e347e24649827e0b5c44e809b12490b5e0ec813f01e6108420a83e707ca00543288ee901de153427e82d68c7f266c37a897e8c6f3fbc4dc454d83b204fc079841513723fbc43044078cae2be21c2c6491f39076603280410846005c0ec8a23070a251c4a486e51296101c34e92e10451101e09f80f300ca0e1402081d91292251c378893f0dca252c1ac818714461eac35686a70d5e101c59b88c0880f24a40798421082a03641968d830f3613fc3a2811d02de0f1e24e888e870b04fc07984150016013409f80f30082076445182d110c20d6621080150a0a03aa168cb470de61bb44d141d9827e03cc0c38041084200540ec82d1056e195c18080ef15f20d64324886101e6280a1acc13f01e61054005804d00ca010415b865715f2252c375893f002a04fc0798421030e0c040778860832f065c43943498cda1a441978d7e85a304fc03283e505a2245c1a480a1145624ea1a4c04100ca04fc1a9834912961bac49f84ed04310d4e197894486931a443368d7f0caa0862168c04107ce0f9437b86ed05a2195423c84ed0c9225fc3368691065e2fda168c2d1014f04fc07984150016029c0c386d1027e03cc21080151ee10b5e07984150016029e02680a685a304fc0798421082a13e416880f3084200540f5850501d63a0416b8349122a0284496434986922caa16bc8bf0142230a168c421082a03cc27c83e707ca005436381eb0cda14147748be301d60cbc5b788c701b224c20f5c96d0142249a0ecc13f00ca01044a381eb05ae13b44b481d9008204fc032894703d613b44b480f3030e108400a830101de0b441a7c09d11350b4632b82b701e610541f383e5062e3d4c1688be31fde2dc407e8b148603195c34b83770d990b5e1f28a2b0846005c68e8969030e04fc365865703b107ae32489810cda1a4431b832f1afe195432b896903b30284491413f80ca0104211841507ce005c1f2834f06a60f1c1808385027e0d6427884f30c9219b434882d7130218dc197918b17c635fc0f5821f03b10b5e0208065069e0d4c1e38301070a04fc1ac84f10c921a4433684f3037213541f383e506161bdc4bf8961065e18f45f18f010c7e0b5c33c43598372228c2778c511446160c2bc8aab080e203c3ee8709107e15344918359133d153637991911249101e20386f312d62634297863d0a99101e4c5899f0c8222aa0eccb3522de3e9209fc1d90602005c005813f0cb607820ecc18700820e14032834f06a60f1c2038a230f560c040ec8b2f0de6197c4c5413f830e01041c28065069e0d4c1e3840714461eac18081b907ce0f9457083070d5615bc09f8aab0de61a9c0f78b4711fe3ba41418933042a1da43ca8e848d57005c00581e0870b0c0400b800b070a1e143d6857f0d551eb61c283c706a60d3c0c380410f5a13c454887828f5b1e14180835300ca010400b800b0fbe078c51687ac8fbf0e1486d4785878e010421183e7002e0f942c6878507921f7c32885468fbf11cc18047ad960e226401288e4870b0c041c28473802e002c56e81e4870b0d3c1808423114d0c0618089b906020f1c1a9834f00ca061c0208423002e0e1437986ed080e288c58989a2880f0104278838108e50e1618083c706a60d3c0c38041080e0e1427884738cae3c1c32444078846005c51743858082019451183c711460d3c21180171102064459a829704510c0603281870082101c239830114461eac1c2899f0cbf171447f438588e6101c29e8301069e0d4c02083c7114613bc32f806507ce0f9437986ed124a268c7748935068a0e146f581cd12010c0623983c706a60d3c02084f106021c2e4bf86378dee2662180c041078e11cc1a7835309e2192433684f3080e0f9c1f2832f17c60c0437b89230c6e073447f46378c9210546f583c3068a3674499916f1d010c060208649123a2604197866d0d2235fc31b83010cf220fc3c08e7911f1192632489850dda2602324c6f70dde2682239c3c706a60d3c0c3804108e613c4324870b15221e142c688df0dde23aa3c2c1870e162a441a7835309e20f1c0208783933a1bbc4bf470b8cd60d4c1a783e707ca04bc78b8be28c9311cc1a7835309e2101c29e83c7030e010430b89f11785185e325866b07ce0f945f18d7f15221a5c30b81cb1bd60d1449786ef126d11ce20383c7008211cc49283010c92295447481cb133615d44ca81ef0a5e153440787090ee20b0c1e0821488e7101c1e38353069e0104239870b0082061c3d586af080e17141e38353069e23bc32081cb1bd60d6409481310f06358c6568809006a020401f854d0e3214c437e470b8c821bd426a892112fe123c0e584ef12e60d644b384510fc61e12239c3c700821bd41a9834f08e624844bf84ef12ce150604f84a9113111ce2038641078e) (ReplayFast.packedGroup 6 0x24cc1d1836f0a4a0f6a168c68503d70d543b041d78082061c36b859302b22524168896b03ae129c44e81eb03260c1e04e88b883d701040c386d7080a164c0ac894903d60d2c1bd83071e710d2e1a58041030e1b5c2028159129207ac18986b70b26075c2108011083600542468515074e4abc1f0836f053e019c5a1434b8082061c36b840502b2252418382f283af0b444b58159129207ac1898041030e1b5c202832f0b2601941f38011002a2b941f4898d0cb60c048c6834b0332007429083dd05f6270c1b781d6869722e44b5809d11390b460c381591292010436b840505a20c1e14f888285a31b5c0208187080a0cbc0ac894903d61974180859306260b441f043018846108417a83a313d10b460cd888283d7061c4cf81591292010436b84050b26249418281eb06360a6c2bc89950b062634994883d1022214c48883a5051a14840c9889d013622e20f5c1eb12d6061c49280410dae10142c982d1093223a44c6899f060a166499485f1108a24443b78a8f12010b460f5896b030e010436b84050b2615bc2c0899515ca12141ad41eb830e249402086d7080a164c03281eb05a20c042c0840115c90c062cc84a711610b4602081870dae101403285830b1e26341f48ae483d7061c02086d7080a01942b781ea8587066c1f041eb931a0fa42bb895a830f1b5c0c381eb04ff0adc13f41eb808207ac161849b12ce150449042c393361b9c4bf41eb8b1615fc0f5898d0dae0194210841b12b60fa44b582c305a107ae2bf832f030e1b5c02086e703d625ec13f84a90afe247c24d84c683d7162c02086e70dae108420d81eb05220b0c4b082d18912142a161c49b091e257c1f9857512c90a464a8849b129907ae02086e7065e061c18f86d700ca0fa44a885750b1a255446c827f123207ac247894e83d7072c18181ef00821b9c03283e912a21904342845103d61c243b8809f05860854448834304f629fa13fc66b084610843288d7f0d460dbc86d41eb8a5e199440d861b10a60abc1588907123224ac14a836f21a9061e36b815900ca01040c3849b128a24ec2bf84a512820fa449c415980ca01041db81590dae1ba40c382d10792129424d857f02e7256c4b583e9131905660b989a3008205641db899f061607ac4c6863b04fe4d24148427f82e6268c020815911460edc4cf830b03d626341808aa3091a25dc31d86630a0a0ebc4658935072a0ac405987890082288c13f858f15c10c064cf806500820fa44b59329107a211c40882910a0a232c1d78935060212144bb43018cc602cc93181e980820f9c0f4856d07e62aaa148ca230bc217d42f78ae3155607d442a41eb80820edc0ac81731346288c2b78aab114607ac551850306b509fe51181ef03da2aac2f88ae283d7056402083b70b02288a0acc173147a05cc0328041131a056431f84a512b60fa424d896a82b305cc4c680650b1a162c474895b07d225ac251815882e7010437a829103d605cc1488065093609fc18084a50be20b5c24792e10d061a74254858d060e0d2c4b283f312bd0d2e1f4834b130d0c1e46c894d12a622444a7892b12aa0c1c0f78643015e19a422882b107223a5a180c27f00ca0764180427f80820edc2b8857f1322123c4b983f3160d05ce148804100ca05cc13f849b0a0a0f24252857f05ad0d4e848895485af25744c783e912d909fe02086f5150214244b780410c7e15d42c5897d07e625420b9c29100821bd40b981eb8c7e163446f80410c7e162c4a881eb0946009444a4173852205cc2c68291093605cc16b857f094a01942ba827f0ed90d2e1f9897084ff19042e2827f07d20d2a13fc8d9120e09fc4aa434b9212236c4b2827f84fe0c1c0f681c90a5e45b20b9c29100820f9c1f283c9121a231c24d848f0726259c4b9866906a626242c3864d11ca12a4774830703da0a0444c893102e60ac41a58a6d1dd50d4e03283e9060312944ab42d78522129447a80650afe126c47d83e911ed0a4602086f3076e112a10cc69d25c22c820a6c14d0bde17d455581f515c505360f4804114460f9c2b68aab03ea07bc5718ae107660a4413c804f029a1d2c19541eb80ca010431f89610afe0fa44bd41d993120fa44b3413f87ca029e32e84788143292c48d809b112501960208065027e076410c82d7014e061c050849b03d5028602080a7014204fc16b86e9124a0c0404d889c860307640208219014e01942548186814304fc0ec82d700ca245c04d80a1111e128c49d41879502252c4a486e7127d029e16b821903b219ac09f80f300ca061c02084230842105400b800b0c96029c1c384f90602128c1a98d7f0d2e0e342c6857f03c608bc22d86150c2e1b6a22dc9170136223a1c6c78312890d4e197878306a50e1e29380a68677170466280ff19210c0605382d703b204fc0798421082a13e448e84a30136225216bc1870846005c16b830104590b5e0ec8219027e03cc0208421082a0b5c1c389750cbe0cea1c3c04104320b5c0ec83c90aea162c4d1895b132a1bbc4c1848f06b70fcc4bb433b830e010410c82d707921eac211842103b219ac15b86511afe1a8c09f835b12ea3f1419d854c85af076433582b70ca235fc10c813f01e601940c380410846108420a841b12962524373893f128a153424d87ab1ff213fc3578fc48433076409f80f300ca108420a83e707ca)))) (q (q (ReplayFast.packedGroup 6 0x19200ec02501de029c02381870082268457288eb003a249c0a68913052a0f7c1a18eff1205026e04d88ba829b061c012804101de2b94475801d124e26841878639014e011c0f6814d063a065c1ee834314ce240a0cbc30f0cc60e9c1d188cd126e12444bc86750166498c423414d8baa23aa00ec187065e029c023842308420d2c32d86a31afe0bec00e85d4804b03bc0c380650082053416b8ae511d600940cac49d113d05360ca80a7008e03bc032814d00f606bc535414d87be0d0c0a68313110221a443d8b8710dd06562e880a6829b1adc779829f110221a443d886b10da18e40e48a8c81df029c023818700ca0c7c077849b029a15fc25282d71de60a7c0c6414d81de126c053831f0cd6011c0c38065029a28a41ee82eb075235fc32684a505ad053607784a50299060e4f888e111a60734467414d81de126c0538187029a09fc4b689270952027c44f414d868603bc24d80a7063e19ac023806507523bcc13d82bb059206540c18a030cf646343a38473144205320c1c047014e03bc18f8ef30cd6019413d82bb0592126c0cb818d01de029c1d480470c9a0d448c68359030621920cbc047014e0c7c077801108361d1c03a850500d505360cb819907d223d448388d9029a24620ccc90b11c223ec0a6891e832f236c48488f7029a246a0cac49b00ca161c14c818d90f621d41f4887681df03bc0c3818d133a0f941f3864f1dd21e9a077c18d032a255c02380a7063e061c4ce8ef30cd60ea41ee806504f60aec1648421082a13dc0cb8a2108e6193421083e707ca005477483e301de280c10b88b4832f076403241958956127c0c680170016065449085910b0a07844dc41958ff60636053831f014e011c35b8b20829b0c0c533411d853e21a2053c159023a25140cc888f014e16340ca40a782b204740538421082a24e424f84f7032d029e08e8159014e245c0ac849b127612a404f888e823b056402089470de224fc05389170c8a061c4a585030a0a24f4460811d111e05345518159013e126449d414d82b2251c1578305029a24a40ac89470cc60104511818712960fcc4a190c10bde07a20a6c0b302b2251c33180411446061c4a583e707ca1a7477483af25c217842f78ae315560e7c0fa878b05be205c3f788551016250432c893a823b05640c3894b0082251c378893f0a0624f428288c10166029c48b8305093a1f9c49d40a7830e05644a5866d00820f9c1f282b7029a251c378893f014e22b40c68d7f1dd21a0c4948ac903ae24f428288c1023a0cb4059816f0f32223c3f5849d101624ea0ebc3e507ce061c0ac894b031a3ba40a6894700821bc449f80a7115a142424888c1023a05bc447418d82b205344a380410de224fc05388ad00ca197432d893b12820fa455184a70319029e0ac8041030e252c053893b03ae2a8c246893d0a0a23040598159128e0104511858f20322b820ebc159014e075c49d40a787ca13bc05341d782b2061c4a5806508460f9c00b83e507d2250432d8546829b05644a2858b029a24e20c1c421082a126c27f8637042d05360ac81990b1a0654447404782b2011c0c1814d032d06662bf894100ca128c49d83e9095624e20cbc9450afe2504032819912760fa42c58938829b05640c18047029a2514210841509ee128c24f888f0b1a24e40cac02511ad05360ac8183029a060c0ac80470936065c456893b031b027444741838a56060a050c0a1111a22a404e891a81430284457809f110d060e210841b03060ea41d3851083070634023831f07b60654023818d118a060a0ccc3e515fd060e2bf81af030e108c2108415002e08b40c18371043211cc27e88bb130a240c493898f09ba07343f04195831a011c18f83db0846108420a8017045a0dc427e8423002e152c21184150bb62314023801508e628840ed92ed11fa22d44c491370b8a27ba0c6c18d030e17444ce83cf008e0c7c0058011002a1bec37181950d1a2d8a0cac4210836064e0ab87ae831b061c2e8899d008e019420d83af1d7e10042bd8956808f01040c681950332011c378818703261c420ccc29f033627120cac159008e01043788194831b010402386f102b206340cac52b127d05360c88872823b005421080f102b22304494868900821bc449f88ad15920cb406c87990f361d1408e84df12760f1c1cd82b1030e05644a58041144602b40a691ea831b010402386f102da061c00b800b002200540c680f30326164c4e2929b0752061450088f906c2086449786890889064e02086f1031a05b40c4819b033221fc433888510c6064c10c8870832702b434481ea831b06340c9819b10c9063600b800b00220054459818f2535060e1d1831306de0f6a023c18702b2108c00b894713420ea402383130306152c1ed418382b2251c0208355070e2712023c159128e248c1c3804703ae226a023c041138a26040ac8947030e26842108415001600540ca8183031a232407588b709fa011c26e82191266036452d41d79102063c522418782b2010436b81870b2610140eb86e5128e0b441ad8387833622021adc0410dca0d543d383a312460f7c1f08371063a291a168c18702b201040eb86e5128e1b5c20285930846005c18982d10d6e0d2c1174355853e22021a5c3130746331a168c31300821b94211801702da06240cc81931192226c45b80ad05a2) (ReplayFast.packedGroup 6 0xc0c4ce42e385c6010215bc3e707ca0ada16ece7d04510b5e147822885a3271402042c9857e009400e890106ba0e2c77f88e88563108c00b918b04510abe8a38ecd21290a463298af8831b255c1978291031a0abc158830102b10ac60c68291127225441688958855f24e44a8895d0dde0102148c18d004a0a4414d82af075228044ab832f15f2195432584b4855f0a440c6895107ce0f944ae8957065e010437589590cd6192c31a86970f4d0a76026807a853700941498b20831b06344ab4291803a256a0ccc2bb04f60f820c6c19911b20a444ac830f003a256c0c689530c7619e4422876f12b223644a988f5151e241c2f8859885232364012832f0a2e0f9c1f2866b095215fc2478291003a22444a9894f0c8e256c18680af0cd211443258af90c6a2574341869712560ac41ce829b12720a7414b890711ea07b486e8e84853b00744ad866b065e0f9c1f2864b0c6a1a5c495829d0d7e23d4141834705590a7600e895b0cd60cbc1f383e50c9618d434b892b05621a0c2bf89530c2617842ba83528537009420a800b053e066c1ef807b06fe01320ccc1990b1a25620ccc579004a0a74197801d12b606344a981991272066c18d83df0c120f8430982f50d7d066631d801d12b60104197830b0dda19e44ae883f15f21e0432b89191cf223d20c6c025065e105432985d30536010457c895d0dda24e414f819b1b663fbc03d402590fe0664157818d10ee21fc19780250caa2be416e85df00810abe24d82ae831b1194032830903320b5c25482c903190b5e1848199065a123c1a482c908ca0b74032804110f60b5c1f486ed12b10d26281819885930b7402084d910fe009432982c8865b0c24232887f03320abc258430985ba066425284a7065a0c24185889a865b009419683490ca621ea1a4c2dd10fe01041a486ed0b02262a1a4c87f065e009457c8581131d0cb632382dd065a027c44d8679111620fc3c08e78865b14f4012801700160cb4491889b0cae027445b838113b60b4c18a81e0865b0b7402086ed0692010416e86ed06590d2643f832f004a2234203889e865b0664012809d110a2194437869109e226fa15bc2b70cae18d2188c35711e10c1634890e085a31bdc020419983320102071c0e304590a6e1f385d30abd06660cc82d110e60a6c43c42e38e162512168c0250c960b4443c42dd833221ca168c19910e60094377887f05930d24442429b8dee22020ccc2d1004a066443b86550536002c00b8011002a0b24276929b05ba0b8c59442dd85a200940cc88770caa0a6c02083db05c20c7c57c88810dd62212168ca9900490b261f28478853709ec012806505760b4432a8af9110a0b7443f829b004a0b44020800b0592005c375888109461a5495d8b7e85bb0b7443c430386be25fa180c64b15f10b760cc8877004a0f942768a2a85a3066443b42c98332009443b865504fd0a3632a8af884ff0f94279847883b33b74405419984fe00940ec819910fe178401286910cda0f9c1f2832f0bde18d443e86530c96195c43d888110de2034632919083b3221443f806503b21604200887483b31194146887900ca21ec0c681d910da0b24429857710f90b260ec886d08ca0abc440827f10f6206c3b88a8f10d507660128295074a0df40ec886f013e218a157c0650afe12940c6428d80ca0104375888110fe15fc2c5818c84ff1194434887f0b0601942c7818c84eb00bc65c421986220c244a341fb87564bd20f5ca751c3107a60fc8c0504f105660ac801d1291061e00e81871345071e0dc81c682df13140b741db8b62467a0ecc31d0a4103a633680e883af0ddc75941d18dce0e820b3c18102cd071618f8ef2804309d401041af857615720ccc3a91db50076352801c832f00248a9419587fe38c20bdc4c503a105be31582dc829b08f4743411d95a6352a077c4191995029e91085368137090c86f4047822605ea012c883003b029c02080ef003a2714023829f0049011e02080ef003a27142c980a7008e108c00b83df013611a41d7822c81370104077801d004b005c0058011002a2204378929a803b00742538025014e011c0c3811d113e05341ef87a706960dc404d8926829b0a7c442411d9646009600e80a7008e061c4ce83a9004a24841a5918d126222d41ac84a71132047428288c6823b05bc06c87d0804b007401284a71131009600e809f1325007607780a7008e061c1f3801d133a0ea4012811d07c20c6c0a68501121d053607780a7030e26741d4804707c20c4c4918159165a0bfc1ef834314ce23f208ec0ef003a00940538047082a002c008841b023a239c18d8299051a019c0248a16823b03bc00e8187133a108c00b820904520f9c2804025814e061c077801d133a0ea4023815907ce18e44ab802507ba0d0c08e88e5061e19e441e8795029a1404486414d91fa299c7738921069624c208ec0a7008e05644ab80250846005c1468228804b0c740e28b2c803b03bc0538047030e0194197801d06360a6c5458579051a0f844d0899712260e9c1d183010cc618e40fa88cd126e160c16b865d124e0c148608194803b03bc0538047004a00742b7814d11ce238c08e86390cc63bcc58882ff063a0c4c468888911a607d41578679107a07ec28288bc829b05344ac830f10ea0a7c77983df162223d41898343120e299c48c414d8802)) (q (ReplayFast.packedGroup 6 0x6c8998dab0fa2086601a80810866100c41c927b264e1f54104853d22f1071e0e385bd080649ec0e281991939071e04685bd038e006c8998a0a838f49ec0cc8d9c830b4c9c8cd8647160502360c281c70119078e1208b72811b023464c8b7d1b5d023604688390faa306c79790331942100c2e18c9c811b10cc2018ca3011a2dca0e3c1850866100c0e3913d1b56392c6d841c7838e060e6d58d990866100c0c1927a838f071c10c81e2840b08146ce42198bc2100c41c87d51e5e07fc2e182059f663ec470b8d0483ff100c6ce802f0bd233fa0f1c1c7080649ec41c82090faa1f4c7a08f2f1d1e072c99f853d07da37146e391bb26ae1f447f08db4839736746d2802f10b233fa0e3c4330806374c6e18daf175e49ec99393411b4107160b1838e830b07142018433038e06140cd8daa830b10cc201819b030a32720e3cca1030a36ba0e2c167038a44f46d541c582ce066c89e8dae832336840cd8d9c82cf059c0cd819082cf059c6ce419b8866100c97141998866100c15a932723363a0c3e987d70c8e14bc0f78e951e8615245819225244e201c05781d88323059c6d0418f801616ac22184291476431a0c6c43713ad062e9bd9326830f002c8a6418582c62dca0c1c20902e74d4499341678ab227920acc43f163d04fe1398c4d0b6e452a071c5b1045d031e32c825681430b049518f7e80cb16842a7405d801645341d7404d801607fc10280188083100c7c64025866e04849a1822e803b08e46f54011847e17ea005c0650022002c0ac40178866491471e83f6802b08fc995400b803a0054008800b133e127c0c6400b80220054232818d009a163c25088e9113a00942c0898d14d220f4422881110121dbc2bb899503de14bc4068439027e0044474898d0c7606341fe8017001624940f181cb10664a4c2a48f27233637fa012c01508ee19cc0088421004a105427e92a7124a01341f383e50082164c77482c8809b19cc0638025802a12640c64015876e004401280150752013402e829b0142066c16183df003a24041898b2d0686267c77f8924818f004416840a180ba004402682d080bb005400880250846005c90e801d12d60ea401281c51402063c183889c809b00540088025053e0074026857f0b1605ca026c01d0022108c20a818d133e163c2c085dd0c2617d4474896b122224040e3863d151900560c38011831a004400a804d00ba0102026c04d06fe00940c7829b07bd013606380a1002a00440c68421082a002c02082f5071a19ac32581991afe127c02684f9061222d2063c18d0b16028400a8011004a10540058041070a0a7c14e40a1802a00440c68421083614440208025030a01761c6858b070900560c680110142017406384a709323c3c25280410602005407186ed069d038e04e889e818f02840c684a709323c3c447893b094a0864246893d015e3c3c3f3894680bb0044020818d09e200940c884a50142195c13f84210836123428a8167002a2a6c1c086d1094e145c2c78611112e01e495c805d05fe038c15681830786251c447893d018e1f9a0c1cdad16f236ba071c85d01c6060c47586ed11ad060e141827d1209038e4a3828311cd02860c680110842106c050848d0a2a108c00b80e2814306342538499014100564b689690dda24ea008c18d07fa009420a80170016004420d866d0d220adc146818b0a2e141400a819b1b6606640268359052201ec0f282990526060c0358099195e31e46468c9702823ab200ac18b0a0a0a343368691056e0054158834306221b4474084f10da50ac60c5828d0562105400582d7065a1b1c16e804d116a0d64295821685bb0b5c0c58505084200541bc80f105ba0b8a196c66d0d220adc1f383e51dd24afc8c942d7851a1a44158866d056e1b3460e865315220b5a171c025032213c409a42dd8316063428b82b1051a19b434882b707fa009420a800b009a064427886d1232619f41a3865324460b7419682e30a8a2622171ce632272373216ec43324b2111a16bc989133224842a2883283170ac4146866d0d220adc012841500160b8c16b827b005e46ac03c804d03160eb442542d785c6002c3368691056e005c0c682dd0b120794012828d082a0b5c01782ad235601e4602804d023e23144d7831085af0094211801705ad0c461a6892906222452171c18d05ba164401282b1051a0d1c14c82e2868f009420a800b005e46ac03c812b00990b761468691004a002c1a482dd0c962be436582bb23da09ec8d542dd8cda1a4415b828d18a20d1c158842307ce005c16e43498cda1a4415b828d18a20d1c158842307ce005c54882dd85ba16521a3c3e71fc90cb66ff8a511ac90c2e1f685c30c310a3620a828d04f6184415d829115690a360c6828d0b1e108c20a85890bb10a3619685bd051a19b434882b70afa0c2c5998182865b108c1f3801707ca0cb42ab8546865b0cb43368691056e060a196c66d0d220adc2be85bd0dae06341fe86a5004a108c20a83e708360c2c35f90c300820cb46ff8de100aa11bc08c83c1115e3cdc49d432d865a37bc6f183c1086611248cd927b0fb21f4c3eb82130f9e3a547a186f907ea3bbc014432d88de170c28c84e0861f4d94657430b964a2f2a184c423082a106c10b8ff914ed0c0e0928f5e83330b841758198831b10040c64301917622dc37688ac85eb) (q (ReplayFast.packedGroup 6 0x16ac2148de9031e0f64310856923b214ea131c1a9205908be2d890a4844f27fc905421590b2426415a420588de3f3c797879109ce41dc2cf915683c71ac428c8f5723f9071e1d88f2304f105d6693822c82c3002c216910680b3002c00d8ed925ea06c44f2806100b202ec00c86a108c2499a06bc197216902362d88396802f005c06b808d0866100c0f184330806392c64e408d811a05840e3817483ef1abc9528838838f071c7a391ec838f183c816825f1da606a400491330fa23a0401a86010ac24bcc11387c082eb058406b8017038e05d20e5c7d326061f4c1028e950cce4bca0bac433080605d47258d0482eb178420181c51b862e545c882050e9a37220b9c66f16b1058606b8017011a071c20181611ed6482c1178d0482c309ec2018bad1762063468640d782c2072c00b808d080605cc65180d70132371206bcdc501ae375c2218ca302ea4bcc0e4c561259505d63e08a070f8d035e651840300fe342c7238c1b007600e48f98c1d006220e493d87d30fb606ec747870721fe01f406b8e750fa105ce0b9800b229a05820b9c1610396005c0468433080605cc0ba8b73080605d404c8611047a2d6a0bac07518ee18442018f81039214f41f68c9c82e7023430881610396005c201807f240205cc6e3803b0e3a3d0c76587191e8a00c48298f3282e708f49b78dbc82c3072c00b808d0866100c0b08ca317522e946e981731bae05d4685820503ed05d665181750866100c9b38f4882eb110c1348ca3047a16dc9658c1d24a615843e892f30ee646620b9cdd3080601fc6008d0a82c302340e5801702e617842198403053201d410a8f8102c214f41f68b951722370c102829b088d05862d586110866100c0ba91710bae4cc435985ff0e1a1f4c01584470412145c15282ab04c617f45218597060a124c18f837f0a1a0aa40b0821720450a662d58611080609a422189fd1aee471c2b0856b25e61f043e38c1b1e5e1c5c015820905320a8a14dc0ed1b910a661d4844304d205d40ff83d114ee00e464e85c3194105ce0e58017011a100c0b98075042a18442018f81039214f41f68c9d1c8e306c4268038839349ec4fa81c9146d085663b80991a0905ce0e5808d00fe48046ea8bad176205cc6e341cb8396005c04682151b8a3dd4685829388060a46219803308920a363ea87d30fae3cbc7a1827f87da34c41f54215801645340468611002e10cc20181c7042a1124117c0330866100c3ea87d30fae3cbc7478e9526063d0c81590ff25e60fd401581f5073e02cc333821105be1e4c3f7881b045e178c3c6845508fd08be6e3880d07d908562018d0d1a0a482c0dc84030faa1f5c92c8f2f1e8626e41f6802b03921a6a0ecc0330866100c3ea87d31d1e3a5481590ff25e60fd493d82510bc6094c059821103b10816019843308061f543e987d71d1e3a547a1902b21fe4bcc1fa802b03ea0e7c05982110ebe1e4c3a4881b0ace14cc3c884bd029507de9b384468397023400b8e83107249ec3ea87d30416084479781cb0c1e100c219856103ee170c6e289fd0b56278468241f79b86374c993842d1c7107663c8875f097a4e0a0e5c403086620e43e98e9507ea1f5c7a18029015e3a3c3ea8f2f1d06199c7ba81d9039607dc2168611156a14f49938b911a0a00cc81585e304a61e4416f84b926d507de2e18dc483b3370c6e99327085a4e120e5c5c31b8d071e7ba808c832b43fc74181f5080649ec91b830d0c39059e0e3814a802f005c0b38c9d1b3a2e445ca808d0866100c8e4838f0fa61f5c7478f43206a4104682807f1b8d005e0b3808d04f610cc201801700fe026463b8033233607dc04a81d8802f059c00b8195011a072c4e841ffa23e29620e5c6a9208232920cac08d04f616f40c14173832a14646ed401782ce02342018175170a325c35480991b4601fc3088da513fa15842b492f3002e063c3e08da118363cbc01c84db07d5059e0b3842b011a09ec0e5801b1d9e44cc03787d1006a05cc682808103b3100c41c8e8324f648dc3ea81ef061a1bfc10a85350e0a1daa0b9c08d0396087c0b941cb811a367413d8433080620e4741919b24f61f4c3eb81ef1d2a3d0c1fa922703230c34057821503b21da20b3c08d02ce100c21988390fa63a541fa8e8f0322087c0b98dc31b8a41046e3807f0b4246ec6828033230643fc3c682530166052c25c81c78e921fac23f4173880610cc0b94167885a02342de827b02ea059c0c18b971b3a1844837821f0ab23fec2d785ad0a72118a0c1c43308064c9c8cd82b51d0649ec29786470fae07bc7a1916d061a489a046c08d030632649c58daa8307071c04681831b5636c40e2c4330806392a0c1c183011b02340e381c5227a072a0e2c403038a327441c802f0fa631dc74788590bd1072e0ff81cb1b9200bc15a87d31d1e216468741cb83fe072c6e28d9d107245743ea8db51e8208e440141cb83fe17842198403264e0ad493d853d0fa60824747933f039507fe11781ff080608120ffc43308064c9c93d853d04124cfc0ff422f8806371c01785e91a19071e117808d038e09fc64c80938062100c8e4927b071e1efc3eb81bb1e861c04049802884ff36ac2198403107249ec993919b0fa61f5c0df84651e86149c07387d1006a3ff212bc4ad0b1612ba117d13d038f02340e38dab045e4e2c64c422f9b32) (ReplayFast.packedGroup 6 0x7ce020812d08563fbc020812d04f607cc0fb806d005e1eac8d98c1d01fe27220fbc1f3008207dc69c8df913b20cca0fbc42b227a346410a83811c1907ce020907b008204b40f983f30333010415a8f4b033107ce020812d1ebe00242d8851a83c716c4950808c83333d7c00485b10cc20d649c340c5810200d421980c480830d3c08381990082078c0398f75012234dc0f9931b0256002487a84190a3507ce6fb85bd1c660b0411f89e703ee49b475d8e5883c706640838d83006a02042198e1b227a031641c87d50fa61f5c74186ff1d2a3d0c1fa8029018a14d40f980351be61d6c3f6881b0ace20c425f847e808306640838e57071e09cc0cc81071b0600d40408041141637da020ce1b159a083c02081a90e2a1c3485a8f671d1e091c8158d37139e38cc1188284820f0d3c1de824d0332041c6c28f7519ea05b40b38d871d4e3b4c307812b1d020562083c24d077a06640f1809180e63b3c20c810700363dd40d88ed718ce0964315861f043e3f7416782e70122008c00c41e38202020425e8f7507c6078c69d82271a71078e25e808102020f8c03981e3263604ac00490f5083234bc1168247064a40ac745906883c7040425e81e3044e38dc6fd823f0d6a0b044f3928313f10f8e12f85b71a5d0ef6126842d069e09ce039822fa2a62d54004822e849b09cc0cc834f049a282c6b58081020212f42198e1d044e387c7d985b71f5e347a126c24d077a10cc6c284490faa3d0420d83e319e9106e0368fb3020e361c9ab8d7487c72a148c1824707c50ef6768806d19ea41e45428d86849b10cc8ee873d049909ce0cc834f04e6101c6ef8e1d1ad6089c70f83bd09d2347a1dec22717d22fb40c643ad82563d7a139c19904e60e7a024c06d00910cae89e8cee84e70cac0cc84070202020425e913d1bf2344c1138dfb0b6e09cc697432b869e0cac21984490fa63a547478a8502da052a1cfd13d1ac50d262d88dba8657066419541e3983a078c72f432b880e040425e8a8508660ccc22491830faa1f4c124824b1f9e1cf41838e95010e41a42d285a3262e480c2b3881310321e5c3f7832b248246b2199c7ab1bf239747c6843f0b6e4b320ccc199069d08661bc933c83334da43e48199043209ec0d78333069209941d64349843209ec0d781c51a2e38245ea8154866706641be83a8843316f401782190bd20d2468b42198b7a00bc2f08f6b066507d60e28de2829743fc815931724060e7c0fa80b302960ef43a4419983321f2410c8073258e3b3c6c98413082e1084040803504f63e0492a83ed0a5611c4857870d23ce00ac06582d516ae1bfa10cc7c9043200bc71583a3030908660cc87c91da201b410c8d6f19f2085483c8d948433006c10c41998f92106c0cc84231eea33e2211c2911acd10867ba8d4688371f240cc8d6f227a359a1a3c3471d4506660cc8035082b0a3415a4407869e07640369117000a454a1a3c3470e1d10162d8819726e50e5e2d88197072d07660ec819b1a3e0fce89e8d1283b305b43e483f303b22a146ef41d982da27645f68be903b2482a1f9c5b10b7a2c94216840507e637ea202c0330866072c22443f38c16427c15bca1d0aa2155c15b43e9846a08c460e43e7a08239621f2c25f1da63a0430043e39f62361a1a6c4e306990f6669280411a310f263a681c0878f17842de913d072a0d2e1a58df68763133414e429982da059a0fbca1903ee0a649a341f79432168420183b11ed607dc34343b1a32a396a1d6cd371ed6345a1d4c4030bd10e9e9b08fee874b100c90587d31d1e21641be8e1a8747100c90587d31d1e216469c819b1a8d0616741927b041e06121cdc39b0856215c1d0c01b2266087c8ae81b11ef63f742ad885121b60b3c17382e50046006405e809108ba149c257439d8a7a0afc911439b803610ac98284d0871711041c5424d849a0c1a1cad27f23050e4e0178e5687230df46684185880610cc93d81ef03090e3e2168e56871b110c164418f888616ac30591c7031d076e264812903b50e2e29384c31f2a10a414e816f88520d6c0b743878856130c164438588560e062db82b086fb08542d0843307fe482c3ec882b0bce3dac97c819481730ffc7d480c90e1e1c3405c8f2f1c860faa1b7c1f5101620bc2b343638e6603e21b0c32d03820f0c156435f8856130c1aec44105390d6e361903a82df05bc86943598d9204c4330435788561b240988a5e86ab0cdc93943539fc234a20b9c26902e5028611f810b01410d4642c824f0eed0d3e93b801683ef07dc7054195a4161f4c8c18e8f03290d3692a83ed0082390c386434b805e0ffc2f48d16869300bc6a38baf1a450c262d58551056f10fc15b8308868f3cbc1f6853d067310b455a43339c12378c10a8d16865b0efc9b6431184e608a2023d115008d0c2621f91c71d520a72183c0351c210c162de8199833249ea154c43f05510c0607f87d085ff0ce411642f58a323d6a0b3c0330866482c11391830faa1f4c12988311d1e3a5425c90ff07ea02cc0b3400b801628ca171c00b114907f600581fc8177002c05d40b5801602d216fc00b06c50b760058b5285af002c79242d180164482164c00b1f710b0e0059100856f002c34942b180164202154c00b22610a7e0058eb4853b002c21340198016006214dc33304de08aa14cd0fd203e10d20c7c00b0c16))))) (q (q (q (ReplayFast.packedGroup 6 0xbd685c92d4851b0bd40498bc51782063c13d8ff307aa100c0ca8dfb0c1e0a3217ac093178a2f040c7827b1525086e00b8d1323f6086c6fc80638c22018a10dc07104363fca146c5b705190b6e90485c0856b41fc301428d887e41ac10489d484fb0c6c1ee425d80e2307410dc3d5144907de220821b044607fa033d02102a9018e0388b411e1a097400782a700ce018c1ea82db02a2439a0edc2c1022a02aa0c7c1db04fa07dc0c7804118f601041498ca8831f076c13e81f700820ffc3f8804119520a340c785cf07150a3602081c5197d09f60ed913d060a44f40fb81db008200bc63c83ff00820ad410a8cb30faa3cbc1a7830b07fe0ad43e98e95240611ec74790ff027a2f9a139c02f190907de21981db25be481a0fac109002d076e02081f5197207dc70f84330806076c1398e1a83b7010465c8ddf0806103c70e843316e6076c3df41f5a27a07d4580827d1bf1076e57b81db0b8109f65e38bc3008210cc20187bf16e603cc57b81171bee4c2c0ed8861217109c626284f684db2094912418f8b7a2c940c741f784da07dc138827d1bbe347c2e7818f2592387213ec3f3227a2f0c580818f24f109c61368041086609c470d840304e745a400b81c10a323d242238af70faa482460d91991ad509c689e8041086637dc2019169002e09c428c8dfc84e33d242238af70faa482460d91991ac509b60fb834f008209b409f8c7a84db44f41a7804118f204fe0ad813e83ef07dc0e584031bbe2fb45f485e1031909360919209151107de02085e103ea32a45858b0f080606320fac041227a32b20f3c4bd0e820204192875881d31434259867d01d1076670d81cb880610cc93d883916e61f4c13e91be81730bd40e040918a3e4182047c23b16e501060478041025a0d3a047c34f011e4124020408f88060d3c0478091049a0102048c0410172049c2158fef0172072c04780410172049c264842b0122119427c852d069d0246219913d2336344a047c0410172049c264843308921f4c7478053027a30cc07540458726351a020c40301222c94020808f008a006c1a7811f00b6041c87d8d471c56318c72b83a309c639bc1f681b11fde0e9c29e81e5082e09c413681e1062a3902048c045008202441a7810780e6047c3e5409181224da40224091869e010402d808f1a6e023c70d83a5078e3962047c08f008a0d3c03987cb023e0242047c34f08060114083811f00b63fbc7f083a7083211641d5808f1c5209e47ee933f05ca121a047c11f1fde106422c833f082e053c1d381b100b6076400d843304da008c00c808f25c60e9c7f7841908b20eac5c08b4903ce212474c91e083b3047c8c18247074d0116201804483771b84302401d80220072022c1d90376011405c834f00b6047c0fa90f71a6e351c7b58ea71a9107d602280b9069e016c0dd8d23227a07660dd80450172345c0e5c05b069d06ee0dd81cb008a0d3c05c811f21ee01cc02d81d91a72170c3de8ecb0e2e1f5c8f392450186145c8af41d9838a02e402d8073023e0d4c11f81191365072e0dd80b9069e016c02281cb080e34e482c83d8839744f40e28d1e837702e41a7805b008a10cc9718d12808b01141a7414b80660a32022c14b0172047c03990f5008a1064004851a829706ec0b680b901aa052c0e581d9074a38b20ecc1671c3e170c0ec87b2839707d42f0816d0066072c2f083a91bbd072e0e583c8829702e441c87d31d1e3a54542816d01aa052a0fac1f51c3507667478e95029506ee21981bb03b238749718e2a83b3101c70d82911bc506ee0dd804f03b20e8c706834d1cb907660ec821513b2101c6fb41d9837602e408f804f1ebe002485a824720561ca47a18f8d03b238220ddc5e10172047c0dd81f704e60d2c1a68e5684e7178419984e30b8507de7af8009216a091c81587291e863e34203860b033237da0ddc1bb1c3a066c71541bb82c202e20cccf5f0672002429e90b507da091c8e140b9817207dc0dd8199008210ac19585bd19e200bc6b540b98702006c020838f033206ec5b2838103722da40ca8273002e02e46b5427384e60e021c7d04707350e061c081f7037606646af81c51ad50e06020842b06570cac1a741f7869e07dc76f8040865704b487a41f7869e06640dd8d7100824ce40fb41bba4ee01042158017025a43d40dd8041002e0664126c4331c2a41ec232919b1a3d06ee040824d006a0664219832b07022fb45f48e1f089249ec0ca87d50dfe06ec0df859c87030cac0208017025a09340cc842b06fa07147f78de68657010400b824d0b7a0cac8ae82e2865717840208017025a0664543824d08560cac1c08bed17d206346ef4381838a2ee42da43598b6628d2195c017049a16f402082e3825a10ac70a843f05c63d32126d277002e0934139d3810081093600b819900820934139832b05590a36146920a865700d40cc832b1bca105470e432ba6720102139c45f22c63072126c01701fe0204020812d085643d41a18041033207dc6f28e1d1c2a0b0423280a90e6e0faa0fbc041025a10ac2d88f5f00124e1c7a641f397ee44920ccc34f03320104096842b03e63fbc2de827b073e00bc1958a850bd107ce0cc80c5a27a03120ccc1f304f606646c2802f19f608540c24199808204b487d81f308563d7c0cc80090096078c6b1806d0c16083c67a89f71b0d) (ReplayFast.packedGroup 6 0x112038c2bf06d9011635990c4808301541b08c491b5900f670c91391b59005e2198403246201042018433246a00f400b803b048600e40e2809100e20d3c02287231a5101161a78091007a071400b80390076100c015820900e201141ea90f3169204742e0407184862c042018d1f055a43e40c14017880610cc00b92310083112401e803b080600c404881b908661f4c3eb8e8f1d2a4c0c7a181792069005e201843323be071401e8091007206440c780171a72063460e4017880610cc22487d71e86100c01e8029018600ac10480f3038a011404880410676496c00b8071022a34a2038c4bb02a201c40038013033a0f5c84d4191807a00e40c78a63007a00ec0e2804500823ffc11b82df1a51063e01e8039038a0244020818f1a7227cc75285c0831f01145188090831b043c3918016817310a47f5408f846e1ae2022c03d012206e40228403011e02e46158c2d031a395c580818f032a0f9a0c6c0450366011404780b903b200f205cc0b9007a013c54a8403012206e45fe8bf9242e081c6bd40b9839600f2022c091008a02e40478d37031a02e40478d37008a024403f83e68173011413d81af007a0ffc1e5819b0172064454a8c6303ea074c0aa920b1cdd074e96f803c832301141ff803d0132424c04840b9807a02440dc825d0071011601e8433008a07140478e1b1c66100c11b8b72811f2df401e4045807a0114047818f022e00f4022808f031e10cc05c418f9602386a05ccb010171023e02285bd007a10cc1ff802f011e42c46914045831e011401e80910b8206449348e568323045c01e4045831e066c0c88044838b4e2c01e4191812200f493485c0831f1efc01e404d809a15b20c2c6af0f45060e2e08ea5002d0316214930c807b49dc01e40ad88f646c201ec03d01224104056403d831e01040c185bd007a09d463d403d880610cc0c188390fa63a541fa847b0fae3d0c3ea8f2f030a005c020852d007a31fc03b925523ce0314232809d0186074a01ec1830b7a00bc0568403030a005c02080c5007a32420c2c185031f100c0568395012106160208403030a320c3e48c7e830b02b47d98090830702b42f08041030631ec0c28c7e830702b40488041219a09cc66941678a561b7c6db40ad82ce010400b80ad0306321c1d48cd4815b02b40b3804119aa0ffc01785e9190d060e593826482cf005c0c181c502ce100c219920b0fae3d0c3e98e951d1e1f54797827b012214b41fa847b0322460c0c790fe83233a5421983f51d06159404881b9008231fc92a91e7032249ea0c7c247027a17cc76b4167802e02b40c181c50416010420181670722320a0b3d20b0faa3cbc0208167031d082e0208ce10336334a0e2c091031b087c8794183815a005c0c1818d038a0104201820b18f60df465c420b808201dc00b843308921f543e987d71e5e3a547a18a8507ea31fc23d925523ce1194061809d018a14b40e9cc7504ae048c4e441c5808232fc642821519a506362018041030606340e28cbd053231ea0e2d20b0fa63a3c3ea8f2f00822164641818f8b8631fa0c6c041197e2a1464241838806482c3e98e95030610cc2d44183880601040c1802f0122482c3ea8f4119a232e4113935719223a946624183808200bc66940ad8122010405685590306338c85d85bd008233040c28cd4830702b40208182815b02442ac818d0852425c056818d085202442ac8ed925ea16c49859322831b063c0c681b38c22024410f8b4b17ca100c2ac84331db24bd4123837721b640ac2ca87290ac21f0c1fb418d815a06320c7c0ad080601040c68a85197a066c65c418d8082063463f40ad815a16f4592838a815b01040568ce30307100c3e48cd4815b02b400b414b8b5e0ec2067c5ad036502b60488559080610cc220815b0a56482c3e98e9507ea11ec2868ed91dca45c2048c091008202b40a580cf19622de428c8cb48297024402080ad1959033e0a58041015a0244201834f031e14a40678cb30c1e082c82840cf819e052e056818f01220d3c020911918f1033e02080ad01222c145848403031e09ec0ca40ad831e02441a780ad019e052c14981828317020407f80a883070714020827b03a609940c5414b8306100c0a54183819e060c0e2c27b03a60104132818d99060a345bc4183880610cc3088182819f010406781c50319033e0678403008214a41088033038a339c30786770416495410d83ec842309ec0e9804104ca0714642418d99c21f345bc40cf88063dac020827b03a609941488c848183033c0ab80c0815b02b40c6827e841710fc5d940ad84fe00cc20184331c9a00a40158211041620e474187d50fa6199c7478e95260640ac87f83f504a6178c056879108aa34aa146c519191109fe048834f031e010413d81d304ca31fa10dc70d23ce00ac0df8c2f05a906360c7827b0066100c74188390cce1f4c981818c8317061c64341838852062a048c18f012209ec354821b030509761ff84330e321c7474a8f431d960fdc75091e707d60fb40f7830d0a5e191c8b6421b8122432c0488017043647cc0c7809107fe026403186a904b9086e1ff80310e321c747a18ecb04fd02465328090812704bc51a40918126063c13d8bc1178a086c1468df708060242146c093031e005c10d828d1bf218445e28bc1178e09ec543852d080635ec60d803901e6)) (q (ReplayFast.packedGroup 6 0x3b5c6338e81048e270452e847b027a0142180d2511ef50ab622082ac8307060c7d3429f8e6a4bda02cc0591da1002e0d892f5053e002c0ba833d21a10bfe09791f685df090c97d42a988560ac415485270b662fdc073411d87aa04720edc03b0192076a10ecf7b043a3b5a16ac153211900b604080ff058200b215ec32516cd0ade2d885da855f06dc11442ad899e02ea155c183269d0a9e08f8ea6804b0d54212802485334d5c12788270efe0e62149c2370472336a148c017197501460289202851b005c70c4287846e08ec60e40a3858204540514283810200d405481bd0e0d09fe1e082371e5a0a1a13ec465224909362948153211a0cf412642758b6202c20c4c54504e90486924907681df04bc2648bd9066e0484927811d0b72062407741fb83f64a6213bc3d3079a0bf213ac46f143641da139c75d007101463e3872f00a1099600b8e2484bf48ac9368a5684bb1684157421b8436216212bc20f07d2400a12ac2370075094e1728278832b065409d424582162902113c0a90e72139a10dc72f0395086621e912a842b16c423392d480bf049c264842900963d8403c86d300be02ea108c0790915022626980130111076e87881da831f063c10886f70dde2bd2108c18f15de1bac575412182420912105c1fb1c5106ee22182770375081e24081b2830b08e40c2401d84f600720f1c42903c507f611c836480b32c3402c41d98c660762044c62b011107de01a8bcc836711040d9403d96aa00f2063c671018d05d6212817483eb16ec17f41e788520d6a0ebc65703ad033e2aa80ce83b3189c23141d384322052044c6250111002e586800a839700cc19441c5826a0bba0d9c15b1075066e2658a9c83330c6c5bd4195a49e04d20c0c00725f905fe0bf81810555063e5798af10dda2ba20c6d0770fee448a0c3c46f20e9059e7698e81163d055611e82330559000623782c1000202a201ec42d007a024608f804a807b10b41cb4021807a10b40108a1f0c1a422c329827b035e0c2201ec0212082008413d81af0c1a005c0b3803d163a0244640826908860552048c03d002e00842d5860d02ce4a846678cd90802024201ec02102ce37c401085ab0c1a059c13d81af002e00f421f91c7033609a40aac9fd1aee15ac37081f7248607fa01ec155004216ac30681672542005c027843b030e063438c871f1d1e3a5475c90ff2056091c09e843f0c0615841fd847b00ea0a942b985d722e21a942868517182e00f46c04187802e372c8878d8a82ab00842d5860d02ce4a8413d81af002e05540cd8187032a1c648cc818e830f188c7274167802e059c0c38199195e005c01081b3033a32020d9c01700aa336466781b3193e044c010860d0b5610fc20093590e1a1e7c3d98cdf0056483c1f641b3802e333c00b85ab0042183413d81af02aa320400b8b171636008413d85e104a9066600b819902ce00840cd819d82ca2bf20cdc6231a6906660b381990042013c306825f1da60cf403a8ebb04fa0a9a0ccc01700aa04540ca87190071059e0b3802082ab110c8e38154832b3a5474780210c1a16ac21f91c704f606bc21d86b321fe40ac1fe813d048e180c6bb85610ad615a437083fb08f614ac8b080e882cf183412f83e51da63a0458f860702ce4cc20c7c6231b01059e86b933a82c310a4169865d0d8613fa05fc10b060100860c38020808b05744164021802e01147278017008a388c01080370c1616ac05f8d3f00ee100485b830f0ab24bd492390ad140a275411b828300aa0dcc50940bf804200dc00b80451c46100485b90cd061d011600b81611c320114010816120c21c64747902b048e00c42d58017017e059c11981e71b01059e76c8df4817f011401090610e3202fc3058e8f2056091c74a843b0b5610fc30185610a5602b41fd40bf8042058408b90610e3e1d5400b81671ca9011600b804502c23862022c01702c202fc69a802120c21c6474680170089059e90d8dc0817f058400b8d350042418439087a5022e059c0c7823302a2005c72a8efd24120c9405f418f802e43346fa41678042418438e8f43002e059c7f38dc082cf008401b807b002e182c2d58443238e0af40b28fcd0f6230845db800d000a003c09d8df504ee4a240fe4161982a008205fd21900a901163bd8d808043005c0108cd9002e10b4621860b0b560adc19c40218042011405f842d0c1616ac00b843f0552471c14e84cb032902fe2f08017017e2fd45f88254817f41e4305816102ce063c00b81b3017e04ac02a418f82ce067205fc4010331011630585ab002e10fc667803d88020112010c60b002e00847118cd920f237fc7278401068d008600b80210336063c01e8d35085a005c0c88d811c3200d4040820f038a1c3c01380c9017e37020e2c5ab0dfe06a4188403d802e00f469081671a2900f621680bf007906ce56d8d64807b005c0ce8167080200f20cec0172282367a0c7c021031d066e0108161031d06566128f1d0671064600b8df4831f005c65d8caf199e059e2008bd68043182c00b9079190200846498ab1199e12f423784010b861ee49238eb9214d008600b9079199e005c83c8b19163a156430584012272170c64f87b3099e3a540a88021088621242958167236220b43d7847b09020fe42b0867e831b46648b387d0830704ac87b40918c1a16ac00b8ccf087e) (q (ReplayFast.packedGroup 6 0x1543689195078608fc56b8f1f149902661b08017802e10fc0278401013e118c87c90b10132106c1ff82650a56130c86790af08421c6438682870e3600e204fc43b0802312c242809f04ca072420d82e307fe170c3d987bd1d1e1c5c74f8f8d048e3ec421041c9890a44e489683ff05520e9a04fc40118961214307809f08360b8c03982a707fe092c1d3409f8802032489c82490a4e0ffa00bc0170392135c0b6843f0a561004059809f0f6a101c202840f1af6130c60d8f2f215e00e41f5870d013a489a0e4c01701de432c05983c681df013c311401781de005c0e440979d1e1c5c0bf4017887e14ac00b81ad012d075e08c82390782402a0d6c16d013f10042e187b31d2a216c23d843b02f21ef438b87b90daa00cc9818e8f08de43fc8159227005605fc65b8149028e07b406580810202168c141878b035a428204bc4010a5610fc04b840f22b20e047d8824720561c9c9b18728812f130c70a90af1f05005e0b6843f08ce11cc14891ab080245641be80170806170c3d987bd1d1e3a34857871702fe41a42128a10802f45641be8401087e130c85784370e1a1e7c3d9922707d6025c232809d013e16dc0eb8055002e0f04357836c83af04bc22c8f1b03ae26da0e4c5e10392098c2f084010286170c1e387b322b23a3c967838e84c710fc2f08143070e0ed20e4c143088903be0e480ee8497273457d83d500a9072621f843b0802170c3d98e9503920e0a0bfd0ff205600a4789802a81df09ec15d85e10066092c201847f0802050c1da80ef073602040bf838104c63ada0bfc52b00e6183c21f821f1d9e1f2c5c582a502fe105c3d782668287100421d80c91f522b9c387870d02863cbc7478e9507da0fac815885b070614fc1b7424b8c1e092c27f84010a5210fc27187b31d6e1362125c60f070a092a124c43f0491092e21f84450a4e0324124c401244e138c38642138a3a13720fec2390d7103be1538402816740cc38e8f430e323a54747823b006610ec7aa90ff10b6092c12480b326063a5411d8401216e1b7475e8f3302f23ff41098aa4812f14b48ac837d04f646ac233835b080210ec019812318fa3d043d08f2f07da0fac2a1853f08ca11ac27d86a501de015400b83c10b9647042d2824704923f4442f83250dfe061404b81fc86b310fc29382b5105a1ebc73b42e38a5610ac09682e306b213b227fc45f05c5120627f8054856b10fc2618527215e0ff43078e8f21fe04f4910843f0986149c28882b50a1a1b7c2d985f9090218d433e859a856b10ec7478e9521fe40ac09e8247056913fe11c83bf09d3015436883df09d22b5a090c53d024113de04080f52409098e3d982630df913b621582b089d31abc35a83f289cb02043a090850df9138e857842526b10a1e2db84e31e66493c14344e38b82210a270c1030761137e0b183c6827304e447689ba89bb0f1435687f489b741040c844d9a0820df20eed2f51db206c40ee82528487090c02a44d39fc20152268c3070e4e44aa129c5b125ea3b640d880b10756094a0eac545228e08fc0ea44c79fc20ec2262c3e9144e0d8225dc5b1032e319a16dc2db0071000608c8000894f2c3425342a9935a0aa2077cad301dd076631581d8897306d487444b3885a4cf2103c4cb040d07fe22081fe85ef0bdc0f04355a4a610941aa44ab887a00cc2d0929d228d12a642c8392894f16c485a90e9106d0cc63ce8330894b3c643e044a380fa020481b83b0894347cc02a449f848600fa122c12700aa091424ec42b05a6195c32e91a487df11941f7449b9f0a416c7a84499841e0e3a194cfef03210a4e194850c802f005c1494041802e01020f5c01703d5124e00b8ab08923005c2f6448f802e2b52246c01718a9122600b8e68890f005c5bb4485802e313a23fc017188d015600b805488f3005c58c4473802e2c5a234c01719b9119e00b8b1a88c7005c66d4461802e311222ec0171881116e00b8dce88ab005c62d444b802e2d3a224c0171731111e00b8b9c888b005c64f4443802e324a21bc01719bd10d600b8c568867005c5cf4427802e2d42211c0170a45108600b8e008837005c6e64415802e389a207c0171c45101e00b8bf4880b005c5f84403802e33621ffc0171cc50fd600b8c4287e7005c73343e9802e39421f3c0171c9d0f9600b8e5487bb005c6e043d9802e34d21ebc01718490f3600b8c288797005c72943c9802e39921e3c0171b590ef600b8dd0876b005c6e543b1802e36021d4c01719ed0e9e00b8d8c874b005c6c743a3802e35921cfc01716e90e6e00b8d8a872f005c6c84395802e35b21c9c0171bc10e4600b8e04871f005c6cf4381802e37fa1bec017195d0dde00b8e0286e7005c5e54365802e2f3a1b0c017199d0d6e00b8b1c86a7005c6a1434f802e341a1a6c0171a290d2e00b8d3e868f005c5a64341802e320219ec0171a810cee00b8d44866f005c690433390b21c9c797821b096e450a195c34109c90ca61da850a84170c941238d7283bb0dd410581dc862b10ac264812709f90c462158ece861f04ac7f7430d80da445a10bc217026a26920e7c765039d0c2e99784f684a7094c84d4309885a10120fcc1f914b103a6074850e860b42d414b808c85ab08fc854414f85aa0cf47d080130a52054c40281230986053c85a825922c20bf41eb92b680a306c4209841908b2) (ReplayFast.packedGroup 6 0x3be021852b08de032c56d805481970404040807302560f540d181a7027a030c1dc40bd808602a42958017082a01cc200809104960e92048c07302a6047c5538091075e2972054c043002e05b40548c37091a10ec20085c30f661ef47478e8d0e2e3a7c0bf8f8d048e41a49378376815321643938f2f08f9004602a80110d6a046416085cd10421cd43b18d2c813b01141be804f0522093c10789df03d227ea043c3490729010e054804506c214ac209841703263e5c00b80870a1a1444021811f075e2a9a021c47b055201141b0842d07d2168421e8033009e0ec425e83071c76072c20887270f8220743a1809d07f64894039856107fa02f404090690e0206a405980cb05e20f3c01181a300860062065c0bd085a0fa41eb8e7705fa032c24b85990a7a4ccc1f240cb864a01cc0cf8043040102ce0688f86810f02a40228361085a0fa409e8153076212f415481cb0e86021a054c017008a0d84054828d013a1c9c7a0873d019646041d88081016641a2065c2a9008a0d841f482490bee0154187819081670c9401985b122b608b2054c04506c201cc048822f008a0d84039809107620fa425e82a9008a0d840398ecf032200cc71d881d21ea04ac02a823f10060f92051c03f1d1246e204dc475167d01d6333866907f5011603a8017008a026c38c8e8f0146032422d8859078d028e04d871d1e8601d438c8e8f244e027615488590519026e03a804500763d7426f407581de0aa404e8191008a0f74064843d006e013c03a809b07d21844051906109424dbc1f340a38e321c747478f431d3e4544013409b81de0aa404e8191008a0f7421e910d076204241208f29109e04f4123835500aa026c1f2409d81de01141ee82a9087a44341d880c9021200dc0278075168a087c1f48f5d0e323a3c74f8247229e090c1508fe9013a0dc44d9409d934e3c7c150409584b64ba2022c095014601140278623016610f41328401049e304a022c04f0c4602cc51380450802101420381b90eea0272051c095016610f401b8033098a0f3414683e901460f9c29683e50136015408e812f07aa17041d880391e52020438c871d027a4adc747873501863a7c05282470e0211940d48ddd0451028e059809507d210f483087191d1e3a7c12383e520c21c64746809b1ed201540c892091fd2440c1d84095816610f404a811720c23ca43908719027a1e947478e8d10b23a7c12380a3051a40fc30890b51ae606440d4832520d20ec40128055047a0b04996814c8147305404ac0950e3a02768fa81c8812b16f405980331e861cd476580a30152489c2008ea107d6032c04a809d028e1c02054c01707ae0f341f383b1085214b45f9816f02a645bc02a83e50946119408a814901520b040c840a38e6a02cc00b803301021c040d480fd07fa10041eb83cd07ce10a4296933902de0f9402a814903220b0405191f30316030c38c8465095a12d474784830d022164253828c829340fc837827f051903f601980810e020acc0d480fd01aa1f0c7a185bd016610f400b8179005600a40658147079a0f9c214933900aa09cc1eb816f029109ce4ec828d03e318440f141498eea06447da906f0519051e13987031086191c5ab40b3802e00cc61b848d0166122415387190e3a3a3c7468e951e860ad42e083a501024aa40a38149079610ec815922708023a841c181f1019642ac38142b5802e0f2c00b80b309120a9c38e8ecb056a11f41e442b5885214b48b7840b079502ce154801709ae02cc20a42a9802e0f2a153c02120c20f2499c91f500a9022630f8629067e0222152c117153d0a1e03f8488850701fc234421780fe116a076c191046a083c51f921514ad01c603d8216803b015400e811307d20f2c11c8070803b01541f4801d03220f2c10780ec84cf04dc4f1817484c70644107802684930fa49ab83ca83af01bc8d94071a6ae1ad41df80ed104608247ec80711fb903b69ab83bf2235011e02390fe81d300841f4409f8ffa108a022c4010f6a0e4a008c055002208e41c940178042005c1f4809f008a005c074828d20661c8438c871d0a263a3c146823b006e00cc81590ff048e04f41f280ed02b30f9c2178fc90586103427283b081db16dc25191e90e0103a61eb83cd0a5600dc21f860f03ae1c6474780ed21fe10bc09e85b725960b240ac86b30ad615a4370850707fa458407441d785de072616d805481db130c7478fc306b1027e00b804507ba03240848f5d0e421c6438e87a51d1e3a347a18f35004e0ec404f828d0476083c0c8902b048e16dc9278fd100aa0c941b483e4813f0f740648f5d0e3a3d0c01382090e323a3c027803700ea183c04f83e507ce40ac076824722763ef204fc3d70569026635683e4808b027c04c801703920a341eb83cd05c60f9c295843f087616dc02282c9058612dc1d8808102023ebc0c8820f051a3ebc0c8823503ad01161f3828d0b6e10ec02283b1010212f40808faf032208d410781d7a0e2091c6974045882e011414683e702a6047c90483e51512015436886ad03ad072600b83d7079a0b8c1f382a70762040425e808107c5027e04f8017039202620f6cda91f5107261ee828d01920f741c283e7021a10ec57683b107ca0f9c1ee80ed02fa1d447f08fcf1e8241cc02a409f8132005c1ee80c908760e141f38aed076241046f883e50322)))) (q (q (ReplayFast.packedGroup 6 0x22485a80c900aa06a4001808326620f9c29e8f1d0052100459f8f2f07dd006600c808d80f2005c00883c9081e276420083e680f310b400b804f011a033c2d88f5f00963d84004807904524a1413c82f91f4203be29685b11ebe0024586842d083a05149c39016819f04c40678055024e023400b80ef074a0e5411883bf029103be0988055058206e407280cf024e04b4046814101de0f7c0208aae81df005c02781c7216a06a413040e5a17a4a0c25940cf82620154096808d002e116c1e3823100820522046d163019e03bc09381310866005c13d81af085a18440b785d90bb61544072808c81df033c8b1827b035e10cc077852705e903be216804b1ebe002456f40e580260392067c04f01de18449b780ce81df06e40988127085a497c1828013036e039425982b703ce270a072c27b035e458c36186bd09e213cc0ec863505f60ba406991da819f015408582c122c610b40dc8f5f00960024072849d216a0a5c53e40bd80220ffc00b8489087a02f41d3812722663f8400383e90da604f402987291e86033c864841a819f005c244801107fe02e47b9825704c902f600883ff002e122405c83e9017a106c76f82650802276205ec401225902e60088045017a005c05c83ff08c6122400d80cf083644cc1d38219017a02e400883ff008a118c00d9133074e02042158fef01e606c4067841b0e4e1ca43998f430085033e05e80450172118c008938107fd02e600b8011008a013c08e840308f20d6c21485b101de02e4067814d0ab21772067c52d1db24bd41d581b10c5e033c2aa81451ff607ec1018123052e0a5463940b98022011408e8403002e3b640278121019e02e40fd4121823a0114008840301de0d6c23c814d0a4e04820a6c5b10d861af439d863517ee2cfa090d2f50852405c0a6833f026503be0d8842906b611e436481f501de07ca049c52d0125047600b804f023a048402a411d9da2006c00b804f068604740398252823b3b4402785b1085a04720a6cbf704e22fdc933830a828b18a42dc8c6681df18bc310855523c502f60088045002e0df41b9842106ca0e042158527017a0e3c077861102de06442ec8401217244b409383a281df02f41c7804506fa013c00883810a4e0d5c02a839301de049c3a783a281df149c1ab8055071e0e4c1df810b07be01e44dd40bd86e60d9400b804506fa00441c0852703ce10ac1bb9163025a38547a684a908ea064435e8729080218d43e190652172468a052c0c901490276200932a8023004405e40238582027200cc073055500460088145004603bc00c85a10fa2020425e843d00660c1c0e584110e021c9c3a181a91d3e0af4834414581de05140a68018828b0514011c179004603ba0bcc3dd08fa1ecc3de8e8f0e2e1004224844701aa05fa0bac78f01f9054e1d7850a829b168421e84d082274a0c85e85dc808f08c412f40238032011c02a8299017a013c0114097a01e0abc31a40238b42025c0a6821f267e14f402a81130d6a087c2ad8fdd057e0b3c17382e500460b5c2e3807d053e20820a6c0550d6a16f426a914103220324160823f0da229341658ace812f450414640479fc202f2021c0c9224e4bda00cc0190086106c8a083e8803302f402180ef0032011c21e804f00f2065c85a82471d3e1ca47a180972282051e14680c904c5025e1c783c71d460f72023c0bd029a03540218611067214f40238449088e0f740a98401012d011e05e842d028e05342d88611056e0ce429e84cf00aa10f426a8f09067e08b41158013048e03c474f813d0e4e011c797907707c905767978028829b010c05e814709aa013c0a641538f6e0f720a6c13701cb10b47af804b001203920a4c24f2381051e21e8147008602f47f087d10102040425e842d006605241238e9f0e4e08141ee41498b6234ba0a3c0bd1fc210f45768145a2820ec200cc0bd002e013c00c81219da243ec00d85b11dae4bd40ee8375051e3f72072c30500f1006605e8043002e135402790fb026e3b4400d85b11dae4bd40d881dd04b20a3c072909b00320b9c011411da0de01e2077c0170086037622d80cda2820f2a05ec04506c201140219141088902a600b804508d221641484029880210f438787270f8200a450a902b028a216c06682511a55010e00b80450066010c0088469087a02a423185a1017a12f43c687f3097a11bc08084e70d5a10da059c1b10a5602cc077817501ba1444287841f09063b5c25c883681df06c41ea92ef034a2eec8b040dd836214ac740817508b23fa420f825b04b2064c17e40bd808a00442398467017a010a054c011008a010c054847308ce02f60b684010b86025e3d980970f7902a625e8017008a0044234843d008610042d880810202170c69782d90f65021e69780dd048e3fc2008c0a9017a10f407780112302021a008c0a901de010c2958265002204741ca811f035a104c7f7411d817a02a407782650b4210f4021840103ed004605e80a901de0994021839303d600441ca84bd08de12aa008c3930b4211bc7f0801081df03bc00b852b012201cc02180a905760474090925f074d04862958073002e0244077804301520aec05e811d00aa06241d18ecf0826105c0c9841900361ad42d084870242087208ec0170a560244243811780e604ac1ea804b0346069c20c815d0972458207ec23f1f81) (ReplayFast.packedGroup 6 0x16841278e3f10b2086c032868b0e4e1ca47978f430f861004913885b0ac60fac1f680af08a2150c3f4404f806601141b0403380a200cc0278015003201548ae85f70321014600a8019009e093c42c872d1ece0e6401983dd002a013c00c80330bee10ac09683288067013c293842b002a0064019812d08020cca019c015009e093c00c852708562164200872d06663d9c0988055006607f41de404f8552006400b842b002a45640a1837726f2116a019c01506a2006200ac033051a0064019804f0726151400a80510a4e10ac044805300aa04c48e28a5f08ca1a940464053802a01440198019009e0e4c2a280890b4201e41e3844d0381013e00a8051006610ac027924d0729013e028801522ba01542158089009e4de41e34033802a0144029915d00ae006400a80510112014c00d9047010e087c2618527077a10040198300810f014400a80530036411c8ae805707b9014e00c80870122005402885450126149c26183e500660224029881d26a9014e00a8089087a01447478edf07ba014c895813d0762049c61a40938032151400a8051047e070c76f805507ba3f8413083b08123014429380150322100476f838f213a44b423280e70745021e02884c30a4e00540448019010e0e440c880330802474a043c0510a4e005421580890032021c02a8131238a117c52f84650d4a02440469197098d023600c85a1011902462d083dd011b49248a340878032022411f8087013a023203cc42b025a385403c8f4c811b00540288edf07b9021e00c8087089a0f92043c40102e1015e00a8051003644cc02a84c30a4e10ac044804f0762100484e81ed08ca107c39d9124809f03fc04080c90432013c39387330e7a4bdc1a284f6809f05043958218806710ac35286af09fa04c402a4015808a0a440228361002a1114019870d219100ce0448033008a0d8400a844500a2130c293843d1d1e10040f68e9f083e3b1a019c04506c2006400a844501121684028803306fa1514027846507e21eec3d987b90f7a144c3b38e8f0daa028402a849b088603d4040907d0b91013e00c804506c20df42a28015088a01442de8057009e015408582c1011a021c27a9283205e29ea046c045011200641b08057009e015400a844500a2149c239846709f602343578436809f006402283610a8a005422280510a4e013c27d81290886050489a404f80a2106420980150986149c00b804f09ea0a4c241809523423b6c0b58a5c80af006402283610a8a005422280510986149c2398467011210f401984f9224a1a94046805502520de422191090282020440e86fd1d1e06a45b38056811b006407985450b4210f40198343047e0b040ea817501fa04cc23884531042208c06a87631fb23dfc1b5836d03561a3c1dd8330810f006402283610a8a005422280510d8201542268436802b01141b0808900a20114293835b035e00642d0808d048e096c12c9161002a04bc1ea8f91086e068414b81571c7e0bf436b8681031d0056046824726a6022402280190b421004046824700aa00541be821f086e406c2b285630ac21abc0d8825904b60d6c23381af087a01440198513105644242f5853d0a861b640ef831903c214e4875859501823e840ec829705fa110c05982c7010203fc09e900f010e015c25f90d90e4d005600a8018811b0114044840106b606bc00c85a100a202341be85451d6e1eec3d985131d2a489423d809105aa0152048c089003201442618527002e04bc1ea91090d4a3d341c4841302a502362938fe91dae1a7c20f84190b722fdc049916f1d020caa044c017008a11a400b841500a20aa400c801702863b7c22d4051802e00441e4805101070044022840280a301440418011035e103c0088019011a0e040448054811b004423f845d08c210f400d83e7043e10047bd808d0a7a156c80783ed089e0572046cf7b1dae14f41238aa080a3020c00b8011081e0ed42958073012202341c08ecf07ce1004028408d8022020c02a8019011308fc1f3809d0031020e0418a870022103c23f83b50a56045a041cfe100220e6c0418089003600cc10c87270e523d0c399808101ea456c021408980220e02041c2190e4e1ca47a180330192009c399808101ea1bfc0de92f680f3119435281d4805300441f3402382262aca00cc0b90022011400c840308c610a401480a90e4e3cbc01186c92616449429e846507e20d82011c045002e11a40148291004602a43968f67088a093c943805480470114008840303ce013c0148077002e11a40dc933900aa0b4c0114029802201142018029088a11e40a7804500f204f400884030052111499c80550582079c214835b08f200cc22180810106004c0d481b70dfa076431a87310d7a09f40c540838b6212e4296842903c608a4182825b249501e60228011080600a42228479267201540a7844300f206a40f84079802e0114234843d0066020407f87010e521cfc02b820b01b500a602284370052110c0a0816d0022100c261807900aa0f0c24880550022011420181b9009e04cc0b082c114f22a5c5294079802201149b8840280530044022840306b611e404d84290c22085200cc0b9017a00a43948f43002201e400c83b521920f9a014c01100f200641da808d002e0f2421e847f08ba11841fa80332256014c74f839b027a091c26780bb1fc2)) (q (ReplayFast.packedGroup 6 0x1541f492690ab24c2c00c8c2101a601c201fc3dd021200dc0058465013a00fc38e8735014a4b4403e83b101160f9c02184cf2561022e1ee8109007e1c747a180c90016119439a80a5004e082405582bf25a20ec403e871f0eaa013c1e5802503220f341eb84c91cea0154045833f17ee154c0ef405780ae0272045c09d01e204f471a8177077e0a3202bce350519013e01281911f660272012c09d004a013c7ba836100ae3b4c6f88afd016600ec19283b1027a1c647468e4480af027404c804f804a06e4005846507ba013c1b08fe10762032488986d50e26051a027c28d07ba08cc084803f0e3a3d0c0dc814707b9009602a800b08ca0f740128361047a076a012c09d015201541ee800b08ca0092021c09d09aa04ec1b340258582042c10780c901561b543898026803f0d847ba809c8017002c1b08043003e009404e8441099e134c146823901760fa2012c043051a013c012805707d20274220800b06c210b40a583cd07ae02ec2d884cb0536022c25981d30d8a3ac2045c3cd07ae3c72021c09d00163dd41b0401f87ba03240058361008602d405c89a7003e03041e5404387ba010c02a80c9051a022c1df83df1491010e1ee80c9013a002c1b080cb076203d404091c507ce00d47ba80430519007e1e683d7013a03a402b828d016a007a065c3dd0192002c1b0809d02ca133c88e812500de03ac1468007011644cc51f810d07cd030604e808b00fe0a3205cc09d02ca417c04cc07f0795022e061827b07ba002c1b0809d01720594267809901d6001c7b0808b22660fa4069923f07ce0b9418b8181021a03b204cc0b904f60f7400583610132049c09285bd090102e60128057013102d604e806f015f002c1b040a99eea0a3204cc09d07d2002c1b08099055a013a04cc0f307ba002c1b080c3024a04c41d883e7010200d4021c04300cf05f41f2404380160d843a887530e661bfc7a181a904c6006c021405787ba02a42de83dd00160d84012804f019209ec04e8057046a064400d8fb300ce184c527837106f63fa44d58fda80cf06c405a923b01a60c847ed405787ba002c1b08025009e03241d8813107ce12f401a805700ce026404e8ad706f240741e5843922f9019e13d831d05e6034a02bca4906fe0264526404f804a0f741d8800b06c2027402a8067009e0fa400e823907ce015c8c4819080af0efc1078056809f027416f8136804b0ec40058361004a013c033c05501d208e401083dd077e09ec1c284e8809f0f7402a83bf00160d840278191041e08c402bc28b06c61de2027c01b21f600745af83e6804b0f741d883e501ea00941f3800b06c20f1402783e921f63d7c0c88009041e42d4064824702fa115c144404f81ea00941f3881f0ff21d5c90d4025801647141b0400b813a00dc033828d00160f7403d80af01e603dc3d883b08017019c146809d00161c84819825507d201549a282df076246641f3400b80ce0a341f28025013a3d9c047805524120ec4005823b07d20b7c02b400b80ce0a3401283e5009e0f2c7b3808f00aa48241d88513050a170400583e90c2643f4537812f07cd002e033828d041e064404e8441079a002c02bc057097a0f9a027c067051a03a481987211ece08ec012809d050a083c7d98190804b019c146804f20661c747a187211ece027412380b907960f9406080251f620644131928f01860edc1e2852707ba03160978a38804b0a3481987210f4a01547e88325030a009427040c1848e019c1468037009e02e41e583e520661c842898719047616f401881588173019c146804f20661c842898037047616842f085bd048e0f943098f891f9201541f380b903223b5c20c89f505fe01ea05cc067051a013c11d90330e42144c2d08fc907ce3e2402a91b90d4a3d9c94783c525ca0f72027c09d048e0fa405c83dd0f8a16c48a54025804a04241ee4025806e02740a8811500aa3a940128191048e083c027405780ce015c01b80390e323a3414680e1017b4bd405e820f032102f697a8d730322091c0274057879a0f5c079810502060f9c02b80548173019c14680af01ee02e41d84067813a019c03f9119013902e6088810f07ce031402a40678796019c059c0e90482136a033c3cb013a019c0648ded07b9019e1e583d7013a02cc03383dc81670f2c01d871d1e86009c39a87190e421e9408480e9006241040c8904d01020ec46f8805505824b641f240af806e05b404e827b00f602bc119823b046e06441f480550b620a6c2ac80a900324ddc0ca83e1137502be01f871d1e8605b401b827b00f60324057802701720a0405940b9813a1c7c3aa8177027a4022057c03f0e423d9c12380ae816700fc3908f67015f4c441f240a9878a0f92008c011091d028e008844a81430044213409d80220f6204dc011075102560088352812700441a7409180220d32046c011068d02260088340810f004419e408380220cea032c011066d015e21486c926160c9c0bd82dc80a708dc1be4051804205b403f80cc809f3b041b040458a2e032a006c4cf02ca11040108515075e26a4078807b001a10b47c9814b0dc500ce008846f07b100a611d80a2803308845bd4017801e038a00ac34b002300cc0088019002e0f2400a85f70702011442c80290e4e3cbc200833513ed011604180338032013c0198015002e0114234846708e6) (q (ReplayFast.packedGroup 6 0xbc0c8400582b614ac52e8029000a0c32014c03d136a4464014852b1b6e056c52e8027084a201401fc19b0bb100a601783e706c20f941f486ad005100f64da852b02b6297453980f3004a01b44e34035827e056c295850f090600fc079803d006a0bc40208495092e029a020c0f3136a056c295850f090629cc4028027033e28e403682770f0d00d601f804102b614ac2878483100a009c01a404181e626d42958a7302b603440cf8a3900da0f4c3c3403d82b614ac4029119004e1104602803d01a20c6c51c403f936a056c295850f090636dc26688052232009c220816d007e301401e83231d860c6c036818f086e0e4411986dd07c900fe5568abd14c22b0c01f8ac1137e2adc0208423013e1ffc55c884106f23db4367867d157d010637586ef157e2aec3258630807f1b9c0e891d10845009e09f815b02da0ae417082eb05da18b41978a8717fe1b8c13d839f08aa14ac6db8425004e08941b9820f155a2af455c8ac301b21bbc3738a6115762b041bf83da807b07e417e401f803e014a01ac4411ded00ae200922507f200ac1f583ed03de11b2013c2b908b100160028048804b1704249402380761c8438e8f671e86083c9478027076e0f0406180c500a900763718169003900062e187bb0f721d9c36a8000803730540c8400d8802025400c90b10111001e0068a0b003605b42d8800706860114216844105a2099c14e401b808a09ac7ba85b1161a00340038343085a006c036907b007a012c0cb80d7061212ec079822d04de14f42c186250c56458419285bf0afe160425a8517006a008c146802508de103a01ac19107460b141c04023841e08c44ee401b800e0d0c07280451eea16c421683c7071e015c16082310046283c0208ac6801b013c0108035008a016c005842d08820034267847b053a011c2cf801b076a032401f405789320f1a027cf75008900d60228f75008a016c02f4007800e10b402284410295001e022800700aa47b4245800905a2107c0308228803b0ecc03440078b62001a00dc00b003a11bc21c8401211e07dc23d800d0fa1001e02a8045139e10b4003804f006a155c2a88441053a006c26586a50b7e176c197857f0c6a19c417d82e901a612c201ac5dd0d8a17641978021008e002c220829d096e132c02c801d00ae1f442b08035020210e420083f7040a1f0202cc00b076a11fc1cd80c90c6a00d404084390802489c387870d0dfe3a540d490be809f013c2ec85dd065e15dc3628441053a132c02b847f26b5015e005801d0fa210cc01a80810c6a11bc29d81a92141013e2c085db0d4a0d7400dc53d096e132c00d83f508fe3c7200dc00b003a006a003c045060604940038366808f03741e44045803200b60108094803700b43e840198006011400c80870bc2011c048801b03ba43ea023c04500ca083c0dc8043009e026c08f8fe100aa0464023404f8032021c0228065041e010c2f0804f00aa0eb40958009013a00cc08080810b6209d41168a57064a0b1483481cd0109013e00c8087008a019410781b9008610b42f0834304620b042d88023006602c40c581a9039d011600c8087085a000c039818321e9010e00c8087002a010c8b180028087005400c8087085a023405085e100ca3924048820f000614b40218bf301ce0c542d8805508ea11dc35e82310582025c0f48022808700640438043000602840774043825a000a00cc04500ca0274027805700aa3f8404d8043025600640494043809e010c048804500ca027402b80551fc2026c00d85e11fde10640d880b108b20784192853d0589015e2008f26809f010c048801508564de40014045808a00540218091009e041c04991410139013e02280150086024400d804f2636024c04d80190139013e02280150136040425e80810086024402a86b5013a00cc016839d044d011602183a10121010e0218065009e026c02280151dbe000a022c09d0a8a00cc0c484bd0b4e040402a8093008a0632027c09d0086019402780150312134a027cf730007000c0494043809e010c04e404f809e024c00a842b00ae015404e825d08ca0bfa02bc04f012600542d080790139013e0b68002808700cc12e403f880209b4913403788de423a016c101030d00961ca840113a6103a00fc34302aa08c414840038016007c001810b01ea01547f0809a8007002c00e8015004a06e40648003024e3f8402a8245093a0b0405b80d3063a29e41e180828007002c00e8015013600940018055005a471423289ed25a100b629e8545010e4a541084003810200d406480f90daa1ee420083ed000606fc01640258122032400f915d00364a7c02a809b017e00d40408401244e1c3c3998f2f0dfe4bdc0d482bf21c6079200fd0cb011100768a0800a80331004392400b87ba002c2328025032200641b0803707ce007400f828d007e43941d889bd0192444c39a875300cd00fe00c836107ba007c146803707ce002c232842d07d20324086821307c9007e00c801e803b00641b0809d015200940c8804f00320d8401b83dd07ce0f3404e8059003900de1ee801906c200940c8915d00aa02742158857051a0efc00d800b08ca0f5c5af913301e613bc27583b101924b44220835f0e6a40442dd81b10ea60bdc0bb80c7027a17ca00cc03f07ba032401b804f079600940c8809d00ae09ec11b823b00f6) (ReplayFast.packedGroup 6 0x102da0014006800300020fcc00a8007086e459c38e873502da00241cb84310015000600080030779001600d80070039000e000801d0002000c003801a800700040028015000e004c00f8019078a04340068011001204d400789bb0686000c00b8313063e26c44db8eff1395007e00a8007001a00240128eaa800b003400a801300020ed41e280c9000a00340038403076a04240108013046e08cc02a83811db249a409a81c51376007c0cc86b6800b27ac00289a6802b000400e400d8002003400e40038006005200bc003002d0016002831d01a5007600e800a801f05b400740198046004a00bc31b0029004e00b8019003a001c8658012802f000400b402382c61112002c00505e5000e5388002803f00143d4401d80060014017401b800a01ea00cc0050519005e00283c6802b00141f04013800a0a42008c4410005003e00283df065a04e2002c0010006003c00580052196085a002c60f0006005413d81af04d200142db81bb209615ac0ff40058006088c13482a300060f44220800502cd003e0018f750006003c0008282801f183c0088003002e118c1ad827b035e0004220801304d200642939041163e1df41be86df0dc2003c0db81b506c201ac5fb81ff08023adc28486810f7a12bc38b8fd4803310dc2018001088a005c23180050886207c3f98e8d002612f407d8003000a110c769832501be2bf200bc00300c6008400380138506000a002c0010006005c10b800504f606bc00c80130036002c00182cd08020a0c037831103ae0ddc0b88054803701fc00140198716000a00bc19d000500160018165099e005c010905f0009005e00180171eea000c14180190015005e00b800280330b340094017842e014400183b51c6a0f2200ac00300fe05cc21a4013850e000a008cf750005003616f80028013000c00089a925ba1ec2002c42f0719000e0018001800200240448005001a0154904809b020a00e438e8ecb013a00cc76a400d800202740008011010e008400680048023000400480890022007c03240118002002404480050236127c39085130d6a16f426a9357012a10fc2db842f00660a7425b82a48013000404e8001003202540228087000a002402a84010d6a10fc295803302322734414809b015a423a004c0011fc2026c00281010066027425e8045010e020c35691a91da900160008005002a005c0448009005a0254043809d09ae01dc126809b0002027426b806520661c747658f430e3208ec01880a3080242dc36e8ed509ca3ff475e820d0c8e11ac260853110bd002600080890106178400480870b42027426b80650c2601dc11d824d1ef2004435789c9025e0152004c5e100024ce476c81e700aa024411e82d3058242d46b98013001206dc02e8ac5009a2b442f28aca800b00141238001002a005c044801d0035007e26b809c803b000404e80010c45006e00080890106019403b801b049a015404d8fb50e423d9c047401b800214a4261812f267213f404386a504763de42cf85a10562025200bc01500860e1404a4005848e0004209801501060b44215809d010e022426b806500ee40cc11d824d0e423d9c0478055025e00444d94001827e110400283af000201b4186801d001e1a641164001803604fc88c8005075e008c00b836108d20a4420092f50b620df4000801f00aa0a6c37184cd03663a8c23d826c8003006c09f9119002e0a440118005075e056c1b0846908024bd41be820f0b6210e42958441000211bc02a908f053611ec4004017827e006c88c8023000a0ebc00b8415079642dc97a8376802f006c88c8017182a0a3200bc13f003644640118005075e005c119823700aa2aa405e815f25ea0e8c21c9199004e45ea00bc01b00761c84415813f2232008c00283af017a00a409f8005075e1b5c0158247002e1f12015c4390bd500a60af802788121c7476587191d2a1edc85b8ed500ea4032011c02f07d20f941e5828d06c208ec81e401b8036008c1f384032232001c017402382b611047df83612232008a00dc01b004e44642074027827e130c2948f6508f6446420a80290519008e16f802e8037006c01190b707cd008e119827b0a520b7c017802307c9006e13d813f000a0ebc00d84c30a523d9423d802703220ddc014c02f080210a42529224804f14a4261827b000a1b5c09f82df005e0f941e583e90872168411d90331ef21c8435286af105601548a49044803709ec1f386bb0701001609f89b5223200143098007006a006c20183c907ce009c85b8039007a0e0200dc03502b604fc2959119000a184c00385bd0a1e11ec5398029074a11a41e5801b23321c6438e8e951e863b2c015402982b604fc2959119000a184c003850f08f600dc1b08439005100de01a852b14e600dc1d890b7004e0e8c01e8038806f4664013c7191d2a056c09f852b2232001430980071b6e13340138805040e3c74287847b087248941fd84010ac202bc87586350caa4cba01ac13f136a14ac0ad91190a1e11ec207841508720a34014c401006d00160ad852b1b6e13342128a5d100a44641038027000a0a340178f1d0bb1001609f815b0a5636dc2128a5d100a4464013800500520f2c01f802e805304fc002911906ee006c2348007005e0f2a00dd0b7079500164da8005006a083c1c0802900360df2014d119000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37889 : (runProg 6 (evenMask 217) (s37889,get4 s37889 0) p37889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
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
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s37889 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),(R Z4831 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u35 (R u4 Z1822 4) 35),(R Z6489 u128 128),(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨Z2854,(R Z7543 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4040 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1206,Z5131,Z1206,Z1206⟩,⟨(R u111 (R u108 Z2197 108) 111),(R Z6893 u104 104),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u10 Z678 10),(R Z4364 u86 86),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1395 27),Z6042,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,Z7070,Z2381,Z2381⟩,Z3321⟩,⟨⟨Z806,Z4664,Z806,Z806⟩,⟨Z1545,Z6294,Z1545,Z1545⟩,⟨(R u116 Z2685 116),(R (R Z7354 u98 98) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1030 116),(R Z4870 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1898 101),Z6525,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),(R (R Z7651 u98 98) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4124,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1248 u86 86),Z5181,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2264 108),Z6940,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z700,(R Z4456 u56 56),Z700,Z700⟩,⟨(R u91 Z1428 91),Z6078,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2458 u44 44) u47 47),(R Z7110 u104 104),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,Z3378⟩,⟨⟨Z826,Z4728,Z826,Z826⟩,⟨(R u27 Z1572 27),Z6325,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2703 37),Z7405,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3599⟩⟩,⟨⟨⟨Z284,Z3860,Z284,Z284⟩,⟨Z1114,Z4908,Z1114,Z1114⟩,⟨(R u111 (R u101 Z1999 101) 111),(R Z6605 u104 104),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u57 Z2951 57),(R (R Z7711 u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨(R u10 Z1324 10),(R Z5413 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2296 37),Z6980,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3194⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨Z1496,Z6125,Z1496,Z1496⟩,⟨Z2548,(R Z7149 u104 104),Z2548,Z2548⟩,Z3446⟩,⟨⟨Z888,(R Z4760 u8 8),Z888,Z888⟩,⟨Z1621,(R Z6361 u98 98),Z1621,Z1621⟩,⟨Z2760,(R (R Z7445 u98 98) u104 104),Z2760,Z2760⟩,Z3644⟩⟩,⟨⟨⟨Z336,Z3934,Z336,Z336⟩,⟨Z1180,(R Z5084 u56 56),Z1180,Z1180⟩,⟨(R u121 Z2109 121),Z6662,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2999,(R (R Z7768 u98 98) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨(R u91 Z1378 91),Z5598,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z7024,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u111 Z763 111),Z4596,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1520,Z6235,Z1520,Z1520⟩,⟨Z2594,Z7309,Z2594,Z2594⟩,Z3489⟩,⟨⟨(R Z932 u86 86),(R Z4791 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1657 u128 128),(R Z6400 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2806,(R Z7504 u104 104),Z2806,Z2806⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z4842 u8 8),Z989,Z989⟩,⟨(R u37 Z1880 37),(R Z6494 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2858,Z7555,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5146,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),(R Z6900 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z682 10),Z4388,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1400 27),Z6047,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u111 Z2427 111),Z7076,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3339⟩,⟨⟨Z813,(R Z4680 u56 56),Z813,Z813⟩,⟨(R Z1550 u86 86),Z6302,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u116 Z2689 116),(R (R Z7361 u98 98) u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3572⟩⟩,⟨⟨⟨(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8),Z3823,(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4880 u8 8),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1939 101),(R (R Z6540 u98 98) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2939 121),(R (R Z7666 u104 104) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4140,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1252,Z5192,Z1252,Z1252⟩,⟨(R u108 Z2268 108),Z6947,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3166⟩,⟨⟨Z707,Z4472,Z707,Z707⟩,⟨(R Z1468 u21 21),(R Z6097 u128 128),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u111 Z2465 111),(R Z7118 u98 98),(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3385⟩,⟨⟨Z830,(R Z4738 u8 8),Z830,Z830⟩,⟨(R u91 Z1586 91),Z6339,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2714 37),Z7423,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3866,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1154,(R Z4955 u86 86),Z1154,Z1154⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6617 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2955 57),Z7730,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 (R u4 Z576 4) 10),Z4244,(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,⟨Z1351,(R Z5437 u86 86),Z1351,Z1351⟩,⟨(R u101 Z2311 101),Z6986,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨Z738,Z4548,Z738,Z738⟩,⟨Z1503,(R Z6132 u98 98),Z1503,Z1503⟩,⟨(R Z2563 u52 52),Z7161,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3463⟩,⟨⟨Z896,(R (R Z4764 u8 8) u56 56),Z896,Z896⟩,⟨Z1629,(R Z6369 u104 104),Z1629,Z1629⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7452 u98 98) u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z3988 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1184,(R Z5093 u86 86),Z1184,Z1184⟩,⟨(R u10 Z2124 10),(R Z6670 u128 128),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7815 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5734 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R Z7035 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3268⟩,⟨⟨(R u111 Z770 111),Z4612,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1524,Z6247,Z1524,Z1524⟩,⟨(R u116 Z2621 116),Z7332,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3508⟩,⟨⟨Z936,(R (R Z4801 u8 8) u86 86),Z936,Z936⟩,⟨Z1726,(R Z6453 u98 98),Z1726,Z1726⟩,⟨(R Z2829 u56 56),(R Z7511 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z1003 4),(R Z4849 u8 8),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6502 u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u116 Z2898 116),(R Z7635 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z455 u74 74),Z4084,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1234,Z5163,Z1234,Z1234⟩,⟨(R u108 Z2256 108),(R Z6922 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z686,Z4416,Z686,Z686⟩,⟨(R u27 Z1404 27),Z6058,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u111 Z2432 111),Z7084,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3353⟩,⟨⟨Z818,(R Z4696 u56 56),Z818,Z818⟩,⟨(R u27 Z1554 27),(R Z6309 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2693 116),(R (R Z7376 u104 104) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3835,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1106,(R Z4886 u8 8),Z1106,Z1106⟩,⟨Z1958,(R Z6558 u98 98),Z1958,Z1958⟩,⟨(R u121 Z2943 121),(R (R Z7689 u98 98) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4160,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5241,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2273 108),Z6953,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3174⟩,⟨⟨Z717,(R Z4500 u56 56),Z717,Z717⟩,⟨(R Z1473 u21 21),Z6105,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2497 57),Z7126,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3412⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1596 91),Z6343,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7431,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u8 8),Z3875,(R (R Z321 u3 3) u8 8),(R (R Z321 u3 3) u8 8)⟩,⟨Z1167,Z5014,Z1167,Z1167⟩,⟨(R u57 Z2067 57),(R Z6621 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),(R (R Z7745 u98 98) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4260,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1357 u74 74),(R Z5442 u86 86),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2320 101),(R Z6995 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3208 u128 128)⟩,⟨⟨Z752,Z4564,Z752,Z752⟩,⟨Z1507,(R Z6140 u104 104),Z1507,Z1507⟩,⟨(R u116 Z2568 116),Z7295,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3470⟩,⟨⟨(R Z907 u2 2),(R Z4768 u8 8),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1643,Z6377,Z1643,Z1643⟩,⟨Z2781,(R (R Z7467 u104 104) u128 128),Z2781,Z2781⟩,Z3670⟩⟩,⟨⟨⟨Z387,(R Z4004 u8 8),Z387,Z387⟩,⟨(R u85 Z1189 85),(R Z5099 u86 86),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u10 Z2137 10),(R Z6710 u128 128),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7841 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4324 u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),(R Z5847 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z7056,Z2371,Z2371⟩,Z3276⟩,⟨⟨Z781,Z4628,Z781,Z781⟩,⟨Z1529,(R Z6256 u98 98),Z1529,Z1529⟩,⟨(R u116 Z2675 116),Z7340,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3515⟩,⟨⟨(R u27 Z947 27),(R (R Z4806 u8 8) u86 86),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),(R Z6461 u104 104),(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,⟨Z2839,Z7519,Z2839,Z2839⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1019 116),(R Z4865 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1892 101),Z6510,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2926 57),(R (R Z7644 u98 98) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z466 10),(R Z4108 u56 56),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1244,Z5176,Z1244,Z1244⟩,⟨(R u108 Z2260 108),Z6934,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 Z690 10),Z4432,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1424 91),(R Z6070 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7092,Z2449,Z2449⟩,Z3372⟩,⟨⟨Z822,(R Z4712 u56 56),Z822,Z822⟩,⟨(R u27 Z1564 27),(R Z6317 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2697 116),Z7399,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3841,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1110,(R Z4891 u8 8),Z1110,Z1110⟩,⟨(R u37 (R u35 Z1970 35) 37),(R (R Z6565 u98 98) u128 128),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2947 57),(R (R Z7696 u98 98) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4184,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5359 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2281 37),(R Z6972 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3181⟩,⟨⟨Z721,Z4516,Z721,Z721⟩,⟨(R u85 Z1482 85),Z6110,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2523 121),(R Z7134 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3420⟩,⟨⟨Z883,(R Z4756 u8 8),Z883,Z883⟩,⟨Z1608,Z6356,Z1608,Z1608⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7438,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3637⟩⟩,⟨⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R u85 Z1175 85),Z5076,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),(R (R Z6625 u104 104) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),(R Z7757 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4276,Z621,Z621⟩,⟨(R u27 Z1366 27),(R Z5463 u86 86),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2341,(R Z7010 u104 104),Z2341,Z2341⟩,Z3213⟩,⟨⟨Z758,Z4580,Z758,Z758⟩,⟨Z1513,Z6161,Z1513,Z1513⟩,⟨(R u116 Z2580 116),Z7301,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3477⟩,⟨⟨Z924,(R Z4781 u8 8),Z924,Z924⟩,⟨Z1653,Z6393,Z1653,Z1653⟩,⟨(R Z2802 u86 86),(R Z7487 u128 128),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),(R Z4024 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1199,Z5116,Z1199,Z1199⟩,⟨(R (R Z2168 u74 74) u98 98),Z6887,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z674,(R Z4344 u86 86),Z674,Z674⟩,⟨(R u91 Z1391 91),Z5910,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z7062,Z2377,Z2377⟩,(R Z3286 u56 56)⟩,⟨⟨(R Z799 u8 8),Z4648,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1536,Z6269,Z1536,Z1536⟩,⟨(R u116 Z2680 116),Z7347,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3546⟩,⟨⟨(R u91 Z967 91),(R (R Z4811 u8 8) u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u35 (R (R Z1789 u3 3) u33 33) 35),Z6469,(R u35 (R (R Z1789 u3 3) u33 33) 35),(R u35 (R (R Z1789 u3 3) u33 33) 35)⟩,⟨Z2843,(R Z7528 u98 98),Z2843,Z2843⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33),Z3763,(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33),(R (R (R (R u1 Z18 1) u2 2) u3 3) u33 33)⟩,⟨(R u91 Z980 91),(R (R Z4834 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u35 (R u4 Z1825 4) 35),(R Z6490 u128 128),(R u35 (R u4 Z1825 4) 35),(R u35 (R u4 Z1825 4) 35)⟩,⟨Z2855,(R Z7544 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4044 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1212,Z5132,Z1212,Z1212⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6895,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3105⟩,⟨⟨Z679,(R Z4368 u86 86),Z679,Z679⟩,⟨(R u27 Z1396 27),Z6044,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 Z2414 111),Z7071,(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3322⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨(R Z1547 u86 86),Z6295,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 Z2686 116),(R Z7356 u98 98),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3814,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u116 Z1033 116),(R Z4873 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1899 101),Z6526,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2934 121),(R Z7661 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4128,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R Z1249 u86 86),Z5182,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2265 108),Z6943,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3155⟩,⟨⟨Z701,Z4460,Z701,Z701⟩,⟨(R u91 Z1429 91),Z6080,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2460 u44 44) u47 47),Z7112,(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3380⟩,⟨⟨Z827,Z4732,Z827,Z827⟩,⟨(R u91 Z1580 91),Z6326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2706 37),Z7408,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3602⟩⟩,⟨⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z1115,Z4911,Z1115,Z1115⟩,⟨(R u101 Z2000 101),(R Z6606 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2952 57),Z7720,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨Z1329,(R Z5414 u56 56),Z1329,Z1329⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6981 u128 128),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3201⟩,⟨⟨Z729,Z4536,Z729,Z729⟩,⟨Z1500,Z6126,Z1500,Z1500⟩,⟨Z2558,(R Z7150 u104 104),Z2558,Z2558⟩,Z3449⟩,⟨⟨Z890,(R Z4761 u8 8),Z890,Z890⟩,⟨Z1622,(R Z6362 u98 98),Z1622,Z1622⟩,⟨Z2762,(R Z7447 u98 98),Z2762,Z2762⟩,Z3645⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z3976 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1181,Z5086,Z1181,Z1181⟩,⟨Z2112,Z6664,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7805 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨(R u91 Z1379 91),Z5601,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨Z764,Z4600,Z764,Z764⟩,⟨Z1521,Z6237,Z1521,Z1521⟩,⟨(R u35 Z2606 35),(R Z7310 u98 98),(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3491⟩,⟨⟨Z933,(R Z4792 u8 8),Z933,Z933⟩,⟨(R Z1658 u128 128),Z6449,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2819,Z7506,Z2819,Z2819⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z992 4),(R Z4843 u8 8),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1881 37),(R Z6495 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 Z2886 116),(R Z7556 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4064 u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5153 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),Z6917,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z683 10),Z4400,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1401 27),Z6053,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u111 Z2429 111),Z7079,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3341⟩,⟨⟨Z814,Z4684,Z814,Z814⟩,⟨(R Z1551 u86 86),Z6305,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u116 Z2690 116),(R Z7371 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8),Z3824,(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4881 u8 8),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1940 101),(R Z6545 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2940 121),Z7675,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4144,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R Z1253 u86 86),Z5202,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2269 108),Z6948,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3169⟩,⟨⟨Z711,Z4476,Z711,Z711⟩,⟨(R Z1469 u21 21),(R Z6098 u128 128),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z7120 u104 104),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,Z3386⟩,⟨⟨(R u1 Z840 1),(R Z4739 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1590 91),Z6340,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2729 101),(R Z7424 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z3868,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1156,(R Z4960 u86 86),Z1156,Z1156⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6618 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),(R Z7731 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 (R u4 Z579 4) 10),Z4248,(R u10 (R u4 Z579 4) 10),(R u10 (R u4 Z579 4) 10)⟩,⟨(R Z1354 u74 74),(R Z5438 u86 86),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6989,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z747 u47 47),Z4552,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1504,(R Z6137 u104 104),Z1504,Z1504⟩,⟨(R Z2564 u52 52),Z7170,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3465⟩,⟨⟨Z898,(R Z4765 u8 8),Z898,Z898⟩,⟨Z1634,(R Z6370 u104 104),Z1634,Z1634⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7462 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z3992 u8 8) u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),(R Z5095 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u10 Z2126 10),(R Z6672 u128 128),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7816 u104 104) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4312,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5747 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,(R Z7036 u128 128),Z2362,Z2362⟩,Z3270⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨Z1525,Z6250,Z1525,Z1525⟩,⟨(R u116 Z2627 116),(R Z7333 u98 98),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3509⟩,⟨⟨(R u27 Z938 27),(R (R Z4802 u8 8) u86 86),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u38 38),(R Z6454 u98 98),(R (R (R Z1734 u2 2) u33 33) u38 38),(R (R (R Z1734 u2 2) u33 33) u38 38)⟩,⟨(R Z2830 u56 56),(R Z7512 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z1006 4),(R (R Z4855 u8 8) u56 56),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u101 Z1889 101),(R Z6503 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7637,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z460 10),Z4088,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1235,Z5169,Z1235,Z1235⟩,⟨(R u108 Z2257 108),(R Z6924 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z687,Z4420,Z687,Z687⟩,⟨(R u91 Z1421 91),(R Z6062 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u111 Z2433 111),(R Z7085 u98 98),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3355⟩,⟨⟨Z819,Z4700,Z819,Z819⟩,⟨(R u27 Z1558 27),(R Z6310 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2694 116),Z7385,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3837,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,(R Z4887 u8 8),Z1107,Z1107⟩,⟨(R u37 (R u35 Z1959 35) 37),(R Z6559 u98 98),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u121 Z2944 121),(R Z7691 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5314 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2274 108),Z6957,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3175⟩,⟨⟨(R Z718 u74 74),Z4504,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1475 85),Z6106,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2499 57),(R Z7127 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3413⟩,⟨⟨(R u65 Z866 65),(R (R Z4753 u8 8) u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z6345 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),(R Z7433 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),Z3876,(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨Z1168,Z5060,Z1168,Z1168⟩,⟨(R u57 Z2070 57),(R Z6622 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2977 121),(R (R Z7746 u98 98) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4264,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1358 u74 74),(R Z5457 u86 86),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2322 101),(R Z6998 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3209⟩,⟨⟨(R u111 Z754 111),Z4568,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1509,Z6145,Z1509,Z1509⟩,⟨(R u116 Z2571 116),Z7296,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3471⟩,⟨⟨(R Z908 u2 2),(R (R Z4769 u8 8) u86 86),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1644,Z6378,Z1644,Z1644⟩,⟨Z2790,Z7476,Z2790,Z2790⟩,Z3689⟩⟩,⟨⟨⟨Z393,(R Z4008 u8 8),Z393,Z393⟩,⟨(R u85 Z1190 85),(R Z5100 u86 86),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2138 u44 44),(R Z6711 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3052,(R Z7842 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z671,(R Z4328 u86 86),Z671,Z671⟩,⟨(R u91 Z1388 91),(R Z5849 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z7057,Z2374,Z2374⟩,Z3277⟩,⟨⟨Z783,(R Z4636 u56 56),Z783,Z783⟩,⟨Z1530,(R Z6261 u104 104),Z1530,Z1530⟩,⟨(R u116 Z2677 116),(R Z7342 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3528⟩,⟨⟨(R u27 Z951 27),(R (R Z4807 u8 8) u86 86),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u35 Z1773 35),(R Z6462 u104 104),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2840,(R Z7521 u128 128),Z2840,Z2840⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1022 116),(R Z4866 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1894 101),Z6512,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2929 57),(R Z7646 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4112,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1245,Z5178,Z1245,Z1245⟩,⟨(R u108 Z2261 108),Z6935,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z691,Z4436,Z691,Z691⟩,⟨(R u91 Z1425 91),(R Z6071 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,(R Z7094 u128 128),Z2450,Z2450⟩,Z3373⟩,⟨⟨Z823,(R Z4716 u56 56),Z823,Z823⟩,⟨(R u27 Z1565 27),(R Z6318 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2698 116),Z7400,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3595⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3854,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1111,(R Z4892 u8 8),Z1111,Z1111⟩,⟨(R u37 (R u35 Z1971 35) 37),(R (R Z6566 u98 98) u128 128),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2948 57),(R Z7706 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4188,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5369 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6974 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3183⟩,⟨⟨(R Z723 u74 74),Z4520,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1483,Z6112,Z1483,Z1483⟩,⟨Z2537,(R Z7135 u98 98),Z2537,Z2537⟩,Z3441⟩,⟨⟨Z884,(R Z4757 u8 8),Z884,Z884⟩,⟨Z1609,Z6357,Z1609,Z1609⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7441,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3639⟩⟩,⟨⟨⟨Z333,Z3886,Z333,Z333⟩,⟨(R u85 Z1176 85),Z5079,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2096 121),(R (R Z6626 u104 104) u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),(R (R Z7758 u98 98) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4280,Z639,Z639⟩,⟨(R u27 Z1368 27),(R Z5474 u86 86),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2342,(R Z7013 u104 104),Z2342,Z2342⟩,Z3233⟩,⟨⟨(R u111 Z759 111),Z4584,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1516,Z6164,Z1516,Z1516⟩,⟨(R u116 Z2582 116),Z7304,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3479⟩,⟨⟨Z929,(R Z4782 u8 8),Z929,Z929⟩,⟨(R Z1654 u128 128),Z6394,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2803 u86 86),(R Z7488 u128 128),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u104 104),(R Z4028 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1201,Z5121,Z1201,Z1201⟩,⟨Z2170,Z6889,Z2170,Z2170⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z675,(R Z4348 u86 86),Z675,Z675⟩,⟨(R u91 Z1392 91),Z5911,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2378,Z7065,Z2378,Z2378⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z801 u8 8),Z4652,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,Z6285,Z1538,Z1538⟩,⟨(R u116 Z2681 116),Z7350,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3548⟩,⟨⟨(R u91 Z971 91),(R Z4813 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u35 (R (R Z1791 u3 3) u33 33) 35),Z6470,(R u35 (R (R Z1791 u3 3) u33 33) 35),(R u35 (R (R Z1791 u3 3) u33 33) 35)⟩,⟨Z2847,(R Z7529 u98 98),Z2847,Z2847⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z4836 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u4 Z1831 4),(R Z6491 u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2856,(R (R Z7545 u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z417 1),(R Z4048 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5135,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),Z6898,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z680,Z4380,Z680,Z680⟩,⟨(R u27 Z1398 27),Z6045,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 Z2418 111),(R Z7072 u98 98),(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3323⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨(R Z1548 u86 86),Z6296,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u116 Z2687 116),(R Z7359 u98 98),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3816,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1036 u68 68),(R Z4874 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1901 101),(R (R Z6538 u98 98) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2935 121),(R Z7664 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4129 u86 86),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R Z1250 u86 86),(R Z5188 u56 56),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2266 108),Z6944,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3158⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨Z1447,Z6090,Z1447,Z1447⟩,⟨(R Z2461 u44 44),Z7115,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3382⟩,⟨⟨Z828,(R Z4733 u8 8),Z828,Z828⟩,⟨(R u91 Z1584 91),Z6337,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2708 37),Z7409,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z3862,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R Z1117 u21 21),Z4927,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6607 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2953 57),Z7721,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 (R u4 Z567 4) 10),Z4228,(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,⟨Z1344,(R Z5418 u86 86),Z1344,Z1344⟩,⟨(R u101 Z2307 101),(R Z6982 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨Z732,(R Z4540 u56 56),Z732,Z732⟩,⟨Z1501,Z6128,Z1501,Z1501⟩,⟨Z2560,(R (R Z7151 u104 104) u128 128),Z2560,Z2560⟩,Z3456⟩,⟨⟨Z892,(R Z4762 u8 8),Z892,Z892⟩,⟨Z1626,(R Z6363 u98 98),Z1626,Z1626⟩,⟨Z2771,(R Z7450 u98 98),Z2771,Z2771⟩,Z3649⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z3980 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1182,(R Z5089 u86 86),Z1182,Z1182⟩,⟨Z2117,Z6665,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7806 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z650,(R Z4300 u56 56),Z650,Z650⟩,⟨(R u91 Z1380 91),Z5656,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R Z7026 u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3265⟩,⟨⟨(R u111 Z765 111),Z4604,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1522,Z6245,Z1522,Z1522⟩,⟨(R u35 Z2613 35),(R Z7312 u104 104),(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3493⟩,⟨⟨(R Z934 u86 86),(R Z4797 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6450,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2824,Z7509,Z2824,Z2824⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z995 4),(R Z4846 u8 8),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u37 Z1885 37),(R Z6496 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2889,Z7564,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1232,Z5158,Z1232,Z1232⟩,⟨(R u108 Z2254 108),Z6918,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z684 10),(R Z4408 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1402 27),Z6054,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u111 Z2430 111),Z7080,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3351⟩,⟨⟨Z815,Z4688,Z815,Z815⟩,⟨(R Z1552 u86 86),Z6306,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u116 Z2691 116),(R Z7374 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3830,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4883 u8 8),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1941 101),(R Z6547 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2941 121),Z7676,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,(R Z5204 u56 56),Z1254,Z1254⟩,⟨(R u108 Z2271 108),(R Z6949 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3172⟩,⟨⟨Z712,Z4480,Z712,Z712⟩,⟨Z1470,(R Z6099 u128 128),Z1470,Z1470⟩,⟨(R u108 Z2474 108),Z7122,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3388⟩,⟨⟨(R Z852 u21 21),(R Z4744 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1591 91),Z6341,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2732 101),(R Z7426 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3873,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1157,(R Z4964 u86 86),Z1157,Z1157⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6619 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2974 121),(R Z7732 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z582 4),Z4252,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1355,(R (R Z5439 u56 56) u86 86),Z1355,Z1355⟩,⟨(R u111 (R u101 Z2316 101) 111),(R Z6991 u128 128),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z749 u47 47),Z4556,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1505,(R Z6138 u104 104),Z1505,Z1505⟩,⟨(R Z2565 u52 52),(R Z7171 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3467⟩,⟨⟨Z901,(R Z4766 u8 8),Z901,Z901⟩,⟨Z1635,(R Z6371 u104 104),Z1635,Z1635⟩,⟨(R Z2778 u38 38),(R Z7465 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨Z381,(R Z3996 u8 8),Z381,Z381⟩,⟨(R u85 Z1187 85),(R Z5096 u86 86),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2134,Z6702,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7817 u104 104) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4316 u86 86),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5748 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z7053,Z2367,Z2367⟩,Z3271⟩,⟨⟨Z777,Z4620,Z777,Z777⟩,⟨Z1526,Z6252,Z1526,Z1526⟩,⟨(R Z2646 u99 99),(R Z7335 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3510⟩,⟨⟨(R u27 Z941 27),(R (R Z4803 u8 8) u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u38 38),(R Z6455 u98 98),(R (R (R Z1735 u2 2) u33 33) u38 38),(R (R (R Z1735 u2 2) u33 33) u38 38)⟩,⟨Z2834,(R Z7514 u104 104),Z2834,Z2834⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u52 52),(R Z4861 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1890 101),(R Z6504 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2916 57),Z7640,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z463 10),Z4096,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1236,Z5172,Z1236,Z1236⟩,⟨(R u108 Z2258 108),Z6926,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z688 10),Z4424,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1422 91),(R Z6064 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2434 111),(R Z7087 u104 104),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3357⟩,⟨⟨Z820,Z4704,Z820,Z820⟩,⟨(R u27 Z1559 27),(R Z6311 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2695 116),Z7386,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3839,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,(R Z4888 u8 8),Z1108,Z1108⟩,⟨(R u37 Z1961 37),(R Z6560 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),(R Z7694 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4176 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5318 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2275 108),(R Z6958 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3178⟩,⟨⟨(R Z719 u74 74),Z4508,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1476,Z6108,Z1476,Z1476⟩,⟨(R u57 Z2503 57),(R (R Z7129 u98 98) u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3415⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4754 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),Z6353,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),(R Z7434 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z3879,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R Z1170 u21 21),Z5070,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2076 57),(R Z6623 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2978 121),(R (R (R Z7747 u98 98) u104 104) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4268,Z618,Z618⟩,⟨(R u27 Z1362 27),(R (R Z5460 u56 56) u86 86),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2329,(R Z6999 u98 98),Z2329,Z2329⟩,(R Z3210 u128 128)⟩,⟨⟨Z755,Z4572,Z755,Z755⟩,⟨Z1510,Z6158,Z1510,Z1510⟩,⟨Z2574,(R Z7297 u98 98),Z2574,Z2574⟩,Z3472⟩,⟨⟨(R Z909 u2 2),(R Z4777 u8 8),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1646,Z6380,Z1646,Z1646⟩,⟨Z2800,Z7477,Z2800,Z2800⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u104 104),(R Z4012 u8 8),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1193,(R Z5101 u86 86),Z1193,Z1193⟩,⟨(R u108 Z2144 108),Z6885,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u10 Z672 10),(R Z4332 u86 86),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1389 91),(R Z5870 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2375,(R Z7058 u98 98),Z2375,Z2375⟩,Z3280⟩,⟨⟨Z796,Z4640,Z796,Z796⟩,⟨Z1532,(R Z6262 u104 104),Z1532,Z1532⟩,⟨(R u116 Z2678 116),(R Z7343 u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3539⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R Z6463 u104 104),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨Z2841,(R (R Z7523 u98 98) u104 104),Z2841,Z2841⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u98 98),Z3810,(R (R (R Z87 u68 68) u74 74) u98 98),(R (R (R Z87 u68 68) u74 74) u98 98)⟩,⟨Z1026,(R Z4867 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1895 101),Z6521,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2930 121),(R Z7649 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4116,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1246,(R Z5179 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2262 108),(R Z6936 u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z695,Z4444,Z695,Z695⟩,⟨(R u91 Z1426 91),(R Z6072 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,Z7107,Z2451,Z2451⟩,Z3375⟩,⟨⟨Z824,(R Z4720 u56 56),Z824,Z824⟩,⟨(R u27 Z1566 27),(R Z6319 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2699 116),(R Z7401 u98 98),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3858,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1112,(R Z4901 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1974 37),(R (R Z6567 u98 98) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2949 57),(R Z7709 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5399 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z6976,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R u85 Z1487 85),Z6114,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,(R (R Z7136 u98 98) u128 128),Z2541,Z2541⟩,Z3443⟩,⟨⟨Z885,(R Z4758 u8 8),Z885,Z885⟩,⟨Z1617,Z6358,Z1617,Z1617⟩,⟨Z2753,Z7442,Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨Z334,Z3888,Z334,Z334⟩,⟨(R u85 Z1177 85),Z5081,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2100 121),(R (R Z6627 u104 104) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),(R Z7766 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨(R u27 Z1375 27),(R Z5479 u86 86),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2345,(R Z7014 u104 104),Z2345,Z2345⟩,(R Z3234 u47 47)⟩,⟨⟨(R u111 Z760 111),Z4588,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1518,Z6233,Z1518,Z1518⟩,⟨Z2585,Z7305,Z2585,Z2585⟩,Z3483⟩,⟨⟨(R Z930 u86 86),(R (R Z4784 u8 8) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1655 u128 128),Z6395,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2804 u86 86),Z7501,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3699⟩⟩,⟨⟨⟨Z406,(R Z4032 u8 8),Z406,Z406⟩,⟨Z1202,(R Z5123 u56 56),Z1202,Z1202⟩,⟨(R u35 Z2185 35),Z6890,(R u35 Z2185 35),(R u35 Z2185 35)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u10 Z676 10),(R (R Z4356 u56 56) u86 86),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1393 91),Z5930,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,Z7066,Z2379,Z2379⟩,Z3317⟩,⟨⟨(R Z803 u8 8),Z4656,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,(R Z6289 u128 128),Z1539,Z1539⟩,⟨(R u116 Z2682 116),Z7351,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3550⟩,⟨⟨(R u91 Z973 91),(R Z4827 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,Z6471,Z1818,Z1818⟩,⟨Z2850,(R (R Z7530 u98 98) u128 128),Z2850,Z2850⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z4838 u8 8),Z985,Z985⟩,⟨(R u37 Z1879 37),(R Z6492 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2857,Z7554,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z421 1),Z4052,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5136,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),Z6899,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z681,Z4384,Z681,Z681⟩,⟨(R u27 Z1399 27),Z6046,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u111 Z2420 111),(R Z7074 u104 104),(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3327⟩,⟨⟨Z812,Z4676,Z812,Z812⟩,⟨Z1549,Z6301,Z1549,Z1549⟩,⟨(R u116 Z2688 116),(R Z7360 u98 98),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3570⟩⟩,⟨⟨⟨(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),Z3817,(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8),(R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4876 u8 8),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6539 u98 98) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2937 121),(R Z7665 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z4132 u86 86),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R Z1251 u86 86),Z5190,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2267 108),(R Z6945 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3160⟩,⟨⟨Z706,Z4468,Z706,Z706⟩,⟨Z1457,Z6094,Z1457,Z1457⟩,⟨(R u111 (R u108 Z2462 108) 111),(R Z7117 u128 128),(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,Z3384⟩,⟨⟨Z829,(R (R Z4736 u8 8) u86 86),Z829,Z829⟩,⟨(R u91 Z1585 91),Z6338,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2712 37),(R Z7410 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3604⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3864,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1148,(R Z4937 u86 86),Z1148,Z1148⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6608 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),(R Z7722 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z570 4),(R Z4240 u56 56),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1348,(R Z5432 u86 86),Z1348,Z1348⟩,⟨(R u101 Z2310 101),(R Z6984 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3203⟩,⟨⟨Z735,Z4544,Z735,Z735⟩,⟨Z1502,(R Z6130 u98 98),Z1502,Z1502⟩,⟨(R Z2562 u52 52),Z7160,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3462⟩,⟨⟨Z894,(R Z4763 u8 8),Z894,Z894⟩,⟨Z1627,(R Z6364 u98 98),Z1627,Z1627⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7451 u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z3984 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1183,(R Z5090 u86 86),Z1183,Z1183⟩,⟨Z2122,(R Z6669 u128 128),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7807 u104 104) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z660,Z4304,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5711,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z7034,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3267⟩,⟨⟨(R u111 Z768 111),(R Z4608 u56 56),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1523,Z6246,Z1523,Z1523⟩,⟨(R Z2616 u52 52),Z7314,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3495⟩,⟨⟨(R Z935 u86 86),(R (R Z4800 u8 8) u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6451,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2827 u56 56),Z7510,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z1001 4),(R Z4847 u8 8),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1886 37),(R Z6501 u104 104),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u116 Z2892 116),(R Z7633 u98 98),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1233,Z5162,Z1233,Z1233⟩,⟨(R u108 Z2255 108),Z6921,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3124 57)⟩,⟨⟨Z685,Z4412,Z685,Z685⟩,⟨(R u27 Z1403 27),Z6055,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u111 Z2431 111),(R Z7081 u128 128),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3352⟩,⟨⟨Z817,Z4692,Z817,Z817⟩,⟨Z1553,Z6308,Z1553,Z1553⟩,⟨(R u116 Z2692 116),(R Z7375 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3577⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z3833,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4884 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6557 u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2942 121),(R Z7677 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5236,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2272 108),(R Z6951 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3173⟩,⟨⟨Z713,Z4488,Z713,Z713⟩,⟨(R Z1472 u21 21),(R Z6100 u128 128),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u57 Z2490 57),Z7125,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨(R u65 Z859 65),(R Z4751 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z6342,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2734 101),Z7428,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3619⟩⟩,⟨⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1158,(R Z5008 u56 56),Z1158,Z1158⟩,⟨Z2064,(R Z6620 u104 104),Z2064,Z2064⟩,⟨(R u121 Z2975 121),(R (R Z7742 u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4256 u86 86),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1356 u74 74),(R Z5441 u86 86),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z6993 u98 98) u104 104),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,(R Z3207 u128 128)⟩,⟨⟨Z751,Z4560,Z751,Z751⟩,⟨Z1506,(R Z6139 u104 104),Z1506,Z1506⟩,⟨(R Z2567 u52 52),Z7293,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3469⟩,⟨⟨(R Z904 u2 2),(R Z4767 u8 8),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1640,(R Z6372 u104 104),Z1640,Z1640⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7466 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3668⟩⟩,⟨⟨⟨Z382,(R Z4000 u8 8),Z382,Z382⟩,⟨(R u85 Z1188 85),(R (R Z5098 u56 56) u86 86),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u10 Z2135 10),(R Z6706 u128 128),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7840,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4320 u86 86),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),(R Z5749 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,Z7054,Z2368,Z2368⟩,Z3274⟩,⟨⟨Z778,Z4624,Z778,Z778⟩,⟨Z1527,(R Z6254 u98 98),Z1527,Z1527⟩,⟨(R u116 Z2674 116),Z7337,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3512⟩,⟨⟨(R u27 Z945 27),(R (R Z4804 u8 8) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1736 u2 2) u33 33),(R Z6456 u98 98),(R (R Z1736 u2 2) u33 33),(R (R Z1736 u2 2) u33 33)⟩,⟨Z2837,Z7516,Z2837,Z2837⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1016,(R Z4862 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1891 101),Z6509,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2924 57),(R Z7642 u128 128),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z465 10),Z4100,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1237,Z5175,Z1237,Z1237⟩,⟨(R u108 Z2259 108),Z6932,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z689 10),Z4428,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1423 91),(R Z6069 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z7089,Z2435,Z2435⟩,Z3359⟩,⟨⟨Z821,Z4708,Z821,Z821⟩,⟨(R u27 Z1560 27),(R Z6312 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2696 116),(R Z7387 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3591⟩⟩,⟨⟨⟨Z247,Z3840,Z247,Z247⟩,⟨Z1109,(R (R Z4890 u8 8) u56 56),Z1109,Z1109⟩,⟨(R u37 Z1962 37),(R Z6561 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,(R Z7695 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),Z4180,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5348 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z6971,Z2276,Z2276⟩,Z3180⟩,⟨⟨(R Z720 u74 74),Z4512,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1481 85),Z6109,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2516 121),(R Z7131 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3417⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4755 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1606,Z6354,Z1606,Z1606⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7436 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3635⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3880,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1174 u21 21),(R Z5073 u86 86),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2086 u33 33),(R Z6624 u104 104),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2979 121),(R Z7756 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z619,Z4272,Z619,Z619⟩,⟨(R u27 Z1363 27),(R Z5462 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2336,(R (R Z7000 u98 98) u128 128),Z2336,Z2336⟩,Z3211⟩,⟨⟨(R u111 Z757 111),(R Z4576 u56 56),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1511,Z6160,Z1511,Z1511⟩,⟨(R u116 Z2578 116),(R Z7299 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3475⟩,⟨⟨Z918,(R Z4778 u8 8),Z918,Z918⟩,⟨Z1649,Z6390,Z1649,Z1649⟩,⟨(R Z2801 u86 86),Z7486,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z402 u68 68) u104 104),(R Z4016 u8 8),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1194,Z5109,Z1194,Z1194⟩,⟨(R u108 Z2155 108),Z6886,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z673,(R Z4336 u86 86),Z673,Z673⟩,⟨(R u91 Z1390 91),Z5894,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,(R Z7060 u104 104),Z2376,Z2376⟩,Z3283⟩,⟨⟨(R Z798 u8 8),Z4644,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1533,(R Z6264 u104 104),Z1533,Z1533⟩,⟨(R u116 Z2679 116),(R Z7345 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3545⟩,⟨⟨(R u91 Z964 91),(R (R Z4810 u8 8) u86 86),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u35 (R (R Z1788 u3 3) u33 33) 35),(R Z6464 u104 104),(R u35 (R (R Z1788 u3 3) u33 33) 35),(R u35 (R (R Z1788 u3 3) u33 33) 35)⟩,⟨Z2842,(R Z7525 u98 98),Z2842,Z2842⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1028 116),(R Z4869 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1896 101),Z6523,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2931 121),(R Z7650 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4120,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1247,Z5180,Z1247,Z1247⟩,⟨(R u108 Z2263 108),(R Z6938 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z699,Z4448,Z699,Z699⟩,⟨(R u91 Z1427 91),Z6077,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,(R Z7108 u98 98),Z2455,Z2455⟩,Z3376⟩,⟨⟨Z825,Z4724,Z825,Z825⟩,⟨(R u27 Z1570 27),(R Z6320 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,(R Z7403 u104 104),Z2700,Z2700⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3859,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1113,(R Z4906 u86 86),Z1113,Z1113⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6568 u98 98) u128 128),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u57 Z2950 57),(R Z7710 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4204,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,(R Z5412 u56 56),Z1307,Z1307⟩,⟨(R u37 Z2294 37),Z6979,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3193⟩,⟨⟨Z725,Z4528,Z725,Z725⟩,⟨(R u85 Z1493 85),Z6121,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2547,(R Z7146 u104 104),Z2547,Z2547⟩,Z3445⟩,⟨⟨Z887,(R Z4759 u8 8),Z887,Z887⟩,⟨Z1620,Z6359,Z1620,Z1620⟩,⟨Z2758,(R Z7443 u128 128),Z2758,Z2758⟩,Z3642⟩⟩,⟨⟨⟨Z335,Z3891,Z335,Z335⟩,⟨(R u85 Z1178 85),Z5082,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),(R (R Z6628 u104 104) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2998,(R (R Z7767 u98 98) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z642,Z4288,Z642,Z642⟩,⟨(R u27 Z1377 27),(R Z5492 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,(R (R Z7015 u104 104) u128 128),Z2348,Z2348⟩,(R u111 Z3251 111)⟩,⟨⟨Z761,Z4592,Z761,Z761⟩,⟨Z1519,Z6234,Z1519,Z1519⟩,⟨(R Z2592 u98 98),Z7308,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3486⟩,⟨⟨(R Z931 u86 86),(R Z4786 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1656 u128 128),(R Z6398 u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2805 u86 86),(R Z7502 u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3707⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4036 u8 8) u56 56),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1203,Z5129,Z1203,Z1203⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6891 u98 98),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u10 Z677 10),(R Z4360 u86 86),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨Z2380,Z7068,Z2380,Z2380⟩,Z3319⟩,⟨⟨Z805,(R Z4660 u56 56),Z805,Z805⟩,⟨Z1542,Z6293,Z1542,Z1542⟩,⟨(R u116 Z2684 116),(R Z7352 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3551⟩,⟨⟨(R u91 Z977 91),(R Z4828 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u35 Z1819 35),Z6482,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2853,(R Z7540 u104 104),Z2853,Z2853⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37889 ok37889)
